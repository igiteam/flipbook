#!/usr/bin/env python3
"""
Convert a public PDF or CBZ URL into a flipbook using the Turn.js +
ribbon slider flipbook template, save unmodified cover + square favicon + OG meta image
into flipbookfavs/, upload the ZIP to a GitHub Release, and update the catalog JSON.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
import zipfile
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import quote, unquote, urlparse

IMAGE_EXTS = {".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp"}
DEFAULT_PLACEHOLDER_COVER = "https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/123x180.png"
DEFAULT_ICON_SVG = (
    "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'%3E"
    "%3Crect width='100' height='100' fill='%23667eea'/%3E"
    "%3Ctext x='50' y='70' text-anchor='middle' fill='white' font-size='60'%3E📖%3C/text%3E%3C/svg%3E"
)
DEFAULT_RAW_DIR = "raw_flipbooks"
DEFAULT_HTML_PROXY = "https://html.macosxjs.com/?"
JQUERY_FALLBACK_URLS = [
    "https://cdn.jsdelivr.net/gh/igiteam/flipbook@main/jquery-1.12.4.min.js",
    "https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/jquery-1.12.4.min.js",
    "jquery-1.12.4.min.js",
]
TURN_FALLBACK_URLS = [
    "https://cdn.jsdelivr.net/gh/igiteam/flipbook@main/magazine_turn.js",
    "https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/magazine_turn.js",
    "magazine_turn.js",
]


def sanitize_pdf_name(raw: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9]", "_", (raw or "").strip())
    cleaned = re.sub(r"_+", "_", cleaned).strip("_")
    return cleaned or "document"


def make_slug(raw: str) -> str:
    slug = re.sub(r"-+", "-", re.sub(r"[^a-z0-9]+", "-", (raw or "").lower())).strip("-")
    return slug or "flipbook"


def infer_title_from_url(url: str) -> str:
    path = unquote(urlparse(url).path or "")
    stem = os.path.splitext(os.path.basename(path))[0]
    return stem.replace("_", " ").strip() or "Flipbook Issue"


def detect_format(url: str, requested_format: str, magic_bytes: bytes) -> str:
    req = (requested_format or "auto").strip().lower()
    if req in {"pdf", "cbz"}:
        return req

    ext = os.path.splitext(unquote(urlparse(url).path or "").lower())[1]
    if ext == ".cbz":
        return "cbz"
    if ext == ".pdf":
        return "pdf"

    if magic_bytes.startswith(b"%PDF-"):
        return "pdf"
    if magic_bytes.startswith((b"PK\x03\x04", b"PK\x05\x06", b"PK\x07\x08")):
        return "cbz"

    raise RuntimeError(f"Could not detect PDF or CBZ format from URL or file signature: {url}")


def resolve_progress_root(progress_arg: str) -> Path:
    raw = (progress_arg or "").strip()
    if not raw:
        return Path("progress")
    p = Path(raw)
    if p.suffix.lower() == ".json":
        return p.parent / "progress" if p.parent != Path(".") else Path("progress")
    if p.name in {"inprogress", "completed", "failed"}:
        return p.parent if p.parent != Path(".") else Path(".")
    return p


def resolve_progress_summary_file(progress_arg: str, progress_root: Path) -> Path:
    raw = (progress_arg or "").strip()
    if raw:
        p = Path(raw)
        if p.suffix.lower() == ".json":
            return p
    return (progress_root.parent if progress_root.name == "progress" else progress_root) / "magazin-progress.json"


def _atomic_write_json(target_path: Path, payload: dict) -> None:
    target_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_path.with_name(f".{target_path.name}.{os.getpid()}.tmp")
    tmp_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    os.replace(tmp_path, target_path)


def _remove_if_exists(path: Path) -> None:
    try:
        if path.exists():
            path.unlink()
    except Exception as exc:
        print(f"Warning: could not remove {path}: {exc}", flush=True)


def rebuild_magazin_progress(progress_root: Path, summary_file: Path) -> dict:
    merged: dict[str, dict] = {}
    folder_specs = [
        ("inprogress", "in_progress"),
        ("failed", "failed"),
        ("completed", "completed"),
    ]

    for folder_name, forced_status in folder_specs:
        folder_dir = progress_root / folder_name
        if not folder_dir.is_dir():
            continue
        for json_file in sorted(folder_dir.glob("*.json")):
            try:
                raw_data = json.loads(json_file.read_text(encoding="utf-8"))
            except Exception:
                continue
            if not isinstance(raw_data, dict):
                continue

            job_id = str(raw_data.get("id") or json_file.stem).strip().lower()
            if not job_id:
                continue

            entry = dict(raw_data)
            entry["id"] = job_id
            entry["status"] = forced_status
            if forced_status == "completed":
                entry["percent"] = 100
                entry["stage"] = "completed"
            elif forced_status == "in_progress":
                entry["percent"] = max(0, min(95, int(entry.get("percent") or 0)))

            merged[job_id] = entry

    _atomic_write_json(summary_file, merged)
    return merged


def write_progress_state(
    progress_root: Path,
    summary_file: Path,
    cache_key: str,
    *,
    title: str,
    display_title: str,
    source_url: str,
    fmt: str,
    stage: str,
    status: str,
    message: str,
    percent: int,
    current_page: int = 0,
    total_pages: int = 0,
    extra: dict | None = None,
) -> None:
    job_id = str(cache_key).strip().lower()
    norm_status = "completed" if status == "completed" else ("failed" if status == "failed" else "in_progress")
    target_folder = "completed" if norm_status == "completed" else ("failed" if norm_status == "failed" else "inprogress")

    if norm_status == "completed":
        clamped_percent = 100
    elif norm_status == "failed":
        clamped_percent = max(0, min(100, int(percent)))
    else:
        clamped_percent = max(0, min(95, int(percent)))

    try:
        entry: dict = {
            "id": job_id,
            "title": title,
            "display_title": display_title,
            "source_url": source_url,
            "format": fmt,
            "stage": "completed" if norm_status == "completed" else stage,
            "status": norm_status,
            "message": message,
            "percent": clamped_percent,
            "current_page": int(current_page),
            "total_pages": int(total_pages),
            "updated_at": datetime.now(timezone.utc).isoformat(),
        }
        if extra:
            entry.update(extra)

        dest_file = progress_root / target_folder / f"{job_id}.json"
        _atomic_write_json(dest_file, entry)

        if target_folder == "completed":
            _remove_if_exists(progress_root / "inprogress" / f"{job_id}.json")
            _remove_if_exists(progress_root / "failed" / f"{job_id}.json")
        elif target_folder == "failed":
            _remove_if_exists(progress_root / "inprogress" / f"{job_id}.json")
        else:
            _remove_if_exists(progress_root / "completed" / f"{job_id}.json")
            _remove_if_exists(progress_root / "failed" / f"{job_id}.json")

        rebuild_magazin_progress(progress_root, summary_file)
    except Exception as exc:
        print(f"Warning: could not update progress under {progress_root}: {exc}", flush=True)


def download_file(url: str, dest_path: Path, timeout: int = 180) -> bytes:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (compatible; FlipBookAction/1.0)",
            "Accept": "*/*",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp, open(dest_path, "wb") as out:
        first_chunk = b""
        while True:
            chunk = resp.read(65536)
            if not chunk:
                break
            if not first_chunk:
                first_chunk = chunk[:16]
            out.write(chunk)
    return first_chunk


def _render_single_pdf_page(task: tuple[str, str, str, int]) -> int:
    pdf_str, out_dir_str, pdf_name, page_num = task
    prefix = str(Path(out_dir_str) / f"{pdf_name}_page_{page_num}")
    subprocess.run(
        [
            "pdftoppm",
            "-png",
            "-cropbox",
            "-f",
            str(page_num),
            "-l",
            str(page_num),
            "-singlefile",
            pdf_str,
            prefix,
        ],
        check=True,
    )
    return page_num


def render_pdf_to_pages(pdf_path: Path, out_dir: Path, pdf_name: str, on_page=None) -> int:
    if not shutil.which("pdfinfo") or not shutil.which("pdftoppm"):
        raise RuntimeError("Missing pdfinfo or pdftoppm (install poppler-utils in workflow).")

    info = subprocess.check_output(["pdfinfo", str(pdf_path)], text=True)
    match = re.search(r"^Pages:\s+(\d+)", info, re.MULTILINE)
    if not match:
        raise RuntimeError("Failed to read page count from pdfinfo output.")

    page_count = int(match.group(1))
    if page_count <= 0:
        raise RuntimeError("PDF reported 0 pages.")

    workers = max(1, min(os.cpu_count() or 2, page_count))
    print(f"Rendering {page_count} PDF page(s) using {workers} worker(s)...", flush=True)

    tasks = [(str(pdf_path), str(out_dir), pdf_name, p) for p in range(1, page_count + 1)]
    completed = 0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(_render_single_pdf_page, t) for t in tasks]
        for fut in as_completed(futures):
            fut.result()
            completed += 1
            if on_page:
                on_page(completed, page_count)

    return page_count


def _extract_single_cbz_image(task: tuple[str, str, bool]) -> None:
    src_str, dest_str, use_convert = task
    if use_convert:
        subprocess.run(["convert", src_str, dest_str], check=True)
    else:
        shutil.copyfile(src_str, dest_str)


def _safe_extract_zip(zf: zipfile.ZipFile, extract_dir: Path) -> None:
    base_resolved = extract_dir.resolve()
    for member in zf.infolist():
        if member.is_dir():
            continue
        target_path = (extract_dir / member.filename).resolve()
        if not str(target_path).startswith(str(base_resolved) + os.sep) and target_path != base_resolved:
            continue
        target_path.parent.mkdir(parents=True, exist_ok=True)
        with zf.open(member, "r") as src, open(target_path, "wb") as dst:
            shutil.copyfileobj(src, dst)


def extract_cbz_to_pages(cbz_path: Path, out_dir: Path, pdf_name: str, on_page=None) -> int:
    if not zipfile.is_zipfile(cbz_path):
        raise RuntimeError("Downloaded CBZ file is not a valid ZIP archive.")

    with tempfile.TemporaryDirectory() as extract_tmp:
        extract_dir = Path(extract_tmp)
        with zipfile.ZipFile(cbz_path, "r") as zf:
            _safe_extract_zip(zf, extract_dir)

        image_files = []
        for root, _, files in os.walk(extract_dir):
            for fname in files:
                p = Path(root) / fname
                if fname.startswith(".") or "__MACOSX" in p.parts:
                    continue
                if p.suffix.lower() in IMAGE_EXTS:
                    image_files.append(p)

        image_files.sort(
            key=lambda p: [
                int(tok) if tok.isdigit() else tok.lower()
                for tok in re.split(r"(\d+)", str(p.relative_to(extract_dir)))
            ]
        )

        if not image_files:
            raise RuntimeError("No image pages found inside CBZ archive.")

        total = len(image_files)
        has_convert = bool(shutil.which("convert"))
        workers = max(1, min(os.cpu_count() or 2, total))
        print(f"Extracting {total} CBZ page(s) using {workers} worker(s)...", flush=True)

        tasks = []
        for idx, src_img in enumerate(image_files, start=1):
            dest_png = out_dir / f"{pdf_name}_page_{idx}.png"
            needs_convert = src_img.suffix.lower() != ".png" and has_convert
            tasks.append((str(src_img), str(dest_png), needs_convert))

        completed = 0
        with ProcessPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(_extract_single_cbz_image, t) for t in tasks]
            for fut in as_completed(futures):
                fut.result()
                completed += 1
                if on_page:
                    on_page(completed, total)

        return total


def create_unmodified_cover(first_page_png: Path, favs_dir: Path, cache_key: str) -> str | None:
    """Save unmodified page 1 into flipbookfavs/{cache_key}_cover.png."""
    if not first_page_png.exists():
        return None
    favs_dir.mkdir(parents=True, exist_ok=True)
    out_file = favs_dir / f"{cache_key}_cover.png"
    shutil.copyfile(first_page_png, out_file)
    return str(out_file.as_posix())


def create_square_favicon(first_page_png: Path, favs_dir: Path, cache_key: str, size: int = 512) -> str | None:
    """Generate a square favicon from page 1 into flipbookfavs/{cache_key}_fav.png."""
    if not first_page_png.exists():
        return None
    favs_dir.mkdir(parents=True, exist_ok=True)
    out_file = favs_dir / f"{cache_key}_fav.png"

    try:
        from PIL import Image, ImageOps

        with Image.open(first_page_png) as im:
            squared = ImageOps.fit(im.convert("RGBA"), (size, size), method=Image.Resampling.LANCZOS)
            squared.save(out_file, format="PNG", optimize=True)
        return str(out_file.as_posix())
    except Exception:
        if shutil.which("convert"):
            subprocess.run(
                [
                    "convert",
                    str(first_page_png),
                    "-resize",
                    f"{size}x{size}^",
                    "-gravity",
                    "center",
                    "-extent",
                    f"{size}x{size}",
                    str(out_file),
                ],
                check=True,
            )
            return str(out_file.as_posix())
        shutil.copyfile(first_page_png, out_file)
        return str(out_file.as_posix())


def _load_ui_font(size: int, bold: bool = False):
    from PIL import ImageFont

    candidates = (
        [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
            "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
        ]
        if bold
        else [
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
            "/System/Library/Fonts/Supplemental/Arial.ttf",
        ]
    )

    for font_path in candidates:
        if os.path.exists(font_path):
            try:
                return ImageFont.truetype(font_path, size=size)
            except Exception:
                pass

    try:
        return ImageFont.load_default(size=size)
    except TypeError:
        return ImageFont.load_default()


def create_meta_og_image(
    first_page_png: Path,
    favs_dir: Path,
    cache_key: str,
    display_title: str,
    page_count: int,
) -> str | None:
    """Generate 1200x630 OG card (blurred bg + clear page 1 + title + page count) into flipbookfavs/{cache_key}_og.png."""
    if not first_page_png.exists():
        print(f"OG meta image skipped: missing {first_page_png}", flush=True)
        return None
    favs_dir.mkdir(parents=True, exist_ok=True)
    out_file = favs_dir / f"{cache_key}_og.png"

    try:
        from PIL import Image, ImageDraw, ImageFilter, ImageOps

        width, height = 1200, 630

        with Image.open(first_page_png) as raw_page:
            page_rgba = raw_page.convert("RGBA")

        bg = ImageOps.fit(
            page_rgba,
            (int(width * 1.2), int(height * 1.2)),
            method=Image.Resampling.LANCZOS,
        )
        bg = bg.filter(ImageFilter.GaussianBlur(radius=20))
        canvas = Image.new("RGBA", (width, height), (26, 26, 46, 255))
        canvas.paste(bg, ((width - bg.width) // 2, (height - bg.height) // 2))

        overlay = Image.new("RGBA", (width, height), (0, 0, 0, 128))
        canvas = Image.alpha_composite(canvas, overlay)

        max_img_w = int(width * 0.70)
        max_img_h = int(height * 0.62)
        scale = min(
            max_img_w / max(1, page_rgba.width),
            max_img_h / max(1, page_rgba.height),
        )
        img_w = max(1, int(page_rgba.width * scale))
        img_h = max(1, int(page_rgba.height * scale))
        clear_page = page_rgba.resize((img_w, img_h), Image.Resampling.LANCZOS)

        img_x = (width - img_w) // 2
        img_y = 28 + (max_img_h - img_h) // 2
        canvas.paste(clear_page, (img_x, img_y), clear_page)

        draw = ImageDraw.Draw(canvas)
        font_title = _load_ui_font(28, bold=True)
        font_meta = _load_ui_font(18, bold=False)

        short_title = (display_title or "Flipbook")[:60]
        meta_text = f"{page_count} pages   |   Flipbook"

        title_y = min(height - 64, img_y + img_h + 14)
        draw.text((width // 2, title_y), short_title, fill=(255, 255, 255, 255), font=font_title, anchor="mt")

        title_bbox = draw.textbbox((width // 2, title_y), short_title, font=font_title, anchor="mt")
        meta_y = min(height - 32, title_bbox[3] + 8)
        draw.text((width // 2, meta_y), meta_text, fill=(221, 221, 221, 255), font=font_meta, anchor="mt")

        canvas.convert("RGB").save(out_file, format="PNG", optimize=True)
        print(f"Generated OG meta image: {out_file.as_posix()}", flush=True)
        return str(out_file.as_posix())
    except Exception as exc:
        print(f"OG meta image Pillow path failed ({exc}), trying ImageMagick fallback...", flush=True)
        if shutil.which("convert"):
            try:
                subprocess.run(
                    [
                        "convert",
                        str(first_page_png),
                        "-resize",
                        "1200x630",
                        "-background",
                        "#1a1a2e",
                        "-gravity",
                        "center",
                        "-extent",
                        "1200x630",
                        str(out_file),
                    ],
                    check=True,
                )
                if out_file.exists():
                    print(f"Generated fallback OG meta image: {out_file.as_posix()}", flush=True)
                    return str(out_file.as_posix())
            except Exception as im_exc:
                print(f"OG meta image ImageMagick fallback failed ({im_exc})", flush=True)
        return None


def generate_flipbook_html(
    title: str,
    page_count: int,
    thumbnail_url: str,
    og_image_url: str,
    cache_key: str,
    domain: str,
    html_url: str = "",
) -> str:
    """Flipbook HTML template using background-image on .turn-page elements with automatic local/hosted script fallback."""
    safe_title = title.replace("'", "\\'").replace('"', '\\"')
    icon_url = thumbnail_url or DEFAULT_ICON_SVG
    page_count_num = max(1, int(page_count or 1))
    og_img = og_image_url or icon_url
    if html_url:
        og_url = html_url
    elif domain:
        og_url = f"https://{domain}/output/flipbook_{cache_key}/{safe_title}_flipbook.html"
    else:
        og_url = ""

    return (
        "<!DOCTYPE html>\n"
        "<html>\n"
        "<head>\n"
        "    <meta charset='UTF-8'>\n"
        "    <meta name='viewport' content='width=device-width, initial-scale=1.0, user-scalable=no'>\n"
        "    <meta name='apple-mobile-web-app-capable' content='yes'>\n"
        "    <meta name='apple-mobile-web-app-status-bar-style' content='black-translucent'>\n"
        "\n"
        "    <!-- Favicons -->\n"
        "    <link rel='icon' type='image/png' href='" + icon_url + "'>\n"
        "    <link rel='apple-touch-icon' href='" + icon_url + "' sizes='180x180'>\n"
        "\n"
        "    <!-- Open Graph / Social Media Meta Tags -->\n"
        "    <meta property='og:title' content='" + safe_title + " - Interactive Flipbook'>\n"
        "    <meta property='og:description' content='Interactive flipbook magazine with "
        + str(page_count_num)
        + " pages. Read online with realistic page-turning effects.'>\n"
        "    <meta property='og:image' content='" + og_img + "'>\n"
        "    <meta property='og:image:width' content='1200'>\n"
        "    <meta property='og:image:height' content='630'>\n"
        "    <meta property='og:image:alt' content='" + safe_title + " flipbook cover'>\n"
        "    <meta property='og:type' content='website'>\n"
        "    <meta property='og:url' content='" + og_url + "'>\n"
        "    <meta property='og:site_name' content='PDF to FlipBook'>\n"
        "\n"
        "    <!-- Twitter Card -->\n"
        "    <meta name='twitter:card' content='summary_large_image'>\n"
        "    <meta name='twitter:title' content='" + safe_title + " - FlipBook'>\n"
        "    <meta name='twitter:description' content='Interactive flipbook magazine with "
        + str(page_count_num)
        + " pages'>\n"
        "    <meta name='twitter:image' content='" + og_img + "'>\n"
        "    <meta name='twitter:image:alt' content='" + safe_title + " flipbook preview'>\n"
        "\n"
        "    <meta property='og:locale' content='en_US'>\n"
        "    <title>" + safe_title + " - FlipBook</title>\n"
        "    <style>\n"
        "        *, *::before, *::after {\n"
        "            margin: 0;\n"
        "            padding: 0;\n"
        "            box-sizing: border-box;\n"
        "        }\n"
        "\n"
        "        body {\n"
        "            background: #2c3e50;\n"
        "            display: flex;\n"
        "            justify-content: center;\n"
        "            align-items: center;\n"
        "            min-height: 100vh;\n"
        "            font-family: 'Segoe UI', Arial, sans-serif;\n"
        "            padding: 0px;\n"
        "            overflow: hidden;\n"
        "            position: fixed;\n"
        "            top: 0;\n"
        "            left: 0;\n"
        "            right: 0;\n"
        "            bottom: 0;\n"
        "            -webkit-overflow-scrolling: touch;\n"
        "            overscroll-behavior: none;\n"
        "        }\n"
        "\n"
        "        #magazine {\n"
        "            width: 100vw;\n"
        "            height: 100vh;\n"
        "            background: #fff;\n"
        "            overscroll-behavior: none;\n"
        "        }\n"
        "\n"
        "        #magazine .turn-page {\n"
        "            background-size: 100.5% 100.5% !important;\n"
        "            background-position: center;\n"
        "            background-repeat: no-repeat;\n"
        "            background-color: #cbcbcb63;\n"
        "        }\n"
        "\n"
        "        html {\n"
        "            overflow: hidden;\n"
        "            position: fixed;\n"
        "            width: 100%;\n"
        "            height: 100%;\n"
        "            overscroll-behavior: none;\n"
        "            touch-action: pan-y pinch-zoom;\n"
        "        }\n"
        "\n"
        "        .turn-page.loading {\n"
        "            position: relative;\n"
        "        }\n"
        "\n"
        "        .turn-page.loading::after {\n"
        "            content: '📰';\n"
        "            position: absolute;\n"
        "            top: 50%;\n"
        "            left: 50%;\n"
        "            transform: translate(-50%, -50%);\n"
        "            font-size: 40px;\n"
        "            animation: spin 1s linear infinite;\n"
        "            pointer-events: none;\n"
        "        }\n"
        "\n"
        "        @keyframes spin {\n"
        "            from {\n"
        "                transform: translate(-50%, -50%) rotate(0deg);\n"
        "            }\n"
        "            to {\n"
        "                transform: translate(-50%, -50%) rotate(360deg);\n"
        "            }\n"
        "        }\n"
        "\n"
        "        @media (hover: none) and (pointer: coarse) {\n"
        "            html, body {\n"
        "                margin: 0 !important;\n"
        "                padding: 0 !important;\n"
        "                top: 0 !important;\n"
        "                left: 0 !important;\n"
        "                position: fixed !important;\n"
        "            }\n"
        "            body {\n"
        "                display: block !important;\n"
        "                align-items: flex-start !important;\n"
        "                justify-content: flex-start !important;\n"
        "            }\n"
        "            #magazine {\n"
        "                top: 0 !important;\n"
        "                left: 0 !important;\n"
        "                position: absolute !important;\n"
        "                margin: 0 !important;\n"
        "            }\n"
        "            #pageScrollOverlay {\n"
        "                top: 0 !important;\n"
        "                bottom: 0 !important;\n"
        "                transform: translateX(-50%) !important;\n"
        "            }\n"
        "        }\n"
        "\n"
        "        /* Fix for ALL elements during zoom - not just the magazine */\n"
        "        html, body {\n"
        "            height: 100% !important;\n"
        "            min-height: 100% !important;\n"
        "            overflow: hidden !important;\n"
        "            position: fixed !important;\n"
        "            top: 0 !important;\n"
        "            left: 0 !important;\n"
        "            right: 0 !important;\n"
        "            bottom: 0 !important;\n"
        "            width: 100% !important;\n"
        "        }\n"
        "\n"
        "        #magazine {\n"
        "            height: 100% !important;\n"
        "            min-height: 100% !important;\n"
        "            width: 100% !important;\n"
        "            position: absolute !important;\n"
        "            top: 0 !important;\n"
        "            left: 0 !important;\n"
        "        }\n"
        "\n"
        "        #magazine.single-mode {\n"
        "            height: 100% !important;\n"
        "            min-height: 100% !important;\n"
        "        }\n"
        "\n"
        "        #magazine.single-mode .turn-page {\n"
        "            height: 100% !important;\n"
        "            min-height: 100% !important;\n"
        "            background-size: contain !important;\n"
        "            background-position: center !important;\n"
        "            background-repeat: no-repeat !important;\n"
        "        }\n"
        "    </style>\n"
        "</head>\n"
        "<body>\n"
        "    <div id='magazine'></div>\n"
        "    <script>\n"
        "        var totalPages = " + str(page_count_num) + ";\n"
        "        var title = '" + safe_title + "';\n"
        "        var isLocalFile = window.location.protocol === 'file:';\n"
        "        window.__FLIPBOOK_IS_LOCAL__ = isLocalFile;\n"
        "        var LOCAL_JQUERY_URLS = ['jquery-1.12.4.min.js', './jquery-1.12.4.min.js'];\n"
        "        var REMOTE_JQUERY_URLS = [\n"
        "            'https://cdn.jsdelivr.net/gh/igiteam/flipbook@main/jquery-1.12.4.min.js',\n"
        "            'https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/jquery-1.12.4.min.js',\n"
        "            'https://raw.githubusercontent.com/igiteam/pdftoflipbook/refs/heads/main/jquery-1.12.4.min.js'\n"
        "        ];\n"
        "        var LOCAL_TURN_URLS = ['magazine_turn.js', './magazine_turn.js'];\n"
        "        var REMOTE_TURN_URLS = [\n"
        "            'https://cdn.jsdelivr.net/gh/igiteam/flipbook@main/magazine_turn.js',\n"
        "            'https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/magazine_turn.js',\n"
        "            'https://raw.githubusercontent.com/igiteam/pdftoflipbook/refs/heads/main/magazine_turn.js'\n"
        "        ];\n"
        "        var JQUERY_URLS = isLocalFile\n"
        "            ? LOCAL_JQUERY_URLS.concat(REMOTE_JQUERY_URLS)\n"
        "            : REMOTE_JQUERY_URLS.concat(LOCAL_JQUERY_URLS);\n"
        "        var TURN_URLS = isLocalFile\n"
        "            ? LOCAL_TURN_URLS.concat(REMOTE_TURN_URLS)\n"
        "            : REMOTE_TURN_URLS.concat(LOCAL_TURN_URLS);\n"
        "\n"
        "        var currentPageNumber = 1;\n"
        "        var turnInstance = null;\n"
        "        var isRebuilding = false;\n"
        "        var loadedPages = new Set();\n"
        "        var loadingPages = new Set();\n"
        "\n"
        "        function clampPage(pageNum) {\n"
        "            var n = parseInt(pageNum, 10);\n"
        "            if (isNaN(n) || n < 1) return 1;\n"
        "            if (n > totalPages) return totalPages;\n"
        "            return n;\n"
        "        }\n"
        "\n"
        "        function getSavedPage() {\n"
        "            try {\n"
        "                var storageKey = 'flipbook_last_page_' + title;\n"
        "                var saved = localStorage.getItem(storageKey);\n"
        "                if (saved && !isNaN(saved) && saved >= 1 && saved <= totalPages) {\n"
        "                    return clampPage(saved);\n"
        "                }\n"
        "            } catch (e) {}\n"
        "            return 1;\n"
        "        }\n"
        "\n"
        "        function savePage(pageNum) {\n"
        "            try {\n"
        "                var storageKey = 'flipbook_last_page_' + title;\n"
        "                localStorage.setItem(storageKey, clampPage(pageNum));\n"
        "            } catch (e) {}\n"
        "        }\n"
        "\n"
        "        function safeTurnPage(pageNum) {\n"
        "            var $ = window.jQuery;\n"
        "            if (!$ || !turnInstance || !$.fn || typeof turnInstance.turn !== 'function') return;\n"
        "            var target = clampPage(pageNum);\n"
        "            var maxPages = turnInstance.turn('pages') || totalPages;\n"
        "            if (target < 1 || target > maxPages) target = 1;\n"
        "            try {\n"
        "                turnInstance.turn('page', target);\n"
        "            } catch (e) {\n"
        "                console.warn('Turn page skipped:', e);\n"
        "            }\n"
        "        }\n"
        "\n"
        "        function createMagazine() {\n"
        "            if (!window.jQuery) return;\n"
        "            var magazine = window.jQuery('#magazine');\n"
        "            if (!magazine.length) return;\n"
        "            magazine.empty();\n"
        "            for (var i = 1; i <= totalPages; i++) {\n"
        "                var pageDiv = window.jQuery('<div>')\n"
        "                    .addClass('turn-page loading')\n"
        "                    .attr('data-page', i)\n"
        "                    .attr('data-loaded', 'false');\n"
        "                magazine.append(pageDiv);\n"
        "            }\n"
        "        }\n"
        "\n"
        "        function loadPageImage(pageNum, priority) {\n"
        "            return new Promise(function (resolve) {\n"
        "                if (pageNum < 1 || pageNum > totalPages || loadedPages.has(pageNum) || loadingPages.has(pageNum)) {\n"
        "                    resolve();\n"
        "                    return;\n"
        "                }\n"
        "                var $ = window.jQuery;\n"
        "                var pageDiv = $ ? $('.turn-page[data-page=\"' + pageNum + '\"]') : null;\n"
        "                if (!pageDiv || !pageDiv.length) {\n"
        "                    resolve();\n"
        "                    return;\n"
        "                }\n"
        "                if (pageDiv.attr('data-loaded') === 'true') {\n"
        "                    loadedPages.add(pageNum);\n"
        "                    resolve();\n"
        "                    return;\n"
        "                }\n"
        "                loadingPages.add(pageNum);\n"
        "                var img = new Image();\n"
        "                var imgPath = title + '_page_' + pageNum + '.png';\n"
        "                img.onload = function () {\n"
        "                    pageDiv.css('background-image', 'url(' + imgPath + ')');\n"
        "                    pageDiv.removeClass('loading');\n"
        "                    pageDiv.attr('data-loaded', 'true');\n"
        "                    loadedPages.add(pageNum);\n"
        "                    loadingPages.delete(pageNum);\n"
        "                    if (priority) console.log('[Priority] Page ' + pageNum + ' loaded');\n"
        "                    resolve();\n"
        "                };\n"
        "                img.onerror = function () {\n"
        "                    pageDiv.css('background-image', 'url(\\'data:image/svg+xml,%3Csvg xmlns=\"http://www.w3.org/2000/svg\" width=\"100%25\" height=\"100%25\"%3E%3Crect width=\"100%25\" height=\"100%25\" fill=\"%23333\"/%3E%3Ctext x=\"50%25\" y=\"50%25\" text-anchor=\"middle\" fill=\"%23666\" font-size=\"20\"%3EPage ' + pageNum + '%3C/text%3E%3C/svg%3E\\')');\n"
        "                    pageDiv.removeClass('loading');\n"
        "                    pageDiv.attr('data-loaded', 'error');\n"
        "                    loadingPages.delete(pageNum);\n"
        "                    console.warn('Failed to load page ' + pageNum + ': ' + imgPath);\n"
        "                    resolve();\n"
        "                };\n"
        "                img.src = imgPath;\n"
        "            });\n"
        "        }\n"
        "\n"
        "        function preloadNearbyPages(currentPage, displayMode) {\n"
        "            var pagesToPreload = [\n"
        "                currentPage + 1, currentPage + 2, currentPage + 3,\n"
        "                currentPage + 4, currentPage + 5, currentPage - 1, currentPage - 2\n"
        "            ];\n"
        "            var pagesToLoad = pagesToPreload.filter(function (pageNum) {\n"
        "                return pageNum >= 1 && pageNum <= totalPages && !loadedPages.has(pageNum) && !loadingPages.has(pageNum);\n"
        "            });\n"
        "            if (pagesToLoad.length > 0) {\n"
        "                if (displayMode === 'single' && currentPage + 1 <= totalPages && !loadedPages.has(currentPage + 1)) {\n"
        "                    loadPageImage(currentPage + 1, true);\n"
        "                }\n"
        "                pagesToLoad.forEach(function (pageNum, index) {\n"
        "                    if (pageNum !== currentPage + 1) {\n"
        "                        setTimeout(function () {\n"
        "                            if (!loadedPages.has(pageNum) && !loadingPages.has(pageNum)) loadPageImage(pageNum, false);\n"
        "                        }, index * 150);\n"
        "                    }\n"
        "                });\n"
        "            }\n"
        "        }\n"
        "\n"
        "        function initFlipBook() {\n"
        "            var $ = window.jQuery;\n"
        "            if (!$ || !$.fn || typeof $.fn.turn !== 'function') return;\n"
        "            if (isRebuilding) return;\n"
        "            isRebuilding = true;\n"
        "\n"
        "            var isLandscape = window.matchMedia('(orientation: landscape)').matches;\n"
        "            var displayMode = isLandscape ? 'double' : 'single';\n"
        "            var pageToRestore = clampPage(currentPageNumber);\n"
        "\n"
        "            setTimeout(function () {\n"
        "                var $mag = $('#magazine');\n"
        "                $mag.toggleClass('single-mode', displayMode === 'single');\n"
        "                if (!$mag.data('turn')) {\n"
        "                    $mag.turn({\n"
        "                        pages: totalPages,\n"
        "                        display: displayMode,\n"
        "                        acceleration: true,\n"
        "                        gradients: !$.isTouch,\n"
        "                        elevation: 50,\n"
        "                        duration: 400,\n"
        "                        page: pageToRestore,\n"
        "                        when: {\n"
        "                            turning: function (e, page) {\n"
        "                                if (page >= 1 && page <= totalPages && !loadedPages.has(page)) loadPageImage(page, true);\n"
        "                            },\n"
        "                            turned: function (e, page) {\n"
        "                                currentPageNumber = clampPage(page);\n"
        "                                savePage(currentPageNumber);\n"
        "                                var currentDisplayMode = $(this).turn('display');\n"
        "                                var visiblePages = $(this).turn('view');\n"
        "                                visiblePages.forEach(function (pageNum) {\n"
        "                                    if (pageNum > 0 && pageNum <= totalPages) loadPageImage(pageNum, false);\n"
        "                                });\n"
        "                                preloadNearbyPages(currentPageNumber, currentDisplayMode);\n"
        "                            },\n"
        "                            first: function () {\n"
        "                                var firstPages = $(this).turn('view');\n"
        "                                firstPages.forEach(function (pageNum) {\n"
        "                                    if (pageNum > 0 && pageNum <= totalPages) loadPageImage(pageNum, false);\n"
        "                                });\n"
        "                                var currentDisplayMode = $(this).turn('display');\n"
        "                                preloadNearbyPages(pageToRestore, currentDisplayMode);\n"
        "                            },\n"
        "                            missing: function (e, pages) {\n"
        "                                for (var i = 0; i < pages.length; i++) {\n"
        "                                    if (pages[i] >= 1 && pages[i] <= totalPages) loadPageImage(pages[i], true);\n"
        "                                }\n"
        "                            }\n"
        "                        }\n"
        "                    });\n"
        "                } else {\n"
        "                    if ($mag.turn('display') !== displayMode) {\n"
        "                        $mag.turn('display', displayMode);\n"
        "                    }\n"
        "                    try {\n"
        "                        $mag.turn('size', window.innerWidth, window.innerHeight);\n"
        "                    } catch (e) {}\n"
        "                }\n"
        "                turnInstance = $mag;\n"
        "                isRebuilding = false;\n"
        "                console.log('Flip book initialized (' + (window.__FLIPBOOK_IS_LOCAL__ ? 'file://' : 'http(s)://') + '): ' + displayMode + ' mode, page ' + pageToRestore);\n"
        "            }, 50);\n"
        "        }\n"
        "\n"
        "        async function initialPreload() {\n"
        "            for (var i = 1; i <= 6; i++) {\n"
        "                if (i <= totalPages) await loadPageImage(i, true);\n"
        "            }\n"
        "            console.log('Initial preload complete');\n"
        "        }\n"
        "\n"
        "        function loadScript(src) {\n"
        "            return new Promise(function (resolve, reject) {\n"
        "                var script = document.createElement('script');\n"
        "                script.src = src;\n"
        "                script.type = 'text/javascript';\n"
        "                script.async = false;\n"
        "                script.onload = function () { resolve(script); };\n"
        "                script.onerror = function () {\n"
        "                    script.remove();\n"
        "                    reject(new Error('Failed to load script: ' + src));\n"
        "                };\n"
        "                (document.head || document.documentElement).appendChild(script);\n"
        "            });\n"
        "        }\n"
        "\n"
        "        async function loadScriptWithFallback(urls, checkFn) {\n"
        "            if (checkFn && checkFn()) return true;\n"
        "            var lastError = null;\n"
        "            for (var i = 0; i < urls.length; i++) {\n"
        "                try {\n"
        "                    await loadScript(urls[i]);\n"
        "                    if (!checkFn || checkFn()) return true;\n"
        "                } catch (err) {\n"
        "                    lastError = err;\n"
        "                    console.warn(err.message);\n"
        "                }\n"
        "            }\n"
        "            if (lastError) console.warn('All fallback URLs failed:', urls);\n"
        "            return Boolean(checkFn && checkFn());\n"
        "        }\n"
        "\n"
        "        var __flipbookBooted = false;\n"
        "        async function bootFlipbookEngine() {\n"
        "            if (__flipbookBooted) return;\n"
        "            __flipbookBooted = true;\n"
        "            currentPageNumber = getSavedPage();\n"
        "\n"
        "            await loadScriptWithFallback(JQUERY_URLS, function () {\n"
        "                return Boolean(window.jQuery);\n"
        "            });\n"
        "            if (window.jQuery && !window.$) window.$ = window.jQuery;\n"
        "\n"
        "            await loadScriptWithFallback(TURN_URLS, function () {\n"
        "                return Boolean(window.jQuery && window.jQuery.fn && typeof window.jQuery.fn.turn === 'function');\n"
        "            });\n"
        "\n"
        "            createMagazine();\n"
        "            await initialPreload();\n"
        "            initFlipBook();\n"
        "        }\n"
        "\n"
        "        if (document.readyState === 'loading') {\n"
        "            document.addEventListener('DOMContentLoaded', bootFlipbookEngine, { once: true });\n"
        "            window.addEventListener('load', bootFlipbookEngine, { once: true });\n"
        "        } else {\n"
        "            bootFlipbookEngine();\n"
        "        }\n"
        "\n"
        "        window.addEventListener('orientationchange', function () {\n"
        "            var $ = window.jQuery;\n"
        "            if (turnInstance && $) {\n"
        "                try {\n"
        "                    var currentView = turnInstance.turn('view');\n"
        "                    if (currentView && currentView.length) currentPageNumber = clampPage(currentView[0] || currentPageNumber);\n"
        "                } catch (e) {}\n"
        "            }\n"
        "            setTimeout(function () {\n"
        "                initFlipBook();\n"
        "                preloadNearbyPages(currentPageNumber, window.matchMedia('(orientation: landscape)').matches ? 'double' : 'single');\n"
        "            }, 100);\n"
        "        });\n"
        "\n"
        "        var resizeTimer;\n"
        "        window.addEventListener('resize', function () {\n"
        "            var $ = window.jQuery;\n"
        "            clearTimeout(resizeTimer);\n"
        "            resizeTimer = setTimeout(function () {\n"
        "                if (turnInstance && $) {\n"
        "                    try {\n"
        "                        var currentView = turnInstance.turn('view');\n"
        "                        if (currentView && currentView.length) currentPageNumber = clampPage(currentView[0] || currentPageNumber);\n"
        "                    } catch (e) {}\n"
        "                    var isLandscape = window.matchMedia('(orientation: landscape)').matches;\n"
        "                    var displayMode = isLandscape ? 'double' : 'single';\n"
        "                    $('#magazine').toggleClass('single-mode', displayMode === 'single');\n"
        "                    try {\n"
        "                        turnInstance.turn('resize');\n"
        "                    } catch (e) {}\n"
        "                }\n"
        "            }, 200);\n"
        "        });\n"
        "\n"
        "        window.addEventListener('keydown', function (e) {\n"
        "            var $ = window.jQuery;\n"
        "            if (!$ || !turnInstance || !$.fn || typeof turnInstance.turn !== 'function') return;\n"
        "            if (e.keyCode == 37) { turnInstance.turn('previous'); e.preventDefault(); }\n"
        "            else if (e.keyCode == 39) { turnInstance.turn('next'); e.preventDefault(); }\n"
        "        });\n"
        "\n"
        "        document.addEventListener('touchmove', function (e) {\n"
        "            if (e.target === document.body || e.target === document.documentElement) e.preventDefault();\n"
        "        }, { passive: false });\n"
        "\n"
        "        document.addEventListener('touchend', function () {\n"
        "            var $ = window.jQuery;\n"
        "            setTimeout(function () {\n"
        "                if (turnInstance && $) {\n"
        "                    try {\n"
        "                        var currentView = turnInstance.turn('view');\n"
        "                        if (currentView && currentView.length) {\n"
        "                            currentPageNumber = clampPage(currentView[0] || currentPageNumber);\n"
        "                            savePage(currentPageNumber);\n"
        "                        }\n"
        "                    } catch (e) {}\n"
        "                }\n"
        "            }, 100);\n"
        "        });\n"
        "\n"
        "        console.log('Flip book initialized with ' + totalPages + ' pages (aggressive preloading enabled)');\n"
        "        console.log('Next page is preloaded before you flip for smooth transitions');\n"
        "    </script>\n"
        "\n"
        "    <script>\n"
        "        (function () {\n"
        "            var pageScrollDragging = false;\n"
        "            window.pageScrollDragging = false;\n"
        "            var pageTrackStartY = 0;\n"
        "            var pageTrackStartScroll = 0;\n"
        "            var currentTotalPages = " + str(page_count_num) + ";\n"
        "            var hideTimeout = null;\n"
        "            var activeTimeout = null;\n"
        "\n"
        "            function getSavedPage() {\n"
        "                try {\n"
        "                    var storageKey = 'flipbook_last_page_' + title;\n"
        "                    var saved = localStorage.getItem(storageKey);\n"
        "                    if (saved && !isNaN(saved) && saved >= 1 && saved <= currentTotalPages) {\n"
        "                        return parseInt(saved, 10);\n"
        "                    }\n"
        "                } catch (e) {}\n"
        "                return 1;\n"
        "            }\n"
        "\n"
        "            function savePage(pageNum) {\n"
        "                try {\n"
        "                    var storageKey = 'flipbook_last_page_' + title;\n"
        "                    localStorage.setItem(storageKey, pageNum);\n"
        "                } catch (e) {}\n"
        "            }\n"
        "\n"
        "            function createScrollOverlay() {\n"
        "                if (document.getElementById('pageScrollOverlay')) return;\n"
        "                var host = document.body || document.documentElement;\n"
        "                if (!host) return;\n"
        "\n"
        "                var overlayHTML =\n"
        "                    '<div id=\"pageScrollOverlay\" style=\"position:fixed;left:50%;transform:translateX(-50%);top:0;bottom:0;z-index:9999;display:flex;flex-direction:column;align-items:center;justify-content:center;pointer-events:none;opacity:1;transition:opacity 0.3s ease;\">' +\n"
        "                        '<div class=\"vertical-ribbon-base\" style=\"position:absolute;overflow:hidden;left:50%;transform:translateX(-50%);top:0;bottom:0;font-size:14px;font-weight:bold;color:#fff;--r:0.8em;border-inline:0.5em solid #0000;padding:0.5em 0.2em calc(var(--r) + 0.2em);clip-path:polygon(0 0, 100% 0, 100% 100%, calc(100% - 0.5em) 100%, 50% calc(100% - var(--r)), 0.5em 100%, 0 100%);background:url(\\'https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/ribbon.png\\') repeat-y center top / 100% auto;width:48px;height:85vh;max-height:85%;display:flex;align-items:center;justify-content:center;white-space:nowrap;box-shadow:2px 2px 8px rgba(0,0,0,0.3);z-index:9998;\">' +\n"
        "                            \"<span style='writing-mode:vertical-rl;text-orientation:mixed;'></span>\" +\n"
        "                        '</div>' +\n"
        "                        '<div id=\"pageDisplayCenter\" style=\"position:absolute;left:28px;top:calc(50% - 3px);transform:translateY(-50%);font-family:\\'Georgia\\',\\'Times New Roman\\',serif;font-size:12px;font-weight:normal;font-style:italic;color:#fff8e7;background:url(\\'https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/ribbon2.png\\') no-repeat center / 100% 100%;padding:8px;border-radius:0 4px 4px 0;backdrop-filter:blur(4px);pointer-events:none;white-space:nowrap;z-index:10;box-shadow:2px 2px 8px rgba(0,0,0,0.3);opacity:1;transition:opacity 0.2s ease;letter-spacing:0.5px;\">' +\n"
        "                            \"<span style='font-family:monospace;font-style:normal;font-weight:bold;'></span>\" + getSavedPage() + ' / ' + currentTotalPages +\n"
        "                        '</div>' +\n"
        "                        '<div id=\"pageSliderContainer\" style=\"position:relative;width:32px;height:85vh;max-height:85%;background:transparent;touch-action:none;pointer-events:auto;cursor:grab;z-index:9999;\">' +\n"
        "                            '<div style=\"position:absolute;top:0;left:0;width:100%;height:88vh;max-height:88%;overflow:hidden;pointer-events:none;\">' +\n"
        "                                '<div id=\"pageTrack\" style=\"position:absolute;top:0;left:0;width:100%;transition:none;\"></div>' +\n"
        "                            '</div>' +\n"
        "                            '<div style=\"position:absolute;left:50%;top:50%;transform:translate(-50%, -50%);font-size:20px;font-weight:bold;color:#fff;--r:0.5em;border-inline:0.3em solid #0000;padding:0.3em 0.15em calc(var(--r) + 0.15em);clip-path:polygon(0 0, 100% 0, 100% 100%, calc(100% - 0.3em) calc(100% - var(--r)), 50% 100%, 0.3em calc(100% - var(--r)), 0 100%);width:36px;height:40px;white-space:nowrap;z-index:15;pointer-events:none;display:flex;align-items:center;justify-content:center;\">' +\n"
        "                                \"<span style='writing-mode:vertical-rl;text-orientation:mixed;'>📖</span>\" +\n"
        "                            '</div>' +\n"
        "                        '</div>' +\n"
        "                    '</div>';\n"
        "\n"
        "                host.insertAdjacentHTML('beforeend', overlayHTML);\n"
        "                updateOverlayPosition();\n"
        "            }\n"
        "\n"
        "            function updateOverlayPosition() {\n"
        "                var overlay = document.getElementById('pageScrollOverlay');\n"
        "                if (!overlay) return;\n"
        "\n"
        "                var isLandscape = window.matchMedia('(orientation: landscape)').matches;\n"
        "                var displayMode = isLandscape ? 'double' : 'single';\n"
        "                var isIPad = /iPad|Macintosh/.test(navigator.userAgent) && 'ontouchend' in document;\n"
        "\n"
        "                if (displayMode === 'single') {\n"
        "                    overlay.style.left = isIPad ? '15px' : '0px';\n"
        "                    overlay.style.transform = 'translateX(0)';\n"
        "                } else {\n"
        "                    overlay.style.left = '50%';\n"
        "                    overlay.style.transform = 'translateX(-50%)';\n"
        "                }\n"
        "            }\n"
        "\n"
        "            function showOverlay(duration) {\n"
        "                duration = duration || 3000;\n"
        "                var o = document.getElementById('pageScrollOverlay');\n"
        "                if (o) {\n"
        "                    o.style.opacity = '1';\n"
        "                    if (hideTimeout) clearTimeout(hideTimeout);\n"
        "                    hideTimeout = setTimeout(function () {\n"
        "                        if (o && !pageScrollDragging) o.style.opacity = '0';\n"
        "                    }, duration);\n"
        "                }\n"
        "            }\n"
        "\n"
        "            function showDisplay(duration) {\n"
        "                duration = duration || 3000;\n"
        "                var d = document.getElementById('pageDisplayCenter');\n"
        "                if (d) {\n"
        "                    d.style.opacity = '1';\n"
        "                    if (activeTimeout) clearTimeout(activeTimeout);\n"
        "                    activeTimeout = setTimeout(function () {\n"
        "                        if (d && !pageScrollDragging) d.style.opacity = '0';\n"
        "                    }, duration);\n"
        "                }\n"
        "            }\n"
        "\n"
        "            function updatePageDisplay(pageNum) {\n"
        "                var d = document.getElementById('pageDisplayCenter');\n"
        "                if (d) {\n"
        "                    d.innerHTML = \"<span style='font-family:monospace;font-style:normal;font-weight:bold;'></span>\" + pageNum + '/' + currentTotalPages;\n"
        "                    savePage(pageNum);\n"
        "                    showDisplay();\n"
        "                }\n"
        "            }\n"
        "\n"
        "            function createPageNotches() {\n"
        "                var track = document.getElementById('pageTrack');\n"
        "                var container = document.getElementById('pageSliderContainer');\n"
        "                if (!track || !container) return;\n"
        "                track.innerHTML = '';\n"
        "                var notchCount = Math.min(currentTotalPages, 51);\n"
        "                var containerHeight = container.offsetHeight || Math.max(120, window.innerHeight * 0.85);\n"
        "                var notchSpacing = containerHeight / Math.max(1, notchCount - 1);\n"
        "                var centerX = (container.offsetWidth || 32) / 2;\n"
        "                var centerIndex = Math.floor(notchCount / 2);\n"
        "                for (var i = 0; i < notchCount; i++) {\n"
        "                    var notch = document.createElement('div');\n"
        "                    notch.style.position = 'absolute';\n"
        "                    notch.style.borderRadius = '1px';\n"
        "                    notch.style.pointerEvents = 'none';\n"
        "                    var yPos = i * notchSpacing;\n"
        "                    var offsetFromCenter = i - centerIndex;\n"
        "                    if (offsetFromCenter === 0) {\n"
        "                        notch.style.width = '22px';\n"
        "                        notch.style.height = '3px';\n"
        "                        notch.style.left = (centerX - 11) + 'px';\n"
        "                        notch.style.backgroundColor = 'rgba(255,215,0,0.9)';\n"
        "                        notch.style.boxShadow = '0 0 4px rgba(255,215,0,0.5)';\n"
        "                    } else if (Math.abs(offsetFromCenter) % 5 === 0) {\n"
        "                        notch.style.width = '18px';\n"
        "                        notch.style.height = '2px';\n"
        "                        notch.style.left = (centerX - 9) + 'px';\n"
        "                        notch.style.backgroundColor = 'rgba(255,215,150,0.8)';\n"
        "                    } else {\n"
        "                        notch.style.width = '10px';\n"
        "                        notch.style.height = '1.5px';\n"
        "                        notch.style.left = (centerX - 5) + 'px';\n"
        "                        notch.style.backgroundColor = 'rgba(255,235,200,0.6)';\n"
        "                    }\n"
        "                    notch.style.top = yPos + 'px';\n"
        "                    track.appendChild(notch);\n"
        "                }\n"
        "                track.style.height = containerHeight + 'px';\n"
        "            }\n"
        "\n"
        "            function setTrackPosition(pageNum) {\n"
        "                var track = document.getElementById('pageTrack');\n"
        "                var container = document.getElementById('pageSliderContainer');\n"
        "                if (!track || !container) return;\n"
        "                var span = Math.max(1, currentTotalPages - 1);\n"
        "                var clampedPage = Math.max(1, Math.min(currentTotalPages, pageNum));\n"
        "                var progress = (clampedPage - 1) / span;\n"
        "                var containerHeight = container.offsetHeight || Math.max(120, window.innerHeight * 0.85);\n"
        "                var centerY = containerHeight / 2;\n"
        "                var scrollY = -(progress * containerHeight) + centerY;\n"
        "                track.style.transform = 'translateY(' + scrollY + 'px)';\n"
        "            }\n"
        "\n"
        "            function setupPageScrolling() {\n"
        "                var $ = window.jQuery;\n"
        "                var container = document.getElementById('pageSliderContainer');\n"
        "                var track = document.getElementById('pageTrack');\n"
        "                var overlay = document.getElementById('pageScrollOverlay');\n"
        "                if (!container || !track) return;\n"
        "\n"
        "                function getPageFromScroll(scrollY) {\n"
        "                    var containerHeight = container.offsetHeight || 1;\n"
        "                    var centerY = containerHeight / 2;\n"
        "                    var progress = (-scrollY + centerY) / containerHeight;\n"
        "                    var clamped = Math.max(0, Math.min(1, progress));\n"
        "                    return Math.floor(clamped * Math.max(1, currentTotalPages - 1)) + 1;\n"
        "                }\n"
        "\n"
        "                function updatePageFromScroll(scrollY) {\n"
        "                    if (!pageScrollDragging) return;\n"
        "                    var pageNum = getPageFromScroll(scrollY);\n"
        "                    updatePageDisplay(pageNum);\n"
        "                    if (typeof safeTurnPage === 'function') safeTurnPage(pageNum);\n"
        "                }\n"
        "\n"
        "                function startDrag() {\n"
        "                    pageScrollDragging = true;\n"
        "                    window.pageScrollDragging = true;\n"
        "                    showOverlay(2000);\n"
        "                    container.style.cursor = 'grabbing';\n"
        "                    if (hideTimeout) clearTimeout(hideTimeout);\n"
        "                    if (activeTimeout) clearTimeout(activeTimeout);\n"
        "                }\n"
        "\n"
        "                function endDrag() {\n"
        "                    pageScrollDragging = false;\n"
        "                    window.pageScrollDragging = false;\n"
        "                    container.style.cursor = 'grab';\n"
        "                    var m = (track.style.transform || '').match(/translateY\\(([^)]+)\\)/);\n"
        "                    var scroll = parseFloat(m ? m[1] : 0) || 0;\n"
        "                    var pageNum = getPageFromScroll(scroll);\n"
        "                    setTrackPosition(pageNum);\n"
        "                    updatePageDisplay(pageNum);\n"
        "                    if (hideTimeout) clearTimeout(hideTimeout);\n"
        "                    hideTimeout = setTimeout(function () {\n"
        "                        var o = document.getElementById('pageScrollOverlay');\n"
        "                        if (o && !pageScrollDragging) o.style.opacity = '0';\n"
        "                    }, 2000);\n"
        "                    if (activeTimeout) clearTimeout(activeTimeout);\n"
        "                    activeTimeout = setTimeout(function () {\n"
        "                        var d = document.getElementById('pageDisplayCenter');\n"
        "                        if (d && !pageScrollDragging) d.style.opacity = '0';\n"
        "                    }, 2000);\n"
        "                }\n"
        "\n"
        "                container.addEventListener('mousedown', function (e) {\n"
        "                    e.preventDefault();\n"
        "                    startDrag();\n"
        "                    pageTrackStartY = e.clientY;\n"
        "                    var transform = track.style.transform;\n"
        "                    var m = transform && transform.indexOf('translateY') !== -1 ? transform.match(/translateY\\(([^)]+)\\)/) : null;\n"
        "                    pageTrackStartScroll = m ? (parseFloat(m[1]) || 0) : 0;\n"
        "                    updatePageDisplay(getPageFromScroll(pageTrackStartScroll));\n"
        "                });\n"
        "\n"
        "                document.addEventListener('mousemove', function (e) {\n"
        "                    if (!pageScrollDragging) return;\n"
        "                    e.preventDefault();\n"
        "                    var delta = e.clientY - pageTrackStartY;\n"
        "                    var newScroll = pageTrackStartScroll + delta;\n"
        "                    track.style.transform = 'translateY(' + newScroll + 'px)';\n"
        "                    updatePageFromScroll(newScroll);\n"
        "                });\n"
        "\n"
        "                document.addEventListener('mouseup', function () {\n"
        "                    if (pageScrollDragging) endDrag();\n"
        "                });\n"
        "\n"
        "                container.addEventListener('touchstart', function (e) {\n"
        "                    e.preventDefault();\n"
        "                    startDrag();\n"
        "                    pageTrackStartY = e.touches[0].clientY;\n"
        "                    var transform = track.style.transform;\n"
        "                    var m = transform && transform.indexOf('translateY') !== -1 ? transform.match(/translateY\\(([^)]+)\\)/) : null;\n"
        "                    pageTrackStartScroll = m ? (parseFloat(m[1]) || 0) : 0;\n"
        "                    updatePageDisplay(getPageFromScroll(pageTrackStartScroll));\n"
        "                }, { passive: false });\n"
        "\n"
        "                container.addEventListener('touchmove', function (e) {\n"
        "                    e.preventDefault();\n"
        "                    if (!pageScrollDragging) return;\n"
        "                    var delta = e.touches[0].clientY - pageTrackStartY;\n"
        "                    var newScroll = pageTrackStartScroll + delta;\n"
        "                    track.style.transform = 'translateY(' + newScroll + 'px)';\n"
        "                    updatePageFromScroll(newScroll);\n"
        "                }, { passive: false });\n"
        "\n"
        "                container.addEventListener('touchend', function (e) {\n"
        "                    if (pageScrollDragging) endDrag();\n"
        "                    e.preventDefault();\n"
        "                });\n"
        "\n"
        "                var $magazine = $ ? $('#magazine') : null;\n"
        "                if ($magazine && $magazine.turn) {\n"
        "                    $magazine.bind('turned', function (e, page) {\n"
        "                        if (!pageScrollDragging) {\n"
        "                            setTrackPosition(page);\n"
        "                            updatePageDisplay(page);\n"
        "                        }\n"
        "                    });\n"
        "                }\n"
        "\n"
        "                var savedPage = getSavedPage();\n"
        "                setTimeout(function () {\n"
        "                    createPageNotches();\n"
        "                    setTrackPosition(savedPage);\n"
        "                    var d = document.getElementById('pageDisplayCenter');\n"
        "                    if (d) {\n"
        "                        d.innerHTML = \"<span style='font-family:monospace;font-style:normal;font-weight:bold;'></span>\" + savedPage + '/' + currentTotalPages;\n"
        "                    }\n"
        "                    if (overlay && !hideTimeout) showOverlay(4000);\n"
        "                    if (d && !activeTimeout) showDisplay(4000);\n"
        "                }, 100);\n"
        "            }\n"
        "\n"
        "            function init() {\n"
        "                if (!document.body) { setTimeout(init, 50); return; }\n"
        "                createScrollOverlay();\n"
        "                var savedPage = getSavedPage();\n"
        "                createPageNotches();\n"
        "                setTrackPosition(savedPage);\n"
        "                var d = document.getElementById('pageDisplayCenter');\n"
        "                if (d) {\n"
        "                    d.innerHTML = \"<span style='font-family:monospace;font-style:normal;font-weight:bold;'></span>\" + savedPage + '/' + currentTotalPages;\n"
        "                }\n"
        "                showOverlay(4000);\n"
        "                showDisplay(4000);\n"
        "\n"
        "                var attempts = 0;\n"
        "                var interval = setInterval(function () {\n"
        "                    attempts++;\n"
        "                    var $ = window.jQuery;\n"
        "                    var $magazine = ($ && $('#magazine').length) ? $('#magazine') : null;\n"
        "                    if (($magazine && $magazine.data('turn') && typeof $magazine.turn('page') !== 'undefined') || attempts > 50) {\n"
        "                        clearInterval(interval);\n"
        "                        setTimeout(setupPageScrolling, 200);\n"
        "                    }\n"
        "                }, 100);\n"
        "            }\n"
        "\n"
        "            if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);\n"
        "            else init();\n"
        "        })();\n"
        "    </script>\n"
        "    <script>\n"
        "        (function fixiOSHeight() {\n"
        "            if (/iPad|iPhone|iPod/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1)) {\n"
        "                function adjustHeight() {\n"
        "                    if (!document.body) return;\n"
        "                    var vh = window.visualViewport ? window.visualViewport.height : window.innerHeight;\n"
        "                    var magazine = document.getElementById('magazine');\n"
        "                    if (magazine) {\n"
        "                        magazine.style.height = vh + 'px';\n"
        "                        magazine.style.top = '0';\n"
        "                        magazine.style.position = 'absolute';\n"
        "                    }\n"
        "                    document.body.style.margin = '0';\n"
        "                    document.body.style.padding = '0';\n"
        "                    document.body.style.top = '0';\n"
        "                    document.body.style.position = 'fixed';\n"
        "                    document.documentElement.style.margin = '0';\n"
        "                    document.documentElement.style.padding = '0';\n"
        "                    document.documentElement.style.top = '0';\n"
        "                    var slider = document.getElementById('pageSliderContainer'), ribbon = document.querySelector('.vertical-ribbon-base'), overlay = document.getElementById('pageScrollOverlay');\n"
        "                    if (slider) {\n"
        "                        slider.style.height = (vh * 0.85) + 'px';\n"
        "                        slider.style.maxHeight = (vh * 0.85) + 'px';\n"
        "                        slider.style.top = 'auto';\n"
        "                        slider.style.bottom = 'auto';\n"
        "                    }\n"
        "                    if (ribbon) {\n"
        "                        ribbon.style.height = (vh * 0.85) + 'px';\n"
        "                        ribbon.style.maxHeight = (vh * 0.85) + 'px';\n"
        "                    }\n"
        "                    if (overlay) {\n"
        "                        overlay.style.top = '0';\n"
        "                        overlay.style.bottom = '0';\n"
        "                    }\n"
        "                }\n"
        "                adjustHeight();\n"
        "                if (window.visualViewport) window.visualViewport.addEventListener('resize', adjustHeight);\n"
        "                window.addEventListener('resize', adjustHeight);\n"
        "                window.addEventListener('orientationchange', function () { setTimeout(adjustHeight, 50); });\n"
        "                setTimeout(adjustHeight, 100);\n"
        "            }\n"
        "        })();\n"
        "    </script>\n"
        "    <script>\n"
        "        (function () {\n"
        "            var wheelTimeout = null, lastScrollTime = 0, isScrolling = false;\n"
        "            var scrollThrottle = 80;\n"
        "            var totalNum = " + str(page_count_num) + ";\n"
        "            function getPageFromScroll(scrollY) {\n"
        "                var container = document.getElementById('pageSliderContainer');\n"
        "                if (!container) return 1;\n"
        "                var containerHeight = container.offsetHeight || 1, centerY = containerHeight / 2;\n"
        "                var progress = (-scrollY + centerY) / containerHeight;\n"
        "                var clamped = Math.max(0, Math.min(1, progress));\n"
        "                return Math.floor(clamped * Math.max(1, totalNum - 1)) + 1;\n"
        "            }\n"
        "            function setTrackPosition(pageNum) {\n"
        "                var track = document.getElementById('pageTrack'), container = document.getElementById('pageSliderContainer');\n"
        "                if (!track || !container) return;\n"
        "                var span = Math.max(1, totalNum - 1);\n"
        "                var clampedPage = Math.max(1, Math.min(totalNum, pageNum));\n"
        "                var progress = (clampedPage - 1) / span, containerHeight = container.offsetHeight || 1, centerY = containerHeight / 2;\n"
        "                var scrollY = -(progress * containerHeight) + centerY;\n"
        "                track.style.transform = 'translateY(' + scrollY + 'px)';\n"
        "            }\n"
        "            function updatePageDisplayWithoutSave(pageNum) {\n"
        "                var display = document.getElementById('pageDisplayCenter');\n"
        "                if (display) {\n"
        "                    display.innerHTML = \"<span style='font-family:monospace;font-style:normal;font-weight:bold;'></span>\" + pageNum + '/' + totalNum;\n"
        "                }\n"
        "            }\n"
        "            function savePageAndUpdateDisplay(pageNum) {\n"
        "                var display = document.getElementById('pageDisplayCenter');\n"
        "                if (display) {\n"
        "                    display.innerHTML = \"<span style='font-family:monospace;font-style:normal;font-weight:bold;'></span>\" + pageNum + '/' + totalNum;\n"
        "                    try { localStorage.setItem('flipbook_last_page_' + title, pageNum); } catch (e) {}\n"
        "                }\n"
        "            }\n"
        "            function handleWheel(e) {\n"
        "                if (window.pageScrollDragging) return;\n"
        "                var container = document.getElementById('pageSliderContainer'), track = document.getElementById('pageTrack');\n"
        "                if (!container || !track) return;\n"
        "                var now = Date.now();\n"
        "                if (now - lastScrollTime < scrollThrottle) return;\n"
        "                lastScrollTime = now;\n"
        "                e.preventDefault();\n"
        "                var overlay = document.getElementById('pageScrollOverlay'), display = document.getElementById('pageDisplayCenter');\n"
        "                if (overlay) overlay.style.opacity = '1';\n"
        "                if (display) display.style.opacity = '1';\n"
        "                if (window.wheelHideTimeout) clearTimeout(window.wheelHideTimeout);\n"
        "                if (window.wheelDisplayTimeout) clearTimeout(window.wheelDisplayTimeout);\n"
        "                window.wheelHideTimeout = setTimeout(function () {\n"
        "                    if (overlay && !window.pageScrollDragging && !isScrolling) overlay.style.opacity = '0';\n"
        "                }, 1500);\n"
        "                window.wheelDisplayTimeout = setTimeout(function () {\n"
        "                    if (display && !window.pageScrollDragging && !isScrolling) display.style.opacity = '0';\n"
        "                }, 1500);\n"
        "                var m = (track.style.transform || '').match(/translateY\\(([^)]+)\\)/);\n"
        "                var currentScroll = m ? (parseFloat(m[1]) || 0) : 0;\n"
        "                var sensitivity = 1.5, delta = e.deltaY * sensitivity;\n"
        "                var newScroll = currentScroll + delta;\n"
        "                var containerHeight = container.offsetHeight || 1, centerY = containerHeight / 2;\n"
        "                var minScroll = -centerY, maxScroll = containerHeight - centerY;\n"
        "                newScroll = Math.max(minScroll, Math.min(maxScroll, newScroll));\n"
        "                track.style.transform = 'translateY(' + newScroll + 'px)';\n"
        "                var pageNum = getPageFromScroll(newScroll);\n"
        "                updatePageDisplayWithoutSave(pageNum);\n"
        "                if (typeof safeTurnPage === 'function') safeTurnPage(pageNum);\n"
        "                if (wheelTimeout) clearTimeout(wheelTimeout);\n"
        "                wheelTimeout = setTimeout(function () {\n"
        "                    isScrolling = true;\n"
        "                    var m2 = (track.style.transform || '').match(/translateY\\(([^)]+)\\)/);\n"
        "                    var finalScroll = m2 ? (parseFloat(m2[1]) || 0) : 0;\n"
        "                    var finalPage = getPageFromScroll(finalScroll);\n"
        "                    setTrackPosition(finalPage);\n"
        "                    savePageAndUpdateDisplay(finalPage);\n"
        "                    if (typeof safeTurnPage === 'function') safeTurnPage(finalPage);\n"
        "                    setTimeout(function () { isScrolling = false; }, 200);\n"
        "                }, 100);\n"
        "            }\n"
        "            function initWheelScrolling() {\n"
        "                window.currentTotalPages = totalNum;\n"
        "                window.pageScrollDragging = false;\n"
        "                window.addEventListener('wheel', handleWheel, { passive: false });\n"
        "            }\n"
        "            if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', initWheelScrolling);\n"
        "            else initWheelScrolling();\n"
        "        })();\n"
        "    </script>\n"
        "    <script>\n"
        "        // Prevent iOS swipe back gesture\n"
        "        document.addEventListener('touchstart', function (e) {\n"
        "            if (e.touches.length === 1 && e.touches[0].clientX < 20) {\n"
        "                e.preventDefault();\n"
        "            }\n"
        "        }, { passive: false });\n"
        "\n"
        "        (function attachMagazineSwipeGuard() {\n"
        "            function bindGuard() {\n"
        "                var $ = window.jQuery;\n"
        "                if ($ && $('#magazine').length) {\n"
        "                    $('#magazine').on('touchstart', function (e) {\n"
        "                        var touches = (e.originalEvent && e.originalEvent.touches) || e.touches;\n"
        "                        if (touches && touches.length === 1 && touches[0].clientX < 20) {\n"
        "                            e.preventDefault();\n"
        "                            return false;\n"
        "                        }\n"
        "                    });\n"
        "                    return true;\n"
        "                }\n"
        "                return false;\n"
        "            }\n"
        "            if (!bindGuard()) {\n"
        "                var t = setInterval(function () {\n"
        "                    if (bindGuard()) clearInterval(t);\n"
        "                }, 100);\n"
        "                setTimeout(function () { clearInterval(t); }, 5000);\n"
        "            }\n"
        "        })();\n"
        "    </script>\n"
        "</body>\n"
        "</html>"
    )


def create_zip_archive(source_dir: Path, zip_path: Path) -> None:
    if zip_path.exists():
        zip_path.unlink()
    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for file_path in sorted(source_dir.rglob("*")):
            if file_path.is_file():
                zf.write(file_path, arcname=str(file_path.relative_to(source_dir)))


def upload_release_asset(repo: str, tag: str, release_title: str, notes: str, zip_path: Path) -> str:
    if not shutil.which("gh"):
        raise RuntimeError("GitHub CLI ('gh') is required to create/upload release assets.")

    view_res = subprocess.run(
        ["gh", "release", "view", tag, "--repo", repo],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        check=False,
    )

    if view_res.returncode != 0:
        subprocess.run(
            [
                "gh",
                "release",
                "create",
                tag,
                str(zip_path),
                "--repo",
                repo,
                "--title",
                release_title[:250],
                "--notes",
                notes,
            ],
            check=True,
        )
    else:
        subprocess.run(
            [
                "gh",
                "release",
                "upload",
                tag,
                str(zip_path),
                "--repo",
                repo,
                "--clobber",
            ],
            check=True,
        )

    return f"https://github.com/{repo}/releases/download/{tag}/{zip_path.name}"


def update_catalog_json(catalog_path: Path, entry: dict) -> None:
    wrapper_mode = False
    items = []

    if catalog_path.exists():
        raw = catalog_path.read_text(encoding="utf-8").strip()
        if raw:
            parsed = json.loads(raw)
            if isinstance(parsed, dict) and isinstance(parsed.get("history"), list):
                wrapper_mode = True
                items = parsed["history"]
            elif isinstance(parsed, list):
                items = parsed
            else:
                raise RuntimeError(f"Unsupported JSON structure in {catalog_path}")

    deduped = [x for x in items if not (isinstance(x, dict) and x.get("id") == entry["id"])]
    deduped.insert(0, entry)

    output_obj = {"success": True, "history": deduped} if wrapper_mode else deduped
    catalog_path.write_text(json.dumps(output_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Convert PDF or CBZ URL into flipbook ZIP release and update JSON.")
    parser.add_argument("--url", required=True, help="Public PDF or CBZ URL")
    parser.add_argument("--title", default="", help="Optional display title")
    parser.add_argument("--format", default="auto", choices=["auto", "pdf", "cbz"], help="Source format")
    parser.add_argument("--domain", default=os.environ.get("DOMAIN_NAME", ""), help="Optional domain for OG tags")
    parser.add_argument(
        "--raw-dir",
        default=os.environ.get("FLIPBOOK_RAW_DIR", DEFAULT_RAW_DIR),
        help="Base folder for per-filename raw flipbook directories (default: raw_flipbooks)",
    )
    parser.add_argument(
        "--html-proxy",
        default=os.environ.get("FLIPBOOK_HTML_PROXY", DEFAULT_HTML_PROXY),
        help="HTML viewer proxy prefix (default: https://html.macosxjs.com/?)",
    )
    parser.add_argument("--favs-dir", default="flipbookfavs", help="Directory to save cover, square favicon & OG meta images")
    parser.add_argument("--catalog", default="magazines.json", help="Path to catalog JSON file")
    parser.add_argument("--progress", default="progress", help="Progress directory or magazin-progress.json path")
    parser.add_argument("--progress-interval-pages", type=int, default=10, help="Update progress every N pages")
    parser.add_argument("--progress-interval-sec", type=float, default=10.0, help="Minimum seconds between page progress writes")
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", ""), help="owner/repo for GitHub Releases")
    parser.add_argument("--skip-release", action="store_true", help="Build ZIP locally without calling gh release")
    parser.add_argument("--keep-dir", default="", help="Optional output folder to copy extracted flipbook files into")
    args = parser.parse_args()

    source_url = args.url.strip()
    if not source_url.startswith(("http://", "https://")):
        raise RuntimeError("URL must start with http:// or https://")

    display_title = args.title.strip() or infer_title_from_url(source_url)
    pdf_name = sanitize_pdf_name(display_title)
    slug = make_slug(pdf_name)
    cache_key = hashlib.md5(source_url.encode("utf-8")).hexdigest().lower()
    favs_dir = Path(args.favs_dir)
    progress_root = resolve_progress_root(args.progress)
    summary_file = resolve_progress_summary_file(args.progress, progress_root)
    requested_fmt = (args.format or "auto").strip().lower()

    raw_base_dir = Path((args.keep_dir or args.raw_dir or DEFAULT_RAW_DIR).strip().strip("/"))
    per_book_raw_dir = raw_base_dir / pdf_name
    raw_repo = (args.repo or "igiteam/flipbook").strip().strip("/")
    raw_html_url = (
        f"https://raw.githubusercontent.com/{raw_repo}/refs/heads/main/"
        f"{per_book_raw_dir.as_posix().lstrip('./')}/{pdf_name}_flipbook.html"
    )
    proxy_prefix = args.html_proxy or DEFAULT_HTML_PROXY
    if not proxy_prefix.endswith(("?", "=")):
        proxy_prefix = proxy_prefix + ("&" if "?" in proxy_prefix else "?")
    proxied_html_url = f"{proxy_prefix}{quote(raw_html_url, safe='')}"

    def record_progress(
        stage: str,
        status: str,
        message: str,
        percent: int,
        current_page: int = 0,
        total_pages: int = 0,
        fmt_val: str | None = None,
        extra: dict | None = None,
    ) -> None:
        write_progress_state(
            progress_root,
            summary_file,
            cache_key,
            title=pdf_name,
            display_title=display_title,
            source_url=source_url,
            fmt=fmt_val or requested_fmt,
            stage=stage,
            status=status,
            message=message,
            percent=percent,
            current_page=current_page,
            total_pages=total_pages,
            extra=extra,
        )

    record_progress(
        stage="starting",
        status="in_progress",
        message="Starting flipbook job...",
        percent=2,
    )

    try:
        with tempfile.TemporaryDirectory() as tmp_root_str:
            tmp_root = Path(tmp_root_str)
            download_path = tmp_root / "input_archive"
            flipbook_dir = tmp_root / f"flipbook_{cache_key}"
            flipbook_dir.mkdir(parents=True, exist_ok=True)

            print(f"Downloading source: {source_url}", flush=True)
            record_progress(
                stage="downloading",
                status="in_progress",
                message="Downloading source archive...",
                percent=5,
            )
            magic = download_file(source_url, download_path)
            fmt = detect_format(source_url, args.format, magic)
            print(f"Detected format: {fmt.upper()}", flush=True)

            last_progress_write = 0.0
            page_step = max(1, args.progress_interval_pages)
            sec_step = max(1.0, args.progress_interval_sec)

            def handle_page_progress(page_num: int, total: int) -> None:
                nonlocal last_progress_write
                now = time.monotonic()
                is_milestone = (
                    page_num == 1
                    or page_num == total
                    or (page_num % page_step == 0)
                    or ((now - last_progress_write) >= sec_step)
                )
                if not is_milestone:
                    return
                last_progress_write = now
                pct = 12 + int(((page_num / max(1, total)) * 60))
                verb = "Rendering" if fmt == "pdf" else "Extracting"
                record_progress(
                    stage="rendering",
                    status="in_progress",
                    message=f"{verb} page {page_num} of {total}",
                    percent=pct,
                    current_page=page_num,
                    total_pages=total,
                    fmt_val=fmt,
                )

            if fmt == "pdf":
                page_count = render_pdf_to_pages(download_path, flipbook_dir, pdf_name, on_page=handle_page_progress)
            else:
                page_count = extract_cbz_to_pages(download_path, flipbook_dir, pdf_name, on_page=handle_page_progress)

            print(f"Rendered/extracted {page_count} page(s)", flush=True)
            record_progress(
                stage="assets",
                status="in_progress",
                message=f"Saving cover, favicon, OG image, and HTML for {page_count} pages...",
                percent=75,
                current_page=page_count,
                total_pages=page_count,
                fmt_val=fmt,
            )

            first_page_png = flipbook_dir / f"{pdf_name}_page_1.png"
            cover_rel = create_unmodified_cover(first_page_png, favs_dir, cache_key)
            favicon_rel = create_square_favicon(first_page_png, favs_dir, cache_key, size=512)
            og_rel = create_meta_og_image(first_page_png, favs_dir, cache_key, display_title, page_count)

            repo_prefix = f"https://raw.githubusercontent.com/{args.repo}/refs/heads/main" if args.repo else ""
            cover_url = f"{repo_prefix}/{cover_rel}" if (repo_prefix and cover_rel) else DEFAULT_PLACEHOLDER_COVER
            icon_url = f"{repo_prefix}/{favicon_rel}" if (repo_prefix and favicon_rel) else DEFAULT_ICON_SVG
            og_image_url = f"{repo_prefix}/{og_rel}" if (repo_prefix and og_rel) else cover_url

            html_content = generate_flipbook_html(
                title=pdf_name,
                page_count=page_count,
                thumbnail_url=icon_url,
                og_image_url=og_image_url,
                cache_key=cache_key,
                domain=args.domain.strip(),
                html_url=proxied_html_url,
            )
            (flipbook_dir / f"{pdf_name}_flipbook.html").write_text(html_content, encoding="utf-8")
            (flipbook_dir / "index.html").write_text(html_content, encoding="utf-8")

            if per_book_raw_dir.exists():
                shutil.rmtree(per_book_raw_dir)
            shutil.copytree(flipbook_dir, per_book_raw_dir)

            record_progress(
                stage="packaging",
                status="in_progress",
                message="Packaging flipbook ZIP archive...",
                percent=82,
                current_page=page_count,
                total_pages=page_count,
                fmt_val=fmt,
                extra={"raw_dir": per_book_raw_dir.as_posix()},
            )

            zip_filename = f"flipbook_{cache_key}.zip"
            zip_path = tmp_root / zip_filename
            create_zip_archive(flipbook_dir, zip_path)
            zip_bytes = zip_path.stat().st_size
            zip_mb = round(zip_bytes / (1024 * 1024), 2)
            print(f"Packaged ZIP: {zip_path.name} ({zip_bytes} bytes / {zip_mb} MB)", flush=True)

            tag = f"flipbook-{slug}-{cache_key[:10]}"
            if args.skip_release:
                zip_url = f"https://github.com/{args.repo or 'owner/repo'}/releases/download/{tag}/{zip_filename}"
            else:
                if not args.repo:
                    raise RuntimeError("--repo or GITHUB_REPOSITORY is required for GitHub Release upload.")
                record_progress(
                    stage="uploading",
                    status="in_progress",
                    message=f"Uploading {zip_filename} ({zip_mb} MB) to GitHub Release...",
                    percent=88,
                    current_page=page_count,
                    total_pages=page_count,
                    fmt_val=fmt,
                    extra={"zip_size_mb": zip_mb, "release_tag": tag, "raw_dir": per_book_raw_dir.as_posix()},
                )
                zip_url = upload_release_asset(
                    repo=args.repo,
                    tag=tag,
                    release_title=f"{display_title} ({page_count}p)",
                    notes=f"Format: {fmt.upper()}\nSource URL: {source_url}",
                    zip_path=zip_path,
                )

            record_progress(
                stage="catalog",
                status="in_progress",
                message="Updating magazines.json catalog...",
                percent=95,
                current_page=page_count,
                total_pages=page_count,
                fmt_val=fmt,
                extra={"zip_size_mb": zip_mb, "release_tag": tag, "zip_url": zip_url, "raw_dir": per_book_raw_dir.as_posix()},
            )

            now_dt = datetime.now(timezone.utc)
            entry = {
                "id": cache_key,
                "title": pdf_name,
                "format": fmt,
                "page_count": page_count,
                "created_at": now_dt.isoformat(),
                "timestamp": int(now_dt.timestamp()),
                "html_url": proxied_html_url,
                "raw_html_url": raw_html_url,
                "zip_url": zip_url,
                "cover_url": cover_url,
                "og_image_url": og_image_url,
                "release_tag": tag,
                "source": "url",
                "source_url": source_url,
                "original_name": display_title,
                "display_title": display_title,
            }

            update_catalog_json(Path(args.catalog), entry)
            print(f"Updated {args.catalog} with ID {cache_key} ({zip_url})", flush=True)

            record_progress(
                stage="completed",
                status="completed",
                message=f"Completed {page_count} pages ({zip_mb} MB ZIP)",
                percent=100,
                current_page=page_count,
                total_pages=page_count,
                fmt_val=fmt,
                extra={
                    "zip_size_mb": zip_mb,
                    "release_tag": tag,
                    "zip_url": zip_url,
                    "cover_url": cover_url,
                    "og_image_url": og_image_url,
                    "html_url": proxied_html_url,
                    "raw_html_url": raw_html_url,
                    "raw_dir": per_book_raw_dir.as_posix(),
                },
            )
    except Exception as exc:
        record_progress(
            stage="error",
            status="failed",
            message=str(exc),
            percent=100,
        )
        raise

    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
