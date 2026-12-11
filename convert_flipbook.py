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
    "https://raw.githubusercontent.com/igiteam/pdftoflipbook/refs/heads/main/jquery-1.12.4.min.js",
    "https://cdn.jsdelivr.net/gh/igiteam/flipbook@main/jquery-1.12.4.min.js",
    "https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/jquery-1.12.4.min.js",
    "jquery-1.12.4.min.js",
]
TURN_FALLBACK_URLS = [
    "https://raw.githubusercontent.com/igiteam/pdftoflipbook/refs/heads/main/magazine_turn.js",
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
    """Flipbook HTML matching the PC_Zone layout/engine with background-image pages and safe $ guards."""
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

    return f"""<!DOCTYPE html>
<html>
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0, user-scalable=no">
    <meta name="apple-mobile-web-app-capable" content="yes">
    <meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">

    <!-- Favicons -->
    <link rel="icon" type="image/png" href="{icon_url}">
    <link rel="apple-touch-icon" href="{icon_url}" sizes="180x180">

    <!-- Open Graph / Social Media Meta Tags -->
    <meta property="og:title" content="{safe_title} - Interactive Flipbook">
    <meta property="og:description" content="Interactive flipbook magazine with {page_count_num} pages. Read online with realistic page-turning effects.">
    <meta property="og:image" content="{og_img}">
    <meta property="og:image:width" content="1200">
    <meta property="og:image:height" content="630">
    <meta property="og:image:alt" content="{safe_title} flipbook cover">
    <meta property="og:type" content="website">
    <meta property="og:url" content="{og_url}">
    <meta property="og:site_name" content="PDF to FlipBook">

    <!-- Twitter Card -->
    <meta name="twitter:card" content="summary_large_image">
    <meta name="twitter:title" content="{safe_title} - FlipBook">
    <meta name="twitter:description" content="Interactive flipbook magazine with {page_count_num} pages">
    <meta name="twitter:image" content="{og_img}">
    <meta name="twitter:image:alt" content="{safe_title} flipbook preview">

    <meta property="og:locale" content="en_US">
    <title>{safe_title} - FlipBook</title>
    <script type="text/javascript" src="https://raw.githubusercontent.com/igiteam/pdftoflipbook/refs/heads/main/jquery-1.12.4.min.js"></script>
    <script type="text/javascript" src="https://raw.githubusercontent.com/igiteam/pdftoflipbook/refs/heads/main/magazine_turn.js"></script>
    <style>
        *, *::before, *::after {{
            margin: 0;
            padding: 0;
            box-sizing: border-box;
        }}

        body {{
            background: #2c3e50;
            display: flex;
            justify-content: center;
            align-items: center;
            min-height: 100vh;
            font-family: 'Segoe UI', Arial, sans-serif;
            padding: 0px;
            overflow: hidden;
            position: fixed;
            top: 0;
            left: 0;
            right: 0;
            bottom: 0;
            -webkit-overflow-scrolling: touch;
            overscroll-behavior: none;
        }}

        #magazine {{
            width: 100vw;
            height: 100vh;
            background: #fff;
            overscroll-behavior: none;
        }}

        #magazine .turn-page {{
            background-size: 100.5% 100.5% !important;
            background-position: center;
            background-repeat: no-repeat;
            background-color: #cbcbcb63;
        }}

        html {{
            overflow: hidden;
            position: fixed;
            width: 100%;
            height: 100%;
            overscroll-behavior: none;
            touch-action: pan-y pinch-zoom;
        }}

        .turn-page.loading {{
            position: relative;
        }}

        .turn-page.loading::after {{
            content: "📰";
            position: absolute;
            top: 50%;
            left: 50%;
            transform: translate(-50%, -50%);
            font-size: 40px;
            animation: spin 1s linear infinite;
            pointer-events: none;
        }}

        @keyframes spin {{
            from {{
                transform: translate(-50%, -50%) rotate(0deg);
            }}
            to {{
                transform: translate(-50%, -50%) rotate(360deg);
            }}
        }}

        @media (hover: none) and (pointer: coarse) {{
            html, body {{
                margin: 0 !important;
                padding: 0 !important;
                top: 0 !important;
                left: 0 !important;
                position: fixed !important;
            }}
            body {{
                display: block !important;
                align-items: flex-start !important;
                justify-content: flex-start !important;
            }}
            #magazine {{
                top: 0 !important;
                left: 0 !important;
                position: absolute !important;
                margin: 0 !important;
            }}
            #pageScrollOverlay {{
                top: 0 !important;
                bottom: 0 !important;
                transform: translateX(-50%) !important;
            }}
        }}

        /* Fix for ALL elements during zoom - not just the magazine */
        html, body {{
            height: 100% !important;
            min-height: 100% !important;
            overflow: hidden !important;
            position: fixed !important;
            top: 0 !important;
            left: 0 !important;
            right: 0 !important;
            bottom: 0 !important;
            width: 100% !important;
        }}

        #magazine {{
            height: 100% !important;
            min-height: 100% !important;
            width: 100% !important;
            position: absolute !important;
            top: 0 !important;
            left: 0 !important;
        }}

        #magazine.single-mode {{
            height: 100% !important;
            min-height: 100% !important;
        }}

        #magazine.single-mode .turn-page {{
            height: 100% !important;
            min-height: 100% !important;
            background-size: contain !important;
            background-position: center !important;
            background-repeat: no-repeat !important;
        }}
    </style>
</head>
<body>
    <div id="magazine"></div>
    <script>
        const totalPages = {page_count_num};
        const title = '{safe_title}';
        const isLocalFile = window.location.protocol === 'file:';
        window.__FLIPBOOK_IS_LOCAL__ = isLocalFile;

        const LOCAL_JQUERY_URLS = ['jquery-1.12.4.min.js', './jquery-1.12.4.min.js'];
        const REMOTE_JQUERY_URLS = {json.dumps(JQUERY_FALLBACK_URLS)};
        const LOCAL_TURN_URLS = ['magazine_turn.js', './magazine_turn.js'];
        const REMOTE_TURN_URLS = {json.dumps(TURN_FALLBACK_URLS)};

        const JQUERY_URLS = isLocalFile
            ? LOCAL_JQUERY_URLS.concat(REMOTE_JQUERY_URLS)
            : REMOTE_JQUERY_URLS.concat(LOCAL_JQUERY_URLS);
        const TURN_URLS = isLocalFile
            ? LOCAL_TURN_URLS.concat(REMOTE_TURN_URLS)
            : REMOTE_TURN_URLS.concat(LOCAL_TURN_URLS);

        let currentPageNumber = 1;
        let turnInstance = null;
        let isRebuilding = false;
        let loadedPages = new Set();
        let loadingPages = new Set();
        let preloadQueue = [];

        function getJQ() {{
            var jq = window.jQuery || window.$;
            if (jq && !window.jQuery) window.jQuery = jq;
            if (jq && !window.$) window.$ = jq;
            return jq || null;
        }}

        function getSavedPage() {{
            const storageKey = 'flipbook_last_page_' + title;
            try {{
                const saved = localStorage.getItem(storageKey);
                if (saved && !isNaN(saved) && saved >= 1 && saved <= totalPages) {{
                    return parseInt(saved, 10);
                }}
            }} catch (e) {{}}
            return 1;
        }}

        function savePage(pageNum) {{
            const storageKey = 'flipbook_last_page_' + title;
            try {{
                localStorage.setItem(storageKey, pageNum);
            }} catch (e) {{}}
        }}

        function createMagazine() {{
            var $ = getJQ();
            if (!$) return;
            const magazine = $('#magazine');
            if (!magazine.length) return;
            magazine.empty();
            for (let i = 1; i <= totalPages; i++) {{
                const pageDiv = $('<div>')
                    .addClass('turn-page loading')
                    .attr('data-page', i)
                    .attr('data-loaded', 'false');
                magazine.append(pageDiv);
            }}
        }}

        function loadPageImage(pageNum, priority = false) {{
            return new Promise((resolve) => {{
                if (loadedPages.has(pageNum) || loadingPages.has(pageNum)) {{
                    resolve();
                    return;
                }}
                var $ = getJQ();
                const pageDiv = $ ? $('.turn-page[data-page="' + pageNum + '"]') : null;
                if (!pageDiv || !pageDiv.length) {{
                    resolve();
                    return;
                }}
                if (pageDiv.attr('data-loaded') === 'true') {{
                    loadedPages.add(pageNum);
                    resolve();
                    return;
                }}
                loadingPages.add(pageNum);
                const img = new Image();
                const imgPath = title + '_page_' + pageNum + '.png';
                img.onload = function () {{
                    pageDiv.css('background-image', 'url(' + imgPath + ')');
                    pageDiv.removeClass('loading');
                    pageDiv.attr('data-loaded', 'true');
                    loadedPages.add(pageNum);
                    loadingPages.delete(pageNum);
                    if (priority) console.log('[Priority] Page ' + pageNum + ' loaded');
                    resolve();
                }};
                img.onerror = function () {{
                    pageDiv.css('background-image', 'url(\\'data:image/svg+xml,%3Csvg xmlns="http://www.w3.org/2000/svg" width="100%25" height="100%25"%3E%3Crect width="100%25" height="100%25" fill="%23333"/%3E%3Ctext x="50%25" y="50%25" text-anchor="middle" fill="%23666" font-size="20"%3EPage ' + pageNum + '%3C/text%3E%3C/svg%3E\\')');
                    pageDiv.removeClass('loading');
                    pageDiv.attr('data-loaded', 'error');
                    loadingPages.delete(pageNum);
                    console.warn('Failed to load page ' + pageNum + ': ' + imgPath);
                    resolve();
                }};
                img.src = imgPath;
            }});
        }}

        function preloadNearbyPages(currentPage, displayMode) {{
            let pagesToPreload = [];
            if (displayMode === 'single') {{
                pagesToPreload = [currentPage + 1, currentPage + 2, currentPage + 3, currentPage + 4, currentPage + 5, currentPage - 1, currentPage - 2];
            }} else {{
                pagesToPreload = [currentPage + 1, currentPage + 2, currentPage + 3, currentPage + 4, currentPage - 1, currentPage - 2];
            }}
            const pagesToLoad = pagesToPreload.filter(pageNum => {{
                return pageNum >= 1 && pageNum <= totalPages && !loadedPages.has(pageNum) && !loadingPages.has(pageNum);
            }});
            if (pagesToLoad.length > 0) {{
                if (displayMode === 'single' && currentPage + 1 <= totalPages && !loadedPages.has(currentPage + 1)) {{
                    loadPageImage(currentPage + 1, true);
                }}
                pagesToLoad.forEach((pageNum, index) => {{
                    if (pageNum !== currentPage + 1) {{
                        setTimeout(() => {{
                            if (!loadedPages.has(pageNum) && !loadingPages.has(pageNum)) loadPageImage(pageNum);
                        }}, index * 150);
                    }}
                }});
            }}
        }}

        function initFlipBook() {{
            var $ = getJQ();
            if (!$ || !$.fn || typeof $.fn.turn !== 'function') return;
            if (isRebuilding) return;
            isRebuilding = true;
            const isLandscape = window.matchMedia('(orientation: landscape)').matches;
            const displayMode = isLandscape ? 'double' : 'single';
            let pageToRestore = currentPageNumber;
            if (pageToRestore < 1) pageToRestore = 1;
            if (pageToRestore > totalPages) pageToRestore = totalPages;
            $('#magazine').toggleClass('single-mode', displayMode === 'single');
            if (turnInstance) {{
                try {{ $('#magazine').turn('destroy'); }} catch (e) {{ console.log('Destroy error:', e); }}
            }}
            setTimeout(() => {{
                var $jq = getJQ();
                if (!$jq || !$jq.fn || typeof $jq.fn.turn !== 'function') {{
                    isRebuilding = false;
                    return;
                }}
                $('#magazine').turn({{
                    display: displayMode,
                    acceleration: true,
                    gradients: !$jq.isTouch,
                    elevation: 50,
                    duration: 400,
                    page: pageToRestore,
                    when: {{
                        turning: function (e, page) {{
                            if (page >= 1 && page <= totalPages && !loadedPages.has(page)) loadPageImage(page, true);
                        }},
                        turned: function (e, page) {{
                            currentPageNumber = page;
                            savePage(page);
                            const currentDisplayMode = $jq(this).turn('display');
                            const visiblePages = $jq(this).turn('view');
                            visiblePages.forEach(pageNum => {{ if (pageNum > 0 && pageNum <= totalPages) loadPageImage(pageNum); }});
                            preloadNearbyPages(page, currentDisplayMode);
                        }},
                        first: function () {{
                            const firstPages = $jq(this).turn('view');
                            firstPages.forEach(pageNum => {{ if (pageNum > 0 && pageNum <= totalPages) loadPageImage(pageNum); }});
                            const currentDisplayMode = $jq(this).turn('display');
                            preloadNearbyPages(pageToRestore, currentDisplayMode);
                        }},
                        missing: function (e, pages) {{
                            for (let i = 0; i < pages.length; i++) {{
                                if (pages[i] >= 1 && pages[i] <= totalPages) loadPageImage(pages[i], true);
                            }}
                        }}
                    }}
                }});
                turnInstance = $('#magazine');
                isRebuilding = false;
                console.log('Flip book initialized (' + (window.__FLIPBOOK_IS_LOCAL__ ? 'file://' : 'http(s)://') + '): ' + displayMode + ' mode, page ' + pageToRestore);
            }}, 50);
        }}

        async function initialPreload() {{
            for (let i = 1; i <= 6; i++) {{
                if (i <= totalPages) await loadPageImage(i, true);
            }}
            console.log('Initial preload complete');
        }}

        function loadScript(src) {{
            return new Promise(function (resolve, reject) {{
                const script = document.createElement('script');
                script.src = src;
                script.type = 'text/javascript';
                script.async = false;
                script.onload = function () {{ resolve(script); }};
                script.onerror = function () {{
                    script.remove();
                    reject(new Error('Failed to load script: ' + src));
                }};
                (document.head || document.documentElement).appendChild(script);
            }});
        }}

        async function loadScriptWithFallback(urls, checkFn) {{
            if (checkFn && checkFn()) return true;
            for (let i = 0; i < urls.length; i++) {{
                try {{
                    await loadScript(urls[i]);
                    if (!checkFn || checkFn()) return true;
                }} catch (err) {{
                    console.warn(err.message);
                }}
            }}
            return Boolean(checkFn && checkFn());
        }}

        let __flipbookBooted = false;
        async function bootFlipbookEngine() {{
            if (__flipbookBooted) return;
            __flipbookBooted = true;
            currentPageNumber = getSavedPage();

            await loadScriptWithFallback(JQUERY_URLS, function () {{
                return Boolean(getJQ());
            }});
            getJQ();

            await loadScriptWithFallback(TURN_URLS, function () {{
                var jq = getJQ();
                return Boolean(jq && jq.fn && typeof jq.fn.turn === 'function');
            }});

            createMagazine();
            initialPreload();
            initFlipBook();
        }}

        if (document.readyState === 'loading') {{
            document.addEventListener('DOMContentLoaded', bootFlipbookEngine, {{ once: true }});
            window.addEventListener('load', bootFlipbookEngine, {{ once: true }});
        }} else {{
            bootFlipbookEngine();
        }}

        window.addEventListener('orientationchange', function () {{
            var $ = getJQ();
            if (turnInstance && $) {{
                try {{
                    const currentView = turnInstance.turn('view');
                    if (currentView && currentView.length) currentPageNumber = currentView[0] || currentPageNumber;
                }} catch (e) {{ }}
            }}
            setTimeout(() => {{
                createMagazine();
                loadedPages.clear();
                loadingPages.clear();
                preloadQueue = [];
                initFlipBook();
                initialPreload();
            }}, 100);
        }});

        let resizeTimer;
        window.addEventListener('resize', function () {{
            var $ = getJQ();
            clearTimeout(resizeTimer);
            resizeTimer = setTimeout(() => {{
                if (turnInstance && $) {{
                    try {{
                        const currentView = turnInstance.turn('view');
                        if (currentView && currentView.length) currentPageNumber = currentView[0] || currentPageNumber;
                    }} catch (e) {{ }}
                    const isLandscape = window.matchMedia('(orientation: landscape)').matches;
                    const displayMode = isLandscape ? 'double' : 'single';
                    if (turnInstance.turn('display') !== displayMode) {{
                        setTimeout(() => {{
                            createMagazine();
                            loadedPages.clear();
                            loadingPages.clear();
                            preloadQueue = [];
                            initFlipBook();
                            initialPreload();
                        }}, 100);
                    }} else {{
                        try {{ turnInstance.turn('resize'); }} catch (e) {{ }}
                    }}
                }}
            }}, 200);
        }});

        window.addEventListener('keydown', function (e) {{
            var $ = getJQ();
            if (!$ || !turnInstance || !$.fn || typeof turnInstance.turn !== 'function') return;
            if (e.keyCode == 37) {{ $('#magazine').turn('previous'); e.preventDefault(); }}
            else if (e.keyCode == 39) {{ $('#magazine').turn('next'); e.preventDefault(); }}
        }});

        if (document.body) {{
            document.body.addEventListener('touchmove', function (e) {{
                if (e.target === document.body || e.target === document.documentElement) e.preventDefault();
            }}, {{ passive: false }});

            document.body.addEventListener('touchend', function () {{
                var $ = getJQ();
                setTimeout(() => {{
                    if (turnInstance && $) {{
                        try {{
                            const currentView = turnInstance.turn('view');
                            if (currentView && currentView.length) {{
                                currentPageNumber = currentView[0] || currentPageNumber;
                                savePage(currentPageNumber);
                            }}
                        }} catch (e) {{ }}
                    }}
                }}, 100);
            }});
        }}

        console.log('Flip book initialized with ' + totalPages + ' pages (aggressive preloading enabled)');
        console.log('Next page is preloaded before you flip for smooth transitions');
    </script>

    <script>
        (function () {{
            let pageScrollDragging = false;
            let pageTrackStartY = 0;
            let pageTrackStartScroll = 0;
            let currentTotalPages = {page_count_num};
            let hideTimeout = null;
            let activeTimeout = null;

            function getJQ() {{
                return window.jQuery || window.$ || null;
            }}

            function getSavedPage() {{
                const storageKey = 'flipbook_last_page_' + title;
                const saved = localStorage.getItem(storageKey);
                if (saved && !isNaN(saved) && saved >= 1 && saved <= currentTotalPages) {{
                    return parseInt(saved);
                }}
                return 1;
            }}

            function savePage(pageNum) {{
                const storageKey = 'flipbook_last_page_' + title;
                localStorage.setItem(storageKey, pageNum);
            }}

            function createScrollOverlay() {{
                if (document.getElementById('pageScrollOverlay')) return;

                const overlayHTML = `
                <div id="pageScrollOverlay" style="
                    position: fixed;
                    left: 50%;
                    transform: translateX(-50%);
                    top: 0;
                    bottom: 0;
                    z-index: 9999;
                    display: flex;
                    flex-direction: column;
                    align-items: center;
                    justify-content: center;
                    pointer-events: none;
                    opacity: 0;
                    transition: opacity 0.3s ease;
                ">
                    <div class="vertical-ribbon-base" style="
                        position: absolute;
                        overflow: hidden;
                        left: 50%;
                        transform: translateX(-50%);
                        top: 0;
                        bottom: 0;
                        font-size: 14px;
                        font-weight: bold;
                        color: #fff;
                        --r: 0.8em;
                        border-inline: 0.5em solid #0000;
                        padding: 0.5em 0.2em calc(var(--r) + 0.2em);
                        clip-path: polygon(0 0, 100% 0, 100% 100%, calc(100% - 0.5em) 100%, 50% calc(100% - var(--r)), 0.5em 100%, 0 100%);
                        background: url('https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/ribbon.png') repeat-y center top / 100% auto;
                        width: 48px;
                        height: 85vh;
                        max-height: 85%;
                        display: flex;
                        align-items: center;
                        justify-content: center;
                        white-space: nowrap;
                        box-shadow: 2px 2px 8px rgba(0,0,0,0.3);
                        z-index: 9998;
                    ">
                        <span style="writing-mode: vertical-rl; text-orientation: mixed;"></span>
                    </div>

                    <div id="pageDisplayCenter" style="
                        position: absolute;
                        left: 28px;
                        top: calc(50% - 3px);
                        transform: translateY(-50%);
                        font-family: 'Georgia', 'Times New Roman', serif;
                        font-size: 12px;
                        font-weight: normal;
                        font-style: italic;
                        color: #fff8e7;
                        background: url('https://raw.githubusercontent.com/igiteam/flipbook/refs/heads/main/ribbon2.png') no-repeat center / 100% 100%;
                        padding: 8px;
                        border-radius: 0 4px 4px 0;
                        backdrop-filter: blur(4px);
                        pointer-events: none;
                        white-space: nowrap;
                        z-index: 10;
                        box-shadow: 2px 2px 8px rgba(0,0,0,0.3);
                        opacity: 0;
                        transition: opacity 0.2s ease;
                        letter-spacing: 0.5px;
                    ">
                        <span style="font-family: monospace; font-style: normal; font-weight: bold;"></span>${{getSavedPage()}} / ${{currentTotalPages}}
                    </div>

                    <div id="pageSliderContainer" style="
                        position: relative;
                        width: 32px;
                        height: 85vh;
                        max-height: 85%;
                        background: transparent;
                        touch-action: none;
                        pointer-events: auto;
                        cursor: grab;
                        z-index: 9999;
                    ">
                        <div style="
                            position: absolute;
                            top: 0;
                            left: 0;
                            width: 100%;
                            height: 88vh;
                            max-height: 88%;
                            overflow: hidden;
                            pointer-events: none;
                        ">
                            <div id="pageTrack" style="
                                position: absolute;
                                top: 0;
                                left: 0;
                                width: 100%;
                                transition: none;
                            "></div>
                        </div>

                        <div style="
                            position: absolute;
                            left: 50%;
                            top: 50%;
                            transform: translate(-50%, -50%);
                            font-size: 20px;
                            font-weight: bold;
                            color: #fff;
                            --r: 0.5em;
                            border-inline: 0.3em solid #0000;
                            padding: 0.3em 0.15em calc(var(--r) + 0.15em);
                            clip-path: polygon(0 0, 100% 0, 100% 100%, calc(100% - 0.3em) calc(100% - var(--r)), 50% 100%, 0.3em calc(100% - var(--r)), 0 100%);
                            width: 36px;
                            height: 40px;
                            white-space: nowrap;
                            z-index: 15;
                            pointer-events: none;
                            display: flex;
                            align-items: center;
                            justify-content: center;
                        ">
                            <span style="writing-mode: vertical-rl; text-orientation: mixed;">📖</span>
                        </div>
                    </div>
                </div>
            `;
                document.body.insertAdjacentHTML('beforeend', overlayHTML);
                updateOverlayPosition();
            }}

            function updateOverlayPosition() {{
                const overlay = document.getElementById('pageScrollOverlay');
                if (!overlay) return;

                const isLandscape = window.matchMedia('(orientation: landscape)').matches;
                const displayMode = isLandscape ? 'double' : 'single';
                const isIPad = /iPad|Macintosh/.test(navigator.userAgent) && 'ontouchend' in document;

                if (displayMode === 'single') {{
                    if (isIPad) {{
                        overlay.style.left = '15px';
                    }} else {{
                        overlay.style.left = '0px';
                    }}
                    overlay.style.transform = 'translateX(0)';
                }} else {{
                    overlay.style.left = '50%';
                    overlay.style.transform = 'translateX(-50%)';
                }}
            }}

            function showOverlay(duration) {{ duration = duration || 3000; const o=document.getElementById('pageScrollOverlay'); if(o){{o.style.opacity='1';if(hideTimeout)clearTimeout(hideTimeout);hideTimeout=setTimeout(function(){{if(o&&!pageScrollDragging)o.style.opacity='0';}},duration);}} }}
            function showDisplay(duration) {{ duration = duration || 3000; const d=document.getElementById('pageDisplayCenter'); if(d){{d.style.opacity='1';if(activeTimeout)clearTimeout(activeTimeout);activeTimeout=setTimeout(function(){{if(d&&!pageScrollDragging)d.style.opacity='0';}},duration);}} }}
            function updatePageDisplay(pageNum) {{ const d=document.getElementById('pageDisplayCenter'); if(d){{d.innerHTML='<span style="font-family:monospace;font-style:normal;font-weight:bold;"></span>' + pageNum + '/' + currentTotalPages; savePage(pageNum); showDisplay();}} }}

            function createPageNotches() {{
                const track = document.getElementById('pageTrack');
                const container = document.getElementById('pageSliderContainer');
                if (!track || !container) return;
                track.innerHTML = '';
                const notchCount = Math.min(currentTotalPages, 51);
                const containerHeight = container.offsetHeight;
                const notchSpacing = containerHeight / (notchCount - 1);
                const centerX = container.offsetWidth / 2;
                const centerIndex = Math.floor(notchCount / 2);
                for (let i = 0; i < notchCount; i++) {{
                    const notch = document.createElement('div');
                    notch.style.position = 'absolute';
                    notch.style.borderRadius = '1px';
                    notch.style.pointerEvents = 'none';
                    const yPos = i * notchSpacing;
                    const offsetFromCenter = i - centerIndex;
                    if (offsetFromCenter === 0) {{
                        notch.style.width = '22px';
                        notch.style.height = '3px';
                        notch.style.left = (centerX - 11) + 'px';
                        notch.style.backgroundColor = 'rgba(255,215,0,0.9)';
                        notch.style.boxShadow = '0 0 4px rgba(255,215,0,0.5)';
                    }} else if (Math.abs(offsetFromCenter) % 5 === 0) {{
                        notch.style.width = '18px';
                        notch.style.height = '2px';
                        notch.style.left = (centerX - 9) + 'px';
                        notch.style.backgroundColor = 'rgba(255,215,150,0.8)';
                    }} else {{
                        notch.style.width = '10px';
                        notch.style.height = '1.5px';
                        notch.style.left = (centerX - 5) + 'px';
                        notch.style.backgroundColor = 'rgba(255,235,200,0.6)';
                    }}
                    notch.style.top = yPos + 'px';
                    track.appendChild(notch);
                }}
                track.style.height = containerHeight + 'px';
            }}

            function setupPageScrolling() {{
                var $ = getJQ();
                const container = document.getElementById('pageSliderContainer');
                const track = document.getElementById('pageTrack');
                const overlay = document.getElementById('pageScrollOverlay');
                if (!container || !track) return;
                function getPageFromScroll(scrollY) {{ const containerHeight=container.offsetHeight,centerY=containerHeight/2,progress=(-scrollY+centerY)/containerHeight,clamped=Math.max(0,Math.min(1,progress)); return Math.floor(clamped*(currentTotalPages-1))+1; }}
                function updatePageFromScroll(scrollY) {{ if(!pageScrollDragging)return; const pageNum=getPageFromScroll(scrollY); updatePageDisplay(pageNum); const jq=getJQ(); const $magazine=jq?jq('#magazine'):null; if($magazine&&$magazine.turn)$magazine.turn('page',pageNum); }}
                function setTrackPosition(pageNum) {{ if(!track||!container)return; const progress=(pageNum-1)/(currentTotalPages-1),containerHeight=container.offsetHeight,centerY=containerHeight/2,scrollY=-(progress*containerHeight)+centerY; track.style.transform='translateY('+scrollY+'px)'; }}
                function startDrag(){{ pageScrollDragging=true; showOverlay(2000); container.style.cursor='grabbing'; if(hideTimeout)clearTimeout(hideTimeout); if(activeTimeout)clearTimeout(activeTimeout); }}
                function endDrag(){{ pageScrollDragging=false; container.style.cursor='grab'; const scroll=parseFloat((track.style.transform||'').match(/translateY\\(([^)]+)/)?.[1]||0),pageNum=getPageFromScroll(scroll); setTrackPosition(pageNum); updatePageDisplay(pageNum); if(hideTimeout)clearTimeout(hideTimeout); hideTimeout=setTimeout(function(){{ const o=document.getElementById('pageScrollOverlay'); if(o&&!pageScrollDragging)o.style.opacity='0'; }},2000); if(activeTimeout)clearTimeout(activeTimeout); activeTimeout=setTimeout(function(){{ const d=document.getElementById('pageDisplayCenter'); if(d&&!pageScrollDragging)d.style.opacity='0'; }},2000); }}
                container.addEventListener('mousedown',function(e){{ e.preventDefault(); startDrag(); pageTrackStartY=e.clientY; const transform=track.style.transform; pageTrackStartScroll=transform&&transform.includes('translateY')?parseFloat(transform.match(/translateY\\(([^)]+)/)[1]):0; updatePageDisplay(getPageFromScroll(pageTrackStartScroll)); }});
                document.addEventListener('mousemove',function(e){{ if(!pageScrollDragging)return; e.preventDefault(); const delta=e.clientY-pageTrackStartY,newScroll=pageTrackStartScroll+delta; track.style.transform='translateY('+newScroll+'px)'; updatePageFromScroll(newScroll); }});
                document.addEventListener('mouseup',function(){{ if(pageScrollDragging)endDrag(); }});
                container.addEventListener('touchstart',function(e){{ e.preventDefault(); startDrag(); pageTrackStartY=e.touches[0].clientY; const transform=track.style.transform; pageTrackStartScroll=transform&&transform.includes('translateY')?parseFloat(transform.match(/translateY\\(([^)]+)/)[1]):0; updatePageDisplay(getPageFromScroll(pageTrackStartScroll)); }},{{passive:false}});
                container.addEventListener('touchmove',function(e){{ e.preventDefault(); if(!pageScrollDragging)return; const delta=e.touches[0].clientY-pageTrackStartY,newScroll=pageTrackStartScroll+delta; track.style.transform='translateY('+newScroll+'px)'; updatePageFromScroll(newScroll); }},{{passive:false}});
                container.addEventListener('touchend',function(e){{ if(pageScrollDragging)endDrag(); e.preventDefault(); }});
                const $magazine=$?$ ('#magazine'):null; if($magazine&&$magazine.turn){{ $magazine.bind('turned',function(e,page){{ if(!pageScrollDragging){{ setTrackPosition(page); updatePageDisplay(page); }} }}); }}
                const savedPage=getSavedPage();
                setTimeout(function(){{ createPageNotches(); setTrackPosition(savedPage); updatePageDisplay(savedPage); if(overlay)overlay.style.opacity='1'; showOverlay(3000); showDisplay(3000); }},100);
                setTimeout(function(){{ const jq=getJQ(); const $mag=jq?jq('#magazine'):null; if($mag&&$mag.turn)$mag.turn('page',savedPage); }},300);
            }}

            function init(){{
                createScrollOverlay();
                let attempts=0;
                const interval=setInterval(function(){{ attempts++; const jq=getJQ(); const $magazine=jq?jq('#magazine'):null; if(($magazine&&$magazine.turn&&typeof $magazine.turn('page')!=='undefined')||attempts>40){{ clearInterval(interval); setTimeout(setupPageScrolling,200); }} }},100);
            }}
            if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',init); else init();
        }})();
    </script>
    <script>
        (function fixiOSHeight() {{
            if(/iPad|iPhone|iPod/.test(navigator.userAgent)||(navigator.platform==='MacIntel'&&navigator.maxTouchPoints>1)){{
                function adjustHeight(){{ const vh=window.visualViewport?window.visualViewport.height:window.innerHeight; const magazine=document.getElementById('magazine'); if(magazine){{ magazine.style.height=vh+'px'; magazine.style.top='0'; magazine.style.position='absolute'; }} document.body.style.margin='0'; document.body.style.padding='0'; document.body.style.top='0'; document.body.style.position='fixed'; document.documentElement.style.margin='0'; document.documentElement.style.padding='0'; document.documentElement.style.top='0'; const slider=document.getElementById('pageSliderContainer'),ribbon=document.querySelector('.vertical-ribbon-base'),overlay=document.getElementById('pageScrollOverlay'); if(slider){{ slider.style.height=(vh*0.85)+'px'; slider.style.maxHeight=(vh*0.85)+'px'; slider.style.top='auto'; slider.style.bottom='auto'; }} if(ribbon){{ ribbon.style.height=(vh*0.85)+'px'; ribbon.style.maxHeight=(vh*0.85)+'px'; }} if(overlay){{ overlay.style.top='0'; overlay.style.bottom='0'; }} setTimeout(function(){{ if(typeof createPageNotches==='function')createPageNotches(); if(typeof setTrackPosition==='function'&&window.currentPageNumber)setTrackPosition(window.currentPageNumber); }},50); }}
                adjustHeight(); window.visualViewport?.addEventListener('resize',adjustHeight); window.addEventListener('resize',adjustHeight); window.addEventListener('orientationchange',function(){{ setTimeout(adjustHeight,50); }}); setTimeout(adjustHeight,100);
            }}
        }})();
    </script>
    <script>
        (function(){{
            let wheelTimeout=null,lastScrollTime=0,isScrolling=false; const scrollThrottle=80;
            function getJQ(){{ return window.jQuery||window.$||null; }}
            function getPageFromScroll(scrollY){{ const container=document.getElementById('pageSliderContainer'); if(!container)return 1; const containerHeight=container.offsetHeight,centerY=containerHeight/2,progress=(-scrollY+centerY)/containerHeight,clamped=Math.max(0,Math.min(1,progress)); return Math.floor(clamped*({page_count_num}-1))+1; }}
            function setTrackPosition(pageNum){{ const track=document.getElementById('pageTrack'),container=document.getElementById('pageSliderContainer'); if(!track||!container)return; const progress=(pageNum-1)/({page_count_num}-1),containerHeight=container.offsetHeight,centerY=containerHeight/2,scrollY=-(progress*containerHeight)+centerY; track.style.transform='translateY('+scrollY+'px)'; }}
            function updatePageDisplayWithoutSave(pageNum){{ const display=document.getElementById('pageDisplayCenter'); if(display){{ display.innerHTML='<span style="font-family:monospace;font-style:normal;font-weight:bold;"></span>' + pageNum + '/' + {page_count_num}; }} }}
            function savePageAndUpdateDisplay(pageNum){{ const display=document.getElementById('pageDisplayCenter'); if(display){{ display.innerHTML='<span style="font-family:monospace;font-style:normal;font-weight:bold;"></span>' + pageNum + '/' + {page_count_num}; localStorage.setItem('flipbook_last_page_'+title,pageNum); }} }}
            function handleWheel(e){{ if(window.pageScrollDragging)return; const container=document.getElementById('pageSliderContainer'),track=document.getElementById('pageTrack'); if(!container||!track)return; const now=Date.now(); if(now-lastScrollTime<scrollThrottle)return; lastScrollTime=now; e.preventDefault(); const overlay=document.getElementById('pageScrollOverlay'),display=document.getElementById('pageDisplayCenter'); if(overlay)overlay.style.opacity='1'; if(display)display.style.opacity='1'; if(window.wheelHideTimeout)clearTimeout(window.wheelHideTimeout); if(window.wheelDisplayTimeout)clearTimeout(window.wheelDisplayTimeout); window.wheelHideTimeout=setTimeout(function(){{ if(overlay&&!window.pageScrollDragging&&!isScrolling)overlay.style.opacity='0'; }},1500); window.wheelDisplayTimeout=setTimeout(function(){{ if(display&&!window.pageScrollDragging&&!isScrolling)display.style.opacity='0'; }},1500); const currentScroll=parseFloat((track.style.transform||'').match(/translateY\\(([^)]+)/)?.[1]||0),sensitivity=1.5,delta=e.deltaY*sensitivity; let newScroll=currentScroll+delta; const containerHeight=container.offsetHeight,centerY=containerHeight/2,minScroll=-centerY,maxScroll=containerHeight-centerY; newScroll=Math.max(minScroll,Math.min(maxScroll,newScroll)); track.style.transform='translateY('+newScroll+'px)'; const pageNum=getPageFromScroll(newScroll); updatePageDisplayWithoutSave(pageNum); const jq=getJQ(); const $magazine=jq?jq('#magazine'):null; if($magazine&&$magazine.turn)$magazine.turn('page',pageNum); if(wheelTimeout)clearTimeout(wheelTimeout); wheelTimeout=setTimeout(function(){{ isScrolling=true; const finalScroll=parseFloat((track.style.transform||'').match(/translateY\\(([^)]+)/)?.[1]||0),finalPage=getPageFromScroll(finalScroll); setTrackPosition(finalPage); savePageAndUpdateDisplay(finalPage); const jq2=getJQ(); const $mag2=jq2?jq2('#magazine'):null; if($mag2&&$mag2.turn)$mag2.turn('page',finalPage); setTimeout(function(){{ isScrolling=false; }},200); }},100); }}
            function initWheelScrolling(){{ window.currentTotalPages={page_count_num}; window.pageScrollDragging=false; window.addEventListener('wheel',handleWheel,{{passive:false}}); }}
            if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',initWheelScrolling); else initWheelScrolling();
        }})();
    </script>
    <script>
        // Prevent iOS swipe back gesture
        document.addEventListener('touchstart', function(e) {{
            if (e.touches.length === 1 && e.touches[0].clientX < 20) {{
                e.preventDefault();
            }}
        }}, {{ passive: false }});

        // Also prevent it on the magazine
        (function attachMagazineSwipeGuard() {{
            function bindGuard() {{
                var jq = window.jQuery || window.$;
                if (jq && jq('#magazine').length) {{
                    jq('#magazine').on('touchstart', function(e) {{
                        var touches = (e.originalEvent && e.originalEvent.touches) || e.touches;
                        if (touches && touches.length === 1 && touches[0].clientX < 20) {{
                            e.preventDefault();
                            return false;
                        }}
                    }});
                    return true;
                }}
                return false;
            }}
            if (!bindGuard()) {{
                var t = setInterval(function() {{
                    if (bindGuard()) clearInterval(t);
                }}, 100);
                setTimeout(function() {{ clearInterval(t); }}, 5000);
            }}
        }})();
    </script>
</body>
</html>"""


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
