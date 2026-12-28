"""Build the self-contained reader and its download, optionally the illustrated PDF."""

import argparse
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path

import book


def package(output: Path, reader: bytes) -> None:
    files = {
        book.STR + "（互动版）.html": reader,
        "阅读说明.txt": (book.D / "阅读说明.txt").read_bytes(),
        "LICENSE": (book.FC.parent / "LICENSE").read_bytes(),
    }
    with zipfile.ZipFile(output, "w") as archive:
        for name, data in files.items():
            entry = zipfile.ZipInfo(name, (2026, 12, 28, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, data, zipfile.ZIP_DEFLATED, compresslevel=9)


def pdf(chrome: str, output: Path, paper: str) -> None:
    import print_book

    with tempfile.TemporaryDirectory(prefix="xinghan-guide-") as folder:
        work = Path(folder).resolve()
        page = work / "layout.html"
        page.write_text(paper, encoding="utf-8", newline="\r\n")
        layout = work / "layout.pdf"
        subprocess.run(
            [
                chrome,
                "--headless=new",
                "--disable-gpu",
                "--disable-background-networking",
                "--disable-sync",
                "--metrics-recording-only",
                "--no-default-browser-check",
                "--no-first-run",
                "--disable-component-update",
                "--disable-extensions",
                "--hide-scrollbars",
                f"--user-data-dir={work / 'profile'}",
                "--window-size=1240,1100",
                "--virtual-time-budget=1400",
                "--no-pdf-header-footer",
                f"--print-to-pdf={layout}",
                page.as_uri(),
            ],
            check=True,
            timeout=180,
        )
        ready = work / "guide.pdf"
        print_book.save(layout, ready)
        print_book.verify(ready, paper)
        shutil.copyfile(ready, output)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=book.D / "build")
    parser.add_argument(
        "--pdf",
        metavar="CHROME",
        help="Also build the PDF using this Chrome or Chromium executable.",
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O to keep the book checks enabled.")
    dest = args.output.resolve()
    if dest == book.D.parent:
        parser.error("Select a build directory separate from the published copies.")
    dest.mkdir(parents=True, exist_ok=True)
    reader, paper = book.render()
    # Keep the original reader's line endings on every platform.
    data = reader.replace("\n", "\r\n").encode("utf-8")
    (dest / "guide.html").write_bytes(data)
    package(dest / "interactive.zip", data)
    # The same diagram as page 5, with a light background for dark-mode readers.
    diagram = book.FIG["warm"].svg("把五圈上方的 B 换成 D，中心可以填 B")
    opening, rest = diagram.split(">", 1)
    preview = opening + '><rect width="100%" height="100%" fill="#fffefa"/>' + rest
    (dest / "first-step.svg").write_text(preview + "\n", encoding="utf-8", newline="\n")
    if args.pdf:
        pdf(args.pdf, dest / "guide.pdf", paper)
    print("Built in", dest)


if __name__ == "__main__":
    main()
