#!/usr/bin/env python3
"""Compile `paper/paper.typ` to `paper/paper.pdf` using the `typst` Python package."""

from pathlib import Path
import sys
import typst

REPO_ROOT = Path(__file__).resolve().parent.parent
SRC = REPO_ROOT / "paper" / "paper.typ"
OUT = REPO_ROOT / "paper" / "paper.pdf"


def main() -> int:
    pdf_bytes, warnings = typst.compile_with_warnings(str(SRC))
    for w in warnings:
        print("TYPST WARNING:", w, file=sys.stderr)
    OUT.write_bytes(pdf_bytes)
    print(f"Wrote {OUT} ({len(pdf_bytes):,} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
