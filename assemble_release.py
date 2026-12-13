#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Reassemble the byte-exact, frozen v1.0.1 distribution from Git objects."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import stat
import zipfile

ROOT = Path(__file__).resolve().parent
NAME = "RH_Work2_GitHub_Release_v1.0.1_20261213.zip"
SIZE = 22812792
SHA256 = "dc3da0fb011f0cab4bfe3f0302af5d704d1ad7b2d19e9317563b75871a9bc60a"
PART_NAMES = [f"part-{i:03}.bin" for i in range(20)]

def require(ok, message):
    if not ok:
        raise SystemExit("FAIL: " + message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def assemble():
    rows = [line.split("  ", 1) for line in (ROOT / "release-parts/SHA256SUMS").read_text(encoding="utf-8").splitlines()]
    require(len(rows) == 20 and all(len(row) == 2 for row in rows), "part manifest")
    require([name for _, name in rows] == PART_NAMES, "part order")
    chunks = []
    for i, (expected, name) in enumerate(rows):
        data = (ROOT / "release-parts" / name).read_bytes()
        require(len(data) == (1200000 if i < 19 else 12792), name + " size")
        require(digest(data) == expected, name + " SHA-256")
        chunks.append(data)
    data = b"".join(chunks)
    require(len(data) == SIZE and digest(data) == SHA256, "complete archive identity")
    return data

def extract_archive(output, destination):
    require(not destination.exists(), "extraction directory must be new")
    with zipfile.ZipFile(output) as archive:
        require(archive.testzip() is None, "ZIP CRC")
        names = set()
        for entry in archive.infolist():
            path = PurePosixPath(entry.filename)
            require(bool(entry.filename) and not path.is_absolute() and ".." not in path.parts and "\\" not in entry.filename, "unsafe ZIP path")
            require(entry.filename not in names and not stat.S_ISLNK(entry.external_attr >> 16), "duplicate or symbolic link")
            names.add(entry.filename)
        require(len(names) == 65, "frozen inventory")
        destination.mkdir(parents=True, exist_ok=False)
        for entry in archive.infolist():
            if entry.is_dir():
                continue
            path = destination / entry.filename
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(archive.read(entry))
            path.chmod((entry.external_attr >> 16) & 0o777 or 0o644)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path.cwd() / NAME)
    parser.add_argument("--extract", type=Path, help="new extraction directory")
    args = parser.parse_args()
    data = assemble()
    if args.output.exists():
        require(digest(args.output.read_bytes()) == SHA256, "existing output differs; refusing overwrite")
    else:
        with args.output.open("xb") as stream:
            stream.write(data)
    print(f"PASS: {SIZE} bytes; SHA-256 {SHA256}")
    if args.extract:
        extract_archive(args.output, args.extract)
        print("Extracted original distribution. Run python3 scripts/verify_release.py in that directory.")

if __name__ == "__main__":
    main()
