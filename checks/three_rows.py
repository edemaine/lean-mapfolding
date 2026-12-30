"""Check our three-row equivalence against an unmodified, pinned upstream file.

Run after building MapFolding.Common.Ranking. Pass the path to the upstream
MapFolding.lean for an offline check. Without a path, download just that file.
"""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
REV = "672e256981ede99f43e0b13ba9dd42ecacffd1f3"
URL = (f"https://raw.githubusercontent.com/nazeeh111/open-mathematics/{REV}/"
       "problems/09-map-folding/lean/MapFolding.lean")
DIGEST = "b854eea90154fa7c9334eeec8c281186693a3e74b5e7b8ab36a2e84ae133e974"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path)
    args = parser.parse_args()
    if args.source:
        source = args.source.read_bytes().replace(b"\r\n", b"\n")
    else:
        with urlopen(URL, timeout=60) as response:
            source = response.read()
    if hashlib.sha256(source).hexdigest() != DIGEST:
        raise SystemExit(f"Expected MapFolding.lean at {REV}")

    env = dict(os.environ, LEAN_NUM_THREADS="1")
    # Avoid naming the upstream module MapFolding, our own umbrella module.
    # Its declarations keep their original namespace.
    with tempfile.TemporaryDirectory(prefix="three-rows-") as tmp:
        src = Path(tmp) / "ThreeRowOriginal.lean"
        src.write_bytes(source)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [env.get("LEAN_PATH"), tmp]))
        lean = ["lake", "env", "lean", "-j1", "-M1536"]
        subprocess.run([*lean, "-R", tmp, "-o", src.with_suffix(".olean"), src],
                       env=env, cwd=ROOT, check=True)
        subprocess.run([*lean, "-DautoImplicit=false", "checks/ThreeRows.lean"],
                       env=env, cwd=ROOT, check=True)
    print(f"Three-row correspondence checked at {REV}.")


if __name__ == "__main__":
    main()
