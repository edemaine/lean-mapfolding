"""Check the vendored order certificates and report the joint theorem axioms.

Run after building MapFolding.Classification. The actual proofs, including
the three-row reduction, are part of the Lake library.
"""

import hashlib
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
CERTIFICATES = ROOT / "MapFolding/ThreeRows/Certificates"
DIGEST = "71855456a17aad6aa82829f730cb568a3acf86578a6dc9658adc89b55ee730a3"


def main():
    # Lake can reuse an olean after an external tactic input has changed.
    # Check the text files even when every Lean module was cached.
    digest = hashlib.sha256()
    paths = sorted(CERTIFICATES.glob("*.ord"), key=lambda p: p.name)
    for path in paths:
        digest.update(path.name.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    if digest.hexdigest() != DIGEST:
        raise SystemExit("The order certificates differ from the pinned three-row proof.")
    print(f"Verified the digest of {len(paths)} order certificates.", flush=True)
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-M2048", "checks/Classification.lean"],
        cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True,
    )


if __name__ == "__main__":
    main()
