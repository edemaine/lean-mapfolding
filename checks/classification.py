"""Replay the fixed-height results with the pinned three-row reduction.

Pass a local problems/09-map-folding directory for offline use. Otherwise
fetch just the required files. All porting edits are made in a temporary
directory after checking the source digest.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.request import urlopen

from three_rows import ROOT, REV

BASE = f"https://raw.githubusercontent.com/nazeeh111/open-mathematics/{REV}/problems/09-map-folding"
DIGEST = "118075ca177ea6fe28549a86b5e06da8ea45b64ee2b3a522ef0a07494c13a617"
MODULES = """
OrderProof GridWindows OrderTactic BasicWindows StampTemplates Decode SparseNames
WindowViews Transmission Ports Endpoints PositiveWindows SlotKeys SlotCut ScaleSlots
Assemble Frame FrameReadout FrameSuite FrameLayout FrameEnds FramePaths FrameBoundary
FrameTransport FrameMoves FrameNumbers FrameChecks TransferEast TransferWest MapFolding
PhysicalGrid Located PhysicalSites Projection StampBanks StampLinks StampCombine
StampReduction ProgramEncoding StampCoordinates EncodeForward EncodeBackward Terminals
SlotCross Turns Construct SlotPairs GridReduction ColumnLengths Addresses PieceEdges
HingeCoords Neighbors GridSegments StaticEquivalence SeamOrder SeamImage Serialized
WordCheck ThreeRowReduction BoundedCode BoundedOps BoundedSearch FormulaTape
BoundedIncidence BoundedPlacement BoundedDirection InputReduction UniformReduction
""".split()
TOOLS = ["blocks.py", "check_proofs.py", "local.py", "proofs.gz"]


def load_sources(source):
    def read(name):
        if source:
            data = (source / name).read_bytes()
        else:
            with urlopen(f"{BASE}/{name}", timeout=60) as response:
                data = response.read()
        return data if name.endswith(".gz") else data.replace(b"\r\n", b"\n")

    paths = sorted([f"lean/{m}.lean" for m in MODULES] + [f"reduction/{f}" for f in TOOLS])
    with ThreadPoolExecutor(max_workers=4) as pool:
        sources = dict(zip(paths, pool.map(read, paths)))
    digest = hashlib.sha256()
    for name, data in sources.items():
        digest.update(name.encode() + b"\0" + hashlib.sha256(data).digest())
    if digest.hexdigest() != DIGEST:
        raise SystemExit(f"Expected the three-row sources and proof traces at {REV}")
    return sources


# Lean 4.19 to 4.37. Only proof bodies and lemma names change.
PORT = {
    "SparseNames": [("List.idxOf_lt_length ", "List.idxOf_lt_length_of_mem ")],
    "BoundedSearch": [
        ("List.idxOf_lt_length ", "List.idxOf_lt_length_of_mem "),
        ("List.idxOf_cons,ne,cond_false", "List.idxOf_cons,ne,Bool.false_eq_true,ite_false"),
    ],
    "FrameNumbers": [("Array.mem_toList]", "Array.mem_toList_iff]")],
    "EncodeForward": [
        ("  simp only [strand, program, Program.src, Program.dst, direct]\n  split <;> rfl",
         """  have aux (b : Bool) : direct (r i) (r (i+1)) (i%2) b =
      ⟨r (if b then i else i+1), r (if b then i+1 else i),i%2⟩ := by cases b <;> rfl
  exact aux (east t i)"""),
    ],
    "HingeCoords": [
        ("| cut _ _ _ => simp [direction,B,F]",
         "| cut _ _ _ => simp [direction,B,F]; exact decide_eq_false (by omega)"),
    ],
    "ThreeRowReduction": [("h.2.2.1 2 (by decide)", "h.2.2.1 2 (by simp)")],
    "BoundedDirection": [
        ("simp [east,z,h,h']", "simp [east,z,h,h']; exact decide_eq_true_iff"),
    ],
}


def prepare(tmp, sources):
    for f in TOOLS:
        (tmp / f).write_bytes(sources[f"reduction/{f}"])
    subprocess.run([sys.executable, "-B", "check_proofs.py", "--emit", ".proofs"],
                   cwd=tmp, check=True)
    for f in (tmp / ".proofs").glob("*.ord"):
        f.write_bytes(f.read_bytes().replace(b"\r\n", b"\n"))

    # Give the three-row model its own namespace so both specialized
    # definitions of Cell can be imported in a single Lean environment.
    for name in MODULES:
        text = sources[f"lean/{name}.lean"].decode()
        for before, after in PORT.get(name, []):
            if text.count(before) != 1:
                raise ValueError(f"Unexpected source for {name}")
            text = text.replace(before, after)
        name = name.replace("MapFolding", "ThreeRowOriginal")
        text = re.sub(r"\bMapFolding\b", "ThreeRowOriginal", text)
        if name not in ("TransferEast", "TransferWest"):
            yield name, text
            continue

        # Keep kernel memory bounded by loading three certificates per module.
        head, *proofs = text.removesuffix("end ThreeRows\n").split("theorem no_")
        if len(proofs) != 9:
            raise ValueError(f"Unexpected certificate count in {name}")
        imports = []
        for i in range(0, 9, 3):
            part = name + str(i // 3)
            imports.append(f"import {part}\n")
            yield part, head + "".join("theorem no_" + p for p in proofs[i:i+3]) + "end ThreeRows\n"
        yield name, "".join(imports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path)
    args = parser.parse_args()
    sources = load_sources(args.source)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    lean = ["lean", "-j1", "-M1536"]
    with tempfile.TemporaryDirectory(prefix="folding-") as folder:
        tmp = Path(folder)
        # The certificate tactic uses relative paths from the working directory.
        prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                         text=True, cwd=ROOT, env=env).strip()
        lean[0] = str(Path(prefix) / "bin" / "lean")
        env["LEAN_PATH"] = str(tmp)
        for mod, text in prepare(tmp, sources):
            print(f"Checking {mod}", flush=True)
            (tmp / f"{mod}.lean").write_bytes(text.encode())
            subprocess.run([*lean, "-o", f"{mod}.olean", f"{mod}.lean"],
                           cwd=tmp, env=env, check=True)

        # Use the project's regular dependency paths for the cslib proofs.
        bridge = (ROOT / "checks/ThreeRows.lean").read_text(encoding="utf8")
        bridge = re.sub(r"\bMapFolding\.(?!Common\b)", "ThreeRowOriginal.", bridge)
        (tmp / "ThreeRows.lean").write_bytes(bridge.encode())
        for mod in ["ThreeRows", "BoundedTime", "TapeTime", "ThreeRowTime", "Classification"]:
            src = (tmp if mod == "ThreeRows" else ROOT / "checks") / f"{mod}.lean"
            subprocess.run(["lake", "env", *lean, "-DautoImplicit=false", "-R", src.parent,
                            "-o", tmp / f"{mod}.olean", src], cwd=ROOT, env=env, check=True)
    print(f"Checked the joint development at three-row revision {REV}.")


if __name__ == "__main__":
    main()
