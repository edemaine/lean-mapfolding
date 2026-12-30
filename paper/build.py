"""Build the illustrated PDF from Proof.md, Algorithm.md, Morgan.md and figures/*.svg.

Requires Python 3.10+, Pandoc 3, Inkscape CLI, and LuaLaTeX.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

DEFAULT_OUTPUT = Path("output/pdf/TwoRowMapFolding.pdf")
PARTS = (
    ("Proof.md", r"\startpart{PART I \quad / \quad THE PROOF}{The proof}\phantomsection\label{proofpart}"),
    ("Algorithm.md", r"\startpart{PART II \quad / \quad THE ALGORITHM}{The algorithm}\phantomsection\label{algpart}"),
    ("Morgan.md", r"\startpart{APPENDIX \quad / \quad MORGAN'S ALGORITHM}{Comparison with Morgan}\phantomsection\label{morganpart}"),
)
COMPACT_CODE = ("function BuildStationCounts", "function PortOf", "function InferAt")
TALL_SUBSUB = ("Filling the table and trying each opening", "Checking a root or a joining edge", "Building the lookup tables")
TALL_SUB = ("Why the rules are exact", "Word-RAM cost model and degree-nine bound")
IGNORED_WARNINGS = (
    "Package unicode-math Warning:",
    "Package epstopdf Warning: Shell escape feature is not enabled.",
)
REPO_LINKS = re.compile(
    r"\[([^\]]+)\]\((?:\./)?(?:MapFolding/[^)]+|Sweep\.md[^)]*|README\.md[^)]*|checks/[^)]+)\)"
)
TEX_REPLACEMENTS = (
    ("\r", ""),
    (r"\begin{figure}", r"\begin{figure}[!htb]"),
    (r"\pandocbounded{\includegraphics[keepaspectratio", r"\pandocbounded{\includegraphics[width=\linewidth,keepaspectratio"),
    (r"\begin{longtable}", r"\small\begin{longtable}"),
    (r"\subsection{", r"\Needspace{5.3\baselineskip}\subsection{"),
    (r"\subsubsection{", r"\Needspace{4.4\baselineskip}\subsubsection{"),
)


def find_tools() -> tuple[str, str, list[str]]:
    pandoc = shutil.which("pandoc") or ""
    inkscape = shutil.which("inkscape.com") or shutil.which("inkscape") or ""
    if not pandoc:
        raise RuntimeError("Missing required tool: pandoc")
    if not inkscape:
        raise RuntimeError("Missing required tool: inkscape")
    if lualatex := shutil.which("lualatex"):
        return pandoc, inkscape, [lualatex]
    if os.name == "nt" and (engine := shutil.which("luahbtex")):
        return pandoc, inkscape, [engine, "--progname=lualatex", "--fmt=lualatex"]
    raise RuntimeError("Missing required tool: lualatex")


def run(cmd: list[str], label: str, *, env: dict[str, str], cwd: Path | None = None, data: bytes | None = None) -> bytes:
    res = subprocess.run(cmd, cwd=cwd, env=env, input=data, capture_output=True)
    if res.returncode == 0:
        return res.stdout
    detail = ""
    if cwd and label.startswith("LuaLaTeX") and (log := cwd / "article.log").is_file():
        lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
        detail = "\n".join(line for line in lines if line.startswith(("!", "l.")))[:600]
    if not detail:
        raw = (res.stderr or res.stdout).decode("utf-8", errors="replace").strip()
        detail = raw[-400:] if raw else f"exit code {res.returncode}"
    raise RuntimeError(f"{label} failed:\n{detail}")


def preprocess_markdown(repo: Path, filename: str) -> str:
    source = repo / filename
    if not source.is_file():
        raise RuntimeError(f"Missing input manuscript: {filename}")
    text = source.read_text(encoding="utf-8-sig")

    missing = sorted({
        target for target in re.findall(r"\]\(([^)]+)\)", text)
        if not target.startswith(("http:", "https:", "#")) and not (repo / target.split("#", 1)[0]).exists()
    })
    if missing:
        raise RuntimeError(f"{filename}: missing link target(s): {', '.join(missing)}")

    text = re.sub(r"!\[([^\]]*)\]\(figures/([^/)]+)\.svg\)", r"![\1](\2.pdf)", text)
    for part, anchor in (("Proof", "proofpart"), ("Algorithm", "algpart"), ("Morgan", "morganpart")):
        text = text.replace(f"]({part}.md)", f"](#{anchor})")
    return REPO_LINKS.sub(r"\1", text)


def postprocess_latex(tex: str) -> str:
    def wrap_verbatim(m: re.Match[str]) -> str:
        body = m.group(1)
        if body.startswith(COMPACT_CODE):
            return "{\\renewcommand{\\codefont}{\\fontsize{10}{11.1}\\selectfont}\n" + m.group(0) + "\n}"
        pieces = []
        for chunk in re.split(r"\n\n(?=function )", body.strip()):
            need = (chunk.count("\n") + 1) * 13 + 12
            pieces.append(f"\\Needspace{{{need}pt}}\n\\begin{{verbatim}}\n{chunk}\n\\end{{verbatim}}")
        return "\n".join(pieces)

    for old, new in TEX_REPLACEMENTS:
        tex = tex.replace(old, new)
    tex = re.sub(
        r"\\texttt\{(?:[^{}]|\{\})*\}",
        lambda m: m.group(0).replace(r"\ ", " ").replace(r"\_", r"\_\allowbreak{}"),
        tex,
    )
    tex = re.sub(r"\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}", wrap_verbatim, tex, flags=re.S)
    for name in TALL_SUBSUB:
        tex = tex.replace(r"\Needspace{4.4\baselineskip}\subsubsection{" + name, r"\Needspace{555pt}\subsubsection{" + name)
    for name in TALL_SUB:
        tex = tex.replace(r"\Needspace{5.3\baselineskip}\subsection{" + name, r"\Needspace{150pt}\subsection{" + name)
    return tex


def report_log(log_path: Path) -> str:
    summary, warnings = "", []
    for line in log_path.read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("Output written on "):
            summary = line
        elif "Overfull \\hbox" in line or "Undefined" in line or (
            "Warning:" in line and not any(tok in line for tok in IGNORED_WARNINGS)
        ):
            warnings.append(line)
    for w in warnings[:10]:
        print(f"lualatex warning: {w}", file=sys.stderr)
    if len(warnings) > 10:
        print(f"lualatex warning: ({len(warnings) - 10} more omitted)", file=sys.stderr)
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build the illustrated two-row map folding PDF.")
    parser.add_argument("-o", "--output", type=Path, help=f"Output PDF path (default: {DEFAULT_OUTPUT.as_posix()})")
    args = parser.parse_args(argv)

    repo = Path(__file__).resolve().parent.parent
    layout = Path(__file__).resolve().parent / "layout.tex"
    out_path = (Path.cwd() / args.output) if args.output and not args.output.is_absolute() else (args.output or repo / DEFAULT_OUTPUT)

    env = {**os.environ, "LC_ALL": "C", "LANG": "C"}
    if "SOURCE_DATE_EPOCH" in env:
        env.setdefault("FORCE_SOURCE_DATE", "1")

    pandoc, inkscape, lualatex = find_tools()
    pandoc_cmd = [pandoc, "-f", "markdown+raw_tex+tex_math_dollars", "-t", "latex", "--syntax-highlighting=none", "--wrap=none"]
    tex_cmd = [*lualatex, "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "article.tex"]

    with tempfile.TemporaryDirectory(prefix="mapfolding-paper-") as tmp:
        work = Path(tmp)
        svgs = sorted((repo / "figures").glob("*.svg"))
        for svg in svgs:
            shutil.copyfile(svg, work / svg.name)
            run([inkscape, "--export-type=pdf", f"--export-filename={svg.stem}.pdf", svg.name], f"Inkscape ({svg.name})", cwd=work, env=env)

        parts = []
        for filename, banner in PARTS:
            md = preprocess_markdown(repo, filename)
            raw_tex = run(pandoc_cmd, f"Pandoc ({filename})", env=env, data=md.encode("utf-8"))
            parts.extend((banner, postprocess_latex(raw_tex.decode("utf-8"))))

        doc = layout.read_text(encoding="utf-8") + "\n\n".join(parts) + "\n\\end{document}\n"
        (work / "article.tex").write_text(doc, encoding="utf-8", newline="\n")
        for step in (1, 2):
            run(tex_cmd, f"LuaLaTeX pass {step}", cwd=work, env=env)

        summary = report_log(work / "article.log")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / "article.pdf", out_path)

    print(f"Exported {len(svgs)} SVG figures.")
    if summary:
        print(summary)
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        raise SystemExit(1)
