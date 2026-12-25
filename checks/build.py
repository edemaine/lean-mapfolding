"""Run a Lake build with one worker and a 2048 MiB Lean memory limit.

Usage: python -B checks/build.py [Lake targets ...]
The temporary options apply to this project's Lean modules. The package
configuration and Lake's normal incremental build traces stay usable.
"""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile


def main():
    root = Path(__file__).resolve().parents[1]
    config = (root / "lakefile.toml").read_bytes()
    env = dict(os.environ, LEAN_NUM_THREADS="1")

    # Weak arguments don't change the identity of a build target. Keep the
    # temporary file beside lakefile.toml so relative paths resolve normally.
    temp = NamedTemporaryFile(dir=root, prefix="lakefile-check-", suffix=".toml",
                              delete=False)
    try:
        with temp:
            temp.write(b'weakLeanArgs = ["-M2048", "-j1"]\n')
            temp.write(config)
        command = ["lake", "-f", Path(temp.name).name, "--fail-fast", "build", *sys.argv[1:]]
        return subprocess.run(command, cwd=root, env=env).returncode
    finally:
        Path(temp.name).unlink(missing_ok=True)


if __name__ == "__main__":
    sys.exit(main())
