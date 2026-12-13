"""Build the papers in a clean directory and optionally compare the PDFs."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
STEMS = ("maximum", "separation-audit", "constructive", "support-reduction", "finite-traces")
VERSION = "Tectonic 0.17.0"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="use only cached TeX resources")
    parser.add_argument("--check", action="store_true", help="compare without updating the PDFs")
    args = parser.parse_args()
    if hasattr(os, "nice"):
        os.nice(10)
    version = subprocess.check_output(["tectonic", "--version"], text=True, timeout=10)
    if version.strip() != VERSION:
        raise SystemExit(f"Expected {VERSION}, found {version.strip()}")

    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000", RAYON_NUM_THREADS="1", TZ="UTC")
    command = ["tectonic", "--untrusted", "-Z", "deterministic-mode", "--keep-logs"]
    if args.cached:
        command.append("-C")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="papers-", dir=work) as tmp:
        path = Path(tmp)
        for name in ["tlca15.sty", *(stem + ".tex" for stem in STEMS)]:
            shutil.copyfile(PAPER / name, path / name)
        deadline = time.monotonic() + 180
        for stem in STEMS:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise SystemExit("The three-minute build limit expired")
            subprocess.run(command + [stem + ".tex"], cwd=path, env=env, check=True,
                           timeout=min(90, remaining))
            log = (path / (stem + ".log")).read_text(errors="replace")
            warnings = [line for line in log.splitlines()
                        if re.search(r"Warning:|Overfull|Underfull|Missing character", line)]
            if warnings:
                raise SystemExit(stem + "\n" + "\n".join(warnings))
            pdf = path / (stem + ".pdf")
            data = pdf.read_bytes()
            if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
                raise SystemExit(f"Incomplete PDF for {stem}")
            if args.check and (PAPER / pdf.name).read_bytes() != data:
                raise SystemExit(f"Rebuilt PDF differs from paper/{pdf.name}")
            print(f"{hashlib.sha256(data).hexdigest()}  paper/{pdf.name}", flush=True)
        if not args.check:
            for stem in STEMS:
                pdf = path / (stem + ".pdf")
                pdf.replace(PAPER / pdf.name)


if __name__ == "__main__":
    main()
