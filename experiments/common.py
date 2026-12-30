"""Output locations shared by the experiments."""

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
RUNS = ROOT / "runs"


def write(path, records):
    path.parent.mkdir(exist_ok=True, parents=True)
    with path.open("w", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
