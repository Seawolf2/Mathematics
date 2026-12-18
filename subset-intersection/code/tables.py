"""Summarize saved runs without re-running the optimizer."""

import csv
import json
from pathlib import Path

root = Path("logs")
runs = list(csv.DictReader((root / "runs.csv").open()))
data = json.loads((root / "details.json").read_text())
assert len(data) == len(runs) == 56
for row, detail in zip(runs, data, strict=True):
    assert float(row["loss"]) == detail["loss"]
    for side in "AB":
        assert len(detail[side + "_eigenvalues"]) == sum(detail[side + "_rank_hist"])
print("n r runs best_random best_overall max_at_best q seed iterations")
for n, r in sorted({(d["n"], d["r"]) for d in data}):
    rows = [d for d in data if d["n"] == n and d["r"] == r]
    d = min(rows, key=lambda x: x["loss"])
    random = min(x["loss"] for x in rows if x["start"] == "random")
    print(
        n,
        r,
        len(rows),
        f"{random:.5g}",
        f"{d['loss']:.5g}",
        f"{d['maximum']:.5g}",
        d["q"],
        d["seed"],
        d["iterations"],
    )
