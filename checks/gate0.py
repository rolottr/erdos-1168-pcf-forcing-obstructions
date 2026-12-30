"""Match full enumerations, report counts, replay certificates and calibration runs."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


# Directory, verifier suffix, fault labels, counters outside the replay.
suites = [
    ("pcf", "pcf", ["split-conflict", "blocked-greedy"], {"independentLists", "rankHits", "greedyHits"}),
    ("inverse", "r2", ["lost-cross", "lost-common", "anchor-conflict"], {"anchorHits", "splits"}),
    ("joins", "r2", ["triangle", "short", "shift", "drop"], set()),
    ("support", "r3", ["walk-factor", "no-lift", "blocker", "box"], set()),
    ("forcing", "r4", ["overwrite", "future", "no-world", "triangle", "pool-hit", "missed-block"], set()),
]


def run(path, *args):
    return subprocess.check_output([sys.executable, "-I", str(path), *args], text=True)


def check(ok, where, reason):
    if not ok:
        raise SystemExit(f"{where}: {reason}")


def verify(name, suffix, faults, excluded):
    directory = Path("checks") / name
    script = directory / f"verify_1168_{suffix}.py"
    manifest = json.loads((directory / "constants.json").read_text())
    check(hashlib.sha256(script.read_bytes()).hexdigest() == manifest["script_sha256"], name, "script digest")
    report = (directory / "report.md").read_text()
    entries = re.findall(r"<!-- const:(\w+) -->(\d+)<!-- /const -->", report)
    documented = {key: int(value) for key, value in entries}
    check(len(documented) == len(entries) == report.count("<!-- const:"), name, "duplicate or invalid markers")
    results = json.loads(run(script).splitlines()[0])
    counts = {key: value for key, value in results.items() if type(value) is int}
    check(counts == manifest["constants"] == documented, name, "counts differ from manifest or report")
    certificate = json.loads(run(script, "--certificate"))
    replay = json.loads(run(directory / "replay.py"))
    expected = {key: value for key, value in results.items() if key not in excluded}
    check(certificate == expected == replay, name, "certificate mismatch")
    print(f"{name}: {len(counts)} counts, {len(counts) - len(excluded)} replayed", flush=True)
    # Each self-test checks the exit code and diagnostic of every fault and the restored case.
    log = run(script, "--self-test")
    print(log, end="", flush=True)
    check(re.findall(r"VIOLATION: ([\w-]+)", log) == faults, name, "unexpected fault coverage")
    check(log.count("CONTROL_OK") == 1 and log.strip().endswith("CONTROL_OK"), name, "restored control")
    return len(counts), len(faults)


totals = [verify(*suite) for suite in suites]
print(f"Gate-0 passed: {len(totals)} suites and replays, {sum(c for c, _ in totals)} constants, "
      f"{sum(f for _, f in totals)} planted faults, {len(totals)} restored controls")
