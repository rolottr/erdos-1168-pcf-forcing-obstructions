"""Check the exact statement and predicate snapshots. Never execute Lean."""
import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen


revision = "384a0d0e79b08027ae992a3feda8fa75c794806a"
sources = {
    "FormalConjectures/ErdosProblems/1168.lean":
        "fcd36954597edd8acf1e46980dc4e38a24e31b2ae7f999677e49c874301cbc40",
    "FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean":
        "4297b3909a10a6d7139faaaac893337ea67e12e8b48f4884d310f65d64225a56",
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--online", action="store_true", help="also fetch both files at the pinned revision")
args = parser.parse_args()
for source, expected in sources.items():
    path = Path("upstream") / Path(source).name
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise SystemExit(f"Snapshot digest mismatch: {path}")
    if args.online:
        url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{revision}/{source}"
        with urlopen(url, timeout=30) as response:
            if response.read() != data:
                raise SystemExit(f"Upstream mismatch: {source}")
    print(f"Matched {source} at {revision}")

statement = Path("upstream/1168.lean").read_text()
target = """@[category research open, AMS 5]
theorem erdos_1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) := by
  sorry"""
if statement.count(target) != 1 or "namespace Erdos1168" not in statement:
    raise SystemExit("Unexpected unrestricted statement")
print("Open declaration with sorry. Text check only.")
