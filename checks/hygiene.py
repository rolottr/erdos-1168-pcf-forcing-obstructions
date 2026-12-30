"""Check repository contents and checksum coverage."""
from pathlib import Path
import re
import subprocess


def git_files(*args):
    raw = subprocess.check_output(["git", "ls-files", "-z", *args])
    return set(raw.decode().split("\0")) - {""}


tracked = git_files("--cached")
untracked = git_files("--others")
if untracked:
    raise SystemExit(f"Untracked files: {sorted(untracked)}")
for name in sorted(tracked):
    path = Path(name)
    if path.is_absolute() or ".." in path.parts or any(p.is_symlink() for p in (path, *path.parents)):
        raise SystemExit(f"Unsafe path: {name}")
    if not path.is_file():
        raise SystemExit(f"Missing regular file: {name}")
    payload = path.read_bytes()
    if re.search(rb"/(Users|home)/", payload):
        raise SystemExit(f"Home directory path in {name}")

lines = Path("SHA256SUMS").read_text().splitlines()
names = []
for line in lines:
    match = re.fullmatch(r"[a-f0-9]{64}  (.+)", line)
    if not match:
        raise SystemExit("Invalid checksum record")
    names.append(match[1])
if names != sorted(tracked - {"SHA256SUMS"}):
    raise SystemExit("Checksum list must cover every other tracked file once, in order")
print(f"Repository hygiene OK ({len(tracked)} files)")
