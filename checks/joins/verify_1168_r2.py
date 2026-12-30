#!/usr/bin/env python3
"""Finite checks for the inversion table and the long-product obstruction."""
import hashlib
import json
import subprocess
import sys
from itertools import combinations, product
from pathlib import Path


def require(ok, label, detail):
    if not ok:
        print("VIOLATION:", label, detail)
        raise SystemExit(10)


def table(values, fault=""):
    # Columns 1,2. A positive entry u requests earlier heights of rank < u.
    # At height r the enumeration is reversed, so rank 0 means r-1.
    book = [[set(), set(), set()]]
    for r in range(1, 5):
        row = [set()]
        for j in (1, 2):
            banned = {z for old in row for x in old for z in book[x][j]}
            u = values[2*r+j-3]
            row.append(set(range(r-u, r)) - (set() if fault == "triangle" else banned))
        book.append(row)
    edges = set()
    for i, j in combinations(range(3), 2):
        for r in range(5):
            for h in book[r][j]:
                edges.add((5*i+r, 5*j+h))
    for a, b in edges:
        if a < 5 and b < 10:
            for c in range(10, 15):
                require((a, c) not in edges or (b, c) not in edges,
                        "triangle", (a, b, c))
    return sorted(edges)


def respond(old, pool, fault=""):
    # An arbitrary history at a fresh argument. Values 0..3, reverse ranks.
    free = pool - old
    require(bool(free), "empty-residual", (old, pool))
    length = 4 - max(free) - int(fault == "short")
    cell = set(range(4-length, 4)) - old
    require(bool(pool & cell), "short", (old, pool, length))
    require(not (pool & (set(range(5-length, 4)) - old)),
            "not-minimal", (old, pool, length))
    return length


def obstruction(ranks, fault=""):
    # Every active position uses one of n, n, n+1 as its charge.
    # Strictly exceed all charges, then check every position directly.
    bounds = [0]*3
    for k, value in enumerate(ranks):
        dest = k//3 + int(k%3 == 2 and fault != "shift")
        bounds[dest] = max(bounds[dest], value+1)
    for k, value in enumerate(ranks):
        require(value < bounds[k//3 + int(k%3 == 2)], "shift", (ranks, bounds))
    return bounds


def lift(rows, fault=""):
    # Path 0--1--2, two tests on arbitrary rows, collisions allowed.
    out = []
    for i, j in combinations(range(4), 2):
        hits = [n+1 for n in range(2) if abs(rows[i][n]-rows[j][n]) == 1]
        out.append(0 if not hits or fault == "drop" else hits[0])
        require(bool(out[-1]) == bool(hits), "drop", (rows, i, j))
    colors = dict(zip(combinations(range(4), 2), out))
    for tri in combinations(range(4), 3):
        seen = {colors[e] for e in combinations(tri, 2)}
        require(len(seen) > 1 or 0 in seen, "positive-triangle", (rows, tri))
    return out


def suite():
    cases = []
    for v in product(*(range(r+1) for r in range(1, 5) for _ in range(2))):
        cases.append(table(v))
    masks = [{i for i in range(4) if n & (1 << i)} for n in range(16)]
    responses = [respond(b, a) for b in masks for a in masks if a-b]
    bounds = [obstruction(v) for v in product(range(3), repeat=6)]
    colors = [lift(r) for r in product(list(product(range(3), repeat=2)), repeat=4)]
    data = dict(tables=len(cases), edges=sum(map(len, cases)), requests=len(responses),
                charges=len(bounds), lifts=len(colors), empty=sum(not any(c) for c in colors))
    raw = json.dumps([cases, responses, bounds, colors], separators=(",", ":")).encode()
    return data, hashlib.sha256(raw).hexdigest()


def control(fault):
    table((0, 1, 1, 2, 0, 0, 0, 0), fault)
    respond({3}, {1, 3}, fault)
    obstruction((0, 0, 0, 0, 0, 2), fault)
    lift(((0, 0), (1, 0), (0, 1), (2, 2)), fault)
    print("CONTROL_OK")


def self_test():
    for mode in ("triangle", "short", "shift", "drop", "control"):
        child = subprocess.run([sys.executable, __file__, "--case", mode],
                               capture_output=True, text=True)
        code, tag = (0, "CONTROL_OK") if mode == "control" else (10, "VIOLATION: " + mode)
        require(child.returncode == code and child.stdout.startswith(tag),
                "calibration", (mode, child.returncode, child.stdout, child.stderr))
        print(mode, child.returncode, child.stdout.strip())


def main(args):
    if args == ["--self-test"]:
        return self_test()
    if len(args) == 2 and args[0] == "--case":
        return control(args[1])
    if args not in ([], ["--write-constants"], ["--certificate"]):
        raise SystemExit(2)
    data, digest = suite()
    source = Path(__file__)
    path = source.with_name("constants.json")
    manifest = dict(constants=data, script_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    if args == ["--write-constants"]:
        path.write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    elif not args:
        require(json.loads(path.read_text()) == manifest, "manifest", manifest)
    print(json.dumps(dict(data, case_sha256=digest), sort_keys=True))


if __name__ == "__main__":
    main(sys.argv[1:])
