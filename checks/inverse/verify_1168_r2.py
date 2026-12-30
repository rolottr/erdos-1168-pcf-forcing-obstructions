"""Exact finite tests for inverse-order Cohen tables, anchor selection and selector splitting."""
import hashlib
import itertools as it
import json
import subprocess
import sys
from pathlib import Path


POINTS = ((1, 0), (3, 0), (2, 1), (1, 2), (0, 2), (0, 3))
W, T, Z, V, C, X = range(len(POINTS))
ROWS = tuple(tuple(a for a, (j, h) in enumerate(POINTS) if j > i and h < b)
             for i, b in POINTS)
EDGES = tuple((b, a) for b, row in enumerate(ROWS) for a in row)
BITS = {e: 1 << k for k, e in enumerate(EDGES)}


def require(ok, label, data):
    if not ok:
        print("VIOLATION:", label, data)
        raise SystemExit(10)


def greedy(order, marks):
    adj = [0] * len(POINTS)
    picked = 0
    for b, row in enumerate(order):
        for a in row:
            bit = BITS[b, a]
            if marks & bit and not (adj[a] & adj[b]):
                adj[b] |= 1 << a
                adj[a] |= 1 << b
                picked |= bit
    return picked, adj


def safe_mask(order, source):
    prefix = order[source][:order[source].index(Z)]
    blocked = []
    for a in prefix:
        if POINTS[a][0] >= POINTS[Z][0]:
            blocked.append(BITS[source, a])
        elif POINTS[a][1] > POINTS[Z][1]:
            blocked.append(BITS[source, a] | BITS[a, Z])
    return tuple(blocked)


def check_pick(picked, source, case):
    require(picked & BITS[source, Z], "lost-" + case, picked)


def inverse_certificate():
    digest = hashlib.sha256()
    tables = singles = doubles = 0
    for order in it.product(*(it.permutations(row) for row in ROWS)):
        bad_x, bad_c = safe_mask(order, X), safe_mask(order, C)
        for marks in range(1 << len(EDGES)):
            picked, adj = greedy(order, marks)
            tables += 1
            for b, a in EDGES:
                if adj[b] & (1 << a):
                    require(not adj[b] & adj[a], "triangle", (order, marks, b, a))
            one = bool(marks & BITS[X, Z]) and not any(marks & m == m for m in bad_x)
            two = one and bool(marks & BITS[C, Z]) and not any(marks & m == m for m in bad_c)
            if one:
                check_pick(picked, X, "cross")
                singles += 1
            if two:
                check_pick(picked, C, "common")
                doubles += 1
            digest.update(picked.to_bytes(2, "little") + bytes((one, two)))
    return dict(tables=tables, singles=singles, doubles=doubles,
                greedy_sha256=digest.hexdigest())


def check_anchors(adj, bits, radius=2):
    near = [a | {i} for i, a in enumerate(adj)]
    chosen = {}
    for i, ball in enumerate(near):
        seen = set.union(*(near[j] for j in ball)) if radius == 2 else ball
        marker = min(seen & bits, default=None)
        if marker in ball:
            chosen[i] = (marker, marker == i)
    for x, (a, same) in chosen.items():
        for y in adj[x] & chosen.keys():
            b, other = chosen[y]
            require(a == b and same != other, "anchor-conflict", (x, y, a, b))
    return len(chosen)


def anchor_tests():
    v = range(5)
    pairs = list(it.combinations(v, 2))
    hits = 0
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in v]
        for k, (a, b) in enumerate(pairs):
            if mask >> k & 1:
                adj[a].add(b)
                adj[b].add(a)
        if any(adj[a] & adj[b] for a, b in pairs if a in adj[b]):
            continue
        for marks in range(1 << len(v)):
            hits += check_anchors(adj, {a for a in v if marks >> a & 1})
    return hits


def split_tests():
    v = range(3)
    arcs = list(it.product(v, repeat=2))
    count = 0
    for mask in range(1 << len(arcs)):
        rel = {a for k, a in enumerate(arcs) if mask >> k & 1}
        if any((x, y) in rel and (y, z) in rel and (x, z) in rel
               for x, y, z in it.product(v, repeat=3)):
            continue
        pieces = [{tuple(sorted((x, y))) for x, y in rel if (x < y) == sign}
                  for sign in (True, False)]
        for piece in pieces:
            require(not any(a == b for a, b in piece) and len(piece) < 3,
                    "bad-split", sorted(rel))
        count += 1
    return count


def controls(mode):
    order = list(ROWS)
    order[X] = (V, W, Z, T)
    order[C] = (T, W, Z)
    marks = BITS[X, V] | BITS[X, Z] | BITS[C, Z]
    if mode == "--high":
        marks |= BITS[V, Z]
    if mode == "--low":
        marks |= BITS[C, T] | BITS[Z, T]
    picked, adj = greedy(order, marks)
    check_pick(picked, X, "cross")
    check_pick(picked, C, "common")
    check_anchors([{1}, {0, 2}, {1, 3}, {2}], {0, 3}, 1 if mode == "--short" else 2)
    print("CONTROL_OK")


def self_test():
    for flag, code, label in (("--high", 10, "VIOLATION: lost-cross"),
                              ("--low", 10, "VIOLATION: lost-common"),
                              ("--short", 10, "VIOLATION: anchor-conflict"),
                              ("--control", 0, "CONTROL_OK")):
        proc = subprocess.run([sys.executable, __file__, flag], capture_output=True, text=True)
        if proc.returncode != code or label not in proc.stdout:
            raise SystemExit(f"calibration failed {flag}: {proc.returncode} {proc.stdout} {proc.stderr}")
        print(f"{flag} exit={code} {proc.stdout.strip()}")


def main():
    mode = sys.argv[1:] or [""]
    if mode == ["--self-test"]:
        self_test()
        return
    if mode[0] in ("--high", "--low", "--short", "--control"):
        controls(mode[0])
        return
    if mode[0] not in ("--emit", "--certificate", ""):
        raise SystemExit("unknown mode")
    cert = inverse_certificate()
    if mode == ["--certificate"]:
        print(json.dumps(cert, sort_keys=True))
        return
    cert.update(anchorHits=anchor_tests(), splits=split_tests())
    source = Path(__file__)
    manifest = {"script_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "constants": {k: v for k, v in cert.items() if isinstance(v, int)}}
    file = source.with_name("constants.json")
    if mode == ["--emit"]:
        file.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    else:
        require(json.loads(file.read_text()) == manifest, "stale-manifest", cert)
    print(json.dumps(cert, sort_keys=True))
    print("PASS finite checks")


if __name__ == "__main__":
    main()
