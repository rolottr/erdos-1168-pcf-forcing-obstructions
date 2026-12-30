"""Finite controls for the order projections, box test and scale ranks in report.md."""
import hashlib
import itertools as it
import json
from pathlib import Path
import subprocess
import sys


def require(ok, detail):
    if not ok:
        print("VIOLATION:", detail)
        raise SystemExit(10)


def arrow(x, y):
    return x[1] < y[0] < x[2] < y[1]


def projection(x, cuts):
    return tuple(sum(t <= a for t in cuts) for a in x)


def request(p, omit_left=False):
    i, m, j = p
    if i == m:
        return {j: 1} if omit_left else {i: 0, j: 1}
    return {i: 1, **{r: 0 for r in range(m, j + 1)}}


def check_pair(x, y, cuts, omit_left=False):
    u, v = projection(x, cuts), projection(y, cuts)
    require(arrow(x, y) and u[0] < u[2] and v[0] < v[2], "invalid split input")
    for row, indices in ((x, u), (y, v)):
        for r in request(indices, omit_left):
            require(any(0 <= t < len(cuts) and row[0] < cuts[t] <= row[2]
                        for t in (r - 1, r)), f"untouched boundary {row} {cuts} {r}")
    if (u[0] == u[1]) != (v[0] == v[1]):
        return None
    a, b = request(u, omit_left), request(v, omit_left)
    clashes = sorted(t for t in a.keys() & b.keys() if a[t] != b[t])
    require(clashes, f"split-conflict {x} {y} {cuts}")
    return clashes


def subsets(items):
    for k in range(len(items) + 1):
        yield from it.combinations(items, k)


def finite_cuts():
    triples = list(it.combinations(range(8), 3))
    records = []
    for cuts in subsets(range(1, 8)):
        avail = [x for x in triples if any(x[0] < t <= x[2] for t in cuts)]
        for x, y in it.product(avail, repeat=2):
            if arrow(x, y):
                clash = check_pair(x, y, cuts)
                if clash is not None:
                    records.append((cuts, x, y, clash))
    return records


def pairs(d, x=(), y=(), j=0):
    if len(x) == len(y) == d:
        yield x, y
    if len(x) < d:
        yield from pairs(d, x + (j,), y, j + 1)
    if len(y) < d:
        yield from pairs(d, x, y + (j,), j + 1)
    if max(len(x), len(y)) < d:
        yield from pairs(d, x + (j,), y + (j,), j + 1)


def order_type(x, y):
    values = sorted(set(x + y))
    return tuple(tuple(values.index(a) for a in t) for t in (x, y))


def classify(x, y):
    positions = range(len(x))
    for i, j in it.combinations(positions, 2):
        if x[j] == y[i] or y[j] == x[i]:
            a, b = ((3 * t[i] + 1, 3 * t[j], 3 * t[j] + 2) for t in (x, y))
            require(arrow(a, b) or arrow(b, a), "collision coding")
            return "shift"
    for idx in it.combinations(positions, 3):
        a, b = (tuple(t[i] for i in idx) for t in (x, y))
        if arrow(a, b) or arrow(b, a):
            return "rado"
    copies = [[], [], []]
    start = offset = 0
    for end in positions:
        if end + 1 < len(x) and min(x[end + 1], y[end + 1]) < max(x[end], y[end]):
            continue
        width = end - start + 1
        for r in range(3):
            block = r if x[start] < y[start] else 2 - r if x[start] > y[start] else 0
            copies[r].extend(offset + block * width + h for h in range(width))
        start, offset = end + 1, offset + 3 * width
    require(all(order_type(tuple(a), tuple(b)) == (x, y)
                for a, b in it.combinations(copies, 2)), f"block copies {x} {y}")
    return "copies"


def finite_types():
    return sorted((x, y, classify(x, y)) for d in range(1, 6)
                  for x, y in pairs(d) if x != y)


def scale_test():
    # A finite rectangular order. The top sentinel means that no row beats the image.
    rows = [(0, 0), (1, 2), (3, 3), (4, 5), (5, 6)]
    maps = list(it.combinations_with_replacement(range(6), 6))
    count = 0
    for f in maps:
        for i, j, k in it.combinations(range(len(rows)), 3):
            def rank(h):
                return next((t for t, r in enumerate(rows)
                             if all(f[a] < b for a, b in zip(rows[h], r))), len(rows))
            if rows[i][0] <= f[0] or rank(i) > j or rank(j) > k:
                continue
            for a, b, c in zip(rows[i], rows[j], rows[k]):
                require(f[0] < a and f[a] < b and f[b] < c, "bad simultaneous escape")
            count += 1
    require(count > 0, "missing rank witnesses")
    return count


def box_test():
    # All four-row lists over the square of a three-vertex path, repetitions included.
    labels = ((0, 1, 3), (2, 4, 6), (5, 7, 8))
    def adjacent(u, v):
        return arrow(u, v) or arrow(v, u)
    count = 0
    for rows in it.product(list(it.product(labels, repeat=2)), repeat=4):
        colors = {}
        for i, j in it.combinations(range(len(rows)), 2):
            colors[i, j] = next((h for h, (a, b) in enumerate(zip(rows[i], rows[j]), 1)
                                  if adjacent(a, b)), 0)
        box = all(not adjacent(a, b) for col in zip(*rows)
                  for a, b in it.combinations(set(col), 2))
        require(box == (not any(colors.values())), "box mismatch")
        for i, j, k in it.combinations(range(len(rows)), 3):
            require(not (colors[i, j] == colors[i, k] == colors[j, k] > 0), "positive triangle")
        count += int(box)
    return count


def check_greedy(neighbours, old, target):
    bits = tuple(1 if i == target else 0 if i < target and b is None else b
                 for i, b in enumerate(old))
    require(all(b is None or bits[i] == b for i, b in enumerate(old)), "overwritten bit")
    picked = set()
    for i, b in enumerate(bits):
        if b == 1 and picked.isdisjoint(neighbours[i]):
            picked.add(i)
    require(target in picked, f"blocked-greedy {old} {target}")
    require(all(picked.isdisjoint(neighbours[i]) for i in picked), "greedy edge")


def greedy_test():
    vertices = range(4)
    count = 0
    for edges in subsets(list(it.combinations(vertices, 2))):
        neighbours = [set() for _ in vertices]
        for x, y in edges:
            neighbours[x].add(y)
            neighbours[y].add(x)
        if any(neighbours[x] & neighbours[y] for x, y in edges):
            continue
        for old in it.product((None, 0, 1), repeat=len(vertices)):
            for v in vertices:
                if all(old[i] is None for i in neighbours[v] | {v}):
                    check_greedy(neighbours, old, v)
                    count += 1
    return count


def digest(records):
    return hashlib.sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()


def certificate():
    cuts, types = finite_cuts(), finite_types()
    return {"cuts": len(cuts), "cut_sha256": digest(cuts),
            "types": len(types), "type_sha256": digest(types)}


def self_test():
    for flag, code, marker in (("--fault", 10, "VIOLATION: split-conflict"),
                               ("--blocked", 10, "VIOLATION: blocked-greedy"),
                               ("--control", 0, "CONTROL_OK")):
        proc = subprocess.run([sys.executable, __file__, flag], capture_output=True, text=True)
        if proc.returncode != code or marker not in proc.stdout:
            raise SystemExit(f"bad calibration {flag} {proc.returncode} {proc.stdout} {proc.stderr}")
        print(f"{flag} exit={code} {proc.stdout.strip()}")


def main():
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if args == ["--blocked"]:
        check_greedy([{1}, {0}], (1, None), 1)
        return
    if args in (["--fault"], ["--control"]):
        check_pair((0, 1, 3), (2, 4, 5), (2, 5), args == ["--fault"])
        check_greedy([{1}, {0}], (None, None), 1)
        print("CONTROL_OK")
        return
    cert = certificate()
    if args == ["--certificate"]:
        print(json.dumps(cert, sort_keys=True))
        return
    if args and args != ["--emit"]:
        raise SystemExit("unknown mode")
    cert.update(rankHits=scale_test(), independentLists=box_test(), greedyHits=greedy_test())
    manifest = {"script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "constants": {k: v for k, v in cert.items() if isinstance(v, int)}}
    file = Path(__file__).with_name("constants.json")
    if args == ["--emit"]:
        file.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    else:
        require(json.loads(file.read_text()) == manifest, "stale constants")
    print(json.dumps(cert, sort_keys=True))
    print("PASS finite checks")


if __name__ == "__main__":
    main()
