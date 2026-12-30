"""Separate finite replay of the two order certificates. Only the output format is shared."""
import hashlib
from itertools import combinations
import json


def triples_consistent(x, y):
    d = len(x)
    reach = [0] * (3 * d)
    strict = []
    for h, k in combinations(range(3), 2):
        indices = list(range(h * d, (h + 1) * d)) + list(range(k * d, (k + 1) * d))
        coords = x + y
        for a, i in enumerate(indices):
            for b, j in enumerate(indices):
                if coords[a] <= coords[b]:
                    reach[i] |= 1 << j
                if coords[a] < coords[b]:
                    strict.append((i, j))
    for j in range(len(reach)):
        for i in range(len(reach)):
            if reach[i] & (1 << j):
                reach[i] |= reach[j]
    return not any(reach[j] & (1 << i) for i, j in strict)


def type_records():
    out = []
    for d in range(1, 6):
        for size in range(d + 1, 2 * d + 1):
            values = set(range(size))
            for x in combinations(range(size), d):
                missing = values.difference(x)
                for common in combinations(x, 2 * d - size):
                    y = tuple(sorted(missing.union(common)))
                    if triples_consistent(x, y):
                        kind = "copies"
                    elif any(x.index(v) != y.index(v) for v in common):
                        kind = "shift"
                    else:
                        kind = "rado"
                    out.append((x, y, kind))
    return sorted(out)


def bitmasks(row, cuts):
    a, b, c = row
    if not any(a < t <= c for t in cuts):
        return None
    left, middle, right = (sum(t <= v for t in cuts) for v in row)
    if not any(a < t <= b for t in cuts):
        return False, 1 << right, 1 << left
    return True, 1 << left, (1 << (right + 1)) - (1 << middle)


def conflict_records():
    out = []
    for a, b, d, c, e, f in combinations(range(8), 6):
        for mask in range(128):
            cuts = tuple(t for t in range(1, 8) if mask & (1 << (t - 1)))
            x, y = (a, b, c), (d, e, f)
            p, q = bitmasks(x, cuts), bitmasks(y, cuts)
            if p is None or q is None or p[0] != q[0]:
                continue
            conflict = (p[1] | q[1]) & (p[2] | q[2])
            if not conflict:
                raise SystemExit(f"compatible marks {x} {y} {cuts}")
            out.append((cuts, x, y, [r for r in range(8) if conflict & (1 << r)]))
    return sorted(out, key=lambda a: (len(a[0]), a))


def summarize():
    results = {}
    for key, records in (("cut", conflict_records()), ("type", type_records())):
        blob = json.dumps(records, separators=(",", ":")).encode("ascii")
        results[key + "s"] = len(records)
        results[key + "_sha256"] = hashlib.sha256(blob).hexdigest()
    print(json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    summarize()
