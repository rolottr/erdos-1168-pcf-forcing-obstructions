"""Recompute the finite cases by a path table and literal rectangle tests."""
from itertools import product, permutations, combinations
import hashlib
import json


def verify(ok, item):
    if not ok:
        raise SystemExit(str(item))


def walk_table():
    out = []
    for bits in range(1024):
        matrix = [[], [0]]
        offset = 10
        for g in range(2, 6):
            offset -= g - 1
            matrix.append([a for a in range(g-1) if bits & 2**(offset+a)] + [g-1])
        table = {}
        for g in range(6):
            table[g, g] = []
            for a in range(g):
                skip = sum(q < a for q in matrix[g])
                step = matrix[g][skip]
                table[g, a] = [(step, skip)] + table[step, a]
        row = []
        for a, b, g in combinations(range(6), 3):
            cutoff = max([-1] + [matrix[t][r-1] for t, (_, r) in
                        zip([g]+[s for s, _ in table[g, b]], table[g, b]) if r])
            if a <= cutoff:
                row.append(0)
                continue
            verify(table[g, a] == table[g, b] + table[b, a], (bits, a, b, g))
            equal = len(table[b, a]) == 1 and table[b, a][0][1] > max(r for _, r in table[g, b])
            if equal:
                verify(max(r for _, r in table[g, a]) == table[b, a][0][1], (bits, a, b, g))
            row.append(1+int(equal))
        out.append(row)
    return out


def projection_cases():
    sets = {n: [i for i in [0, 1] if n & (1 << i)] for n in range(1, 4)}
    edges = {n: {(i, j) for i in [0, 1] for j in [0, 1] if n & (1 << (i*2+j))}
             for n in range(16)}
    robust = {}
    for u, v in product(sets, repeat=2):
        robust[u, v] = [e for e in edges if all(
            any(x in sets[h] and y in sets[k] for x, y in edges[e])
            for h in sets if h & u for k in sets if k & v)]
    lifted = []
    for u, v, w in product(sets, repeat=3):
        for p, q, r in product(robust[u, v], robust[u, w], robust[v, w]):
            solutions = [(x, y, z) for x, y, z in product(sets[u], sets[v], sets[w])
                         if (x, y) in edges[p] and (x, z) in edges[q] and (y, z) in edges[r]]
            verify(bool(solutions), (u, v, w, p, q, r))
            lifted.append(((u, v, w), (p, q, r), min(solutions)))
    return lifted


def more_checks():
    boxes = set(permutations((0, 0, 1, 1, 2, 2)))
    for row in boxes:
        for i, j in combinations(range(3), 2):
            verify({k for k, x in enumerate(row) if x == i}.isdisjoint(
                {k for k, x in enumerate(row) if x == j}), row)
    cuts = 0
    for template in product(range(6), repeat=3):
        for order in permutations(range(3)):
            sequence = []
            for key in range(3):
                sequence.extend([i] for i in order if template[i] == 2*key+1)
                sequence.append([i for i in order if template[i] == 2*key])
            verify(sorted(i for level in sequence for i in level) == [0, 1, 2], template)
            cuts += 1
    return len(boxes), cuts


def responses():
    count = hits = 0
    for g, flags in product(permutations(range(3)), product([False, True], repeat=9)):
        requests = [k for k in range(3) if flags[k+6]]
        forbidden = [a for k, (a, b) in enumerate(combinations(range(3), 2))
                     if flags[b] and flags[k+3]]
        for stop in range(4):
            allowed = [x for i, x in enumerate(g[:stop]) if all(y not in forbidden for y in g[i:])]
            verify(all(x not in forbidden for x in allowed), flags)
            hits += int(any(x in requests for x in allowed))
            count += 1
    return count, hits


schedule_count, hit_count = responses()
trees, triangles = walk_table(), projection_cases()
boxes, cuts = more_checks()
digest = hashlib.sha256(json.dumps([trees, triangles], separators=(',', ':')).encode()).hexdigest()
print(json.dumps(dict(schedules=schedule_count, requests=hit_count, systems=len(trees), factors=sum(len(t)-t.count(0) for t in trees),
                      equalRanks=sum(t.count(2) for t in trees), matrices=(3*16)**3,
                      cuts=cuts, boxes=boxes, lifts=len(triangles), case_sha256=digest), sort_keys=True))
