"""Second implementation. Use sets, literal minimization and recursive graph generation."""
from itertools import product, combinations
import hashlib
import json


def members(code, width=3):
    return {i for i in range(width) if code // 2**i % 2}


def words():
    result = []
    for m in product(range(4), range(4), range(8), range(8)):
        addr = [next(k for k in range(4) if all(i < k for i in members(a) | members(b)))
                for a, b in (m[:2], m[2:])]
        for value in range(8):
            for path in product(range(2), repeat=2):
                storage = {(j, k): path[j]*(2**(j+1)-1) for j in range(2)
                           for k in members(m[2*j + path[j]])}
                for j, data in enumerate((value % 2, value // 2)):
                    if (j, addr[j]) in storage:
                        raise ValueError("address in use")
                    storage[j, addr[j]] = data
                decoded = storage[0, addr[0]] + 2*storage[1, addr[1]]
                if decoded != value:
                    raise ValueError("lost data")
            result.append(addr + [decoded])
    return result


def read_tables():
    out = []
    for i in range(256):
        ones = members(i, 8)
        out.append([1 + int(bool(ones & slots)) for slots in ({0, 4}, {2, 6}, {0, 4})])
    return out


def products():
    result = []
    for masks in product(range(1, 8), repeat=3):
        sets = list(map(members, masks))
        pair = all(a.intersection(b) for a, b in combinations(sets, 2))
        result.append([int(pair), sorted(set.intersection(*sets))])
    return result


def graphs():
    edge_index = {e:i for i, e in enumerate(combinations(range(6), 2))}
    partial = [set()]
    for b in range(6):
        expanded = []
        for g in partial:
            for code in range(2**b):
                s = members(code, b)
                if any(a in s and c in s for a, c in g):
                    continue
                expanded.append(g | {(a, b) for a in s})
        partial = expanded
    result = []
    for g in partial:
        record = []
        for a, b in sorted(g, key=lambda pair: pair[::-1]):
            for t in range(a+1):
                hit = {x for x in range(t, a) if (x, a) in g}
                miss = {x for x in range(t, a) if (x, b) not in g}
                if hit - miss:
                    raise ValueError("missing hole")
                record.append([sum(2**i for i in group) for group in (hit, miss)])
        result.append([sum(2**edge_index[e] for e in g), record])
    return sorted(result)


def pools():
    return [[next(t for t in range(4) if not set(range(t, 4)).intersection(
             members(m[j]) | members(m[j+2]))) for j in range(2)]
            for m in product(range(8), repeat=4)]


def covers():
    pairs = list(combinations(range(3), 2))
    result = []
    for row in product(range(3), repeat=3):
        for cuts in product(range(2), repeat=6):
            incidence = [dict(zip(pair, cuts[2*k:2*k+2])) for k, pair in enumerate(pairs)]
            witness = next((s for s in product(*pairs)
                            if all(row[v] <= b[v] for v, b in zip(s, incidence))), None)
            if witness is None:
                result.append(None)
                continue
            bounds = [max([b[i] for v, b in zip(witness, incidence) if v == i] + [-1])
                      for i in range(3)]
            result.append(list(witness) + bounds)
    return result


w, d, p, g, c, e = words(), read_tables(), products(), graphs(), pools(), covers()
digest = hashlib.sha256(json.dumps([w, d, p, g, c, e], separators=(',', ':')).encode()).hexdigest()
print(json.dumps(dict(words=len(w), decisions=len(d), triples=len(p), pairOnly=p.count([1, []]),
                      graphs=len(g), intervals=sum(len(a[1]) for a in g), pools=len(c),
                      corners=len(e), covers=len(e)-e.count(None), case_sha256=digest), sort_keys=True))
