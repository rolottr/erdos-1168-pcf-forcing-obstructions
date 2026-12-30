"""Finite local implications in the R3 report. No cardinal inference."""
import hashlib
import itertools as it
import json
from pathlib import Path
import subprocess
import sys


def require(condition, label, witness):
    if not condition:
        print("VIOLATION:", label, json.dumps(witness, sort_keys=True))
        raise SystemExit(10)


def walk(c, a, g):
    trace = []
    ranks = []
    while g > a:
        trace.append(g)
        pos = next(i for i, t in enumerate(c[g]) if t >= a)
        ranks.append(pos)
        g = c[g][pos]
    return tuple(trace), max(ranks, default=0)


def test_walk(c, a, b, g, fault=False):
    upper, r = walk(c, b, g)
    lower, k = walk(c, a, b)
    direct, d = walk(c, a, g)
    if any(a <= v < b for t in upper for v in c[t]):
        return None
    require(direct == upper + lower and d == max(r, k) + int(fault),
            "walk-factor", [c, a, b, g, r, k, d])
    if a in c[b] and c[b].index(a) > r:
        require(d == k == c[b].index(a), "equal-rank", [c, a, b, g])
        return 2
    return 1


def compare(x, y):
    return int(x > y) - int(x < y)


def cut_test(keys, times):
    encoded = [4 * cut + (times[i] if moving else 3)
               for i, (cut, moving) in enumerate(keys)]
    for i, j in it.combinations(range(3), 2):
        a, u = keys[i]
        b, v = keys[j]
        wanted = compare(a, b) or compare(v, u) or (compare(times[i], times[j]) if u else 0)
        require(compare(encoded[i], encoded[j]) == wanted,
                "cut-order", [keys, times, i, j])
    return encoded


def pairs(u, v):
    return sum(1 << (2*i+j) for i in range(2) for j in range(2)
               if u & (1 << i) and v & (1 << j))


def lift(rows, masks, fault=False):
    a, b, c = masks
    kernels = (pairs(a, b), pairs(a, c), pairs(b, c))
    if fault:
        active = all(g & h for g, h in zip(rows, kernels))
    else:
        active = all(g & h == h for g, h in zip(rows, kernels))
    if not active:
        return None
    for i, j, k in it.product(range(2), repeat=3):
        if a >> i & b >> j & c >> k & 1:
            if rows[0] >> (2*i+j) & rows[1] >> (2*i+k) & rows[2] >> (2*j+k) & 1:
                return [i, j, k]
    require(False, "no-lift", [rows, masks])


def check_box(owners, remove):
    for cols in it.combinations(range(3), 2):
        for heights in it.combinations(range(6), 3):
            full = [i for i in cols if any((i, b) not in remove for b in heights)]
            require(len(full) >= len(cols) - 1, "box", [owners, cols, heights])



def interval_test(old, edges, g, target, answer, fault=False):
    blocked = {y for x, y in edges if x in old}
    t = max((i + 1 for i, y in enumerate(g) if y in blocked), default=0)
    chosen = set(g[0 if fault else t:answer + 1])
    require(not (chosen & blocked), 'blocker', [old, edges, g, answer])
    next_index = next((i for i in range(t, len(g)) if g[i] in target), len(g))
    require(answer < next_index or bool(chosen.intersection(target)),
            'miss', [old, edges, g, target, answer])
    return int(answer >= next_index)


def schedules():
    sets = [tuple(i for i in range(3) if n >> i & 1) for n in range(8)]
    candidates = [(1, 0), (2, 0), (2, 1)]
    count = hits = 0
    for old, idx, g, target, answer in it.product(sets, sets, it.permutations(range(3)), sets, range(-1, 3)):
        edges = [candidates[i] for i in idx]
        hits += interval_test(old, edges, g, target, answer)
        count += 1
    return count, hits


def suite():
    data = {}
    data["schedules"], data["requests"] = schedules()
    counts = [0, 0, 0]
    trees = []
    choices = [[tuple(t for t in range(m-1) if bits >> t & 1) + (m-1,)
                for bits in range(1 << (m-1))] for m in range(1, 6)]
    for rows in it.product(*choices):
        c = ((),) + rows
        tests = [test_walk(c, *args) or 0 for args in it.combinations(range(6), 3)]
        trees.append(tests)
        for t in tests:
            counts[t] += 1
    data['systems'] = len(trees)
    data['factors'] = counts[1] + counts[2]
    data['equalRanks'] = counts[2]
    data['cuts'] = sum(1 for keys in it.product(list(it.product(range(3), range(2))), repeat=3)
                       for times in it.permutations(range(3)) if cut_test(keys, times))
    triangles = []
    total = 0
    for masks in it.product(range(1, 4), repeat=3):
        for rows in it.product(range(16), repeat=3):
            total += 1
            lifted = lift(rows, masks)
            if lifted is not None:
                triangles.append([masks, rows, lifted])
    data['matrices'] = total
    data['lifts'] = len(triangles)
    boxes = 0
    for owners in it.product(range(3), repeat=6):
        if any(owners.count(i) != 2 for i in range(3)):
            continue
        check_box(owners, {(v, k) for k, v in enumerate(owners)})
        boxes += 1
    data['boxes'] = boxes
    digest = hashlib.sha256(json.dumps([trees, triangles], separators=(',', ':')).encode()).hexdigest()
    return data, digest


def controls(mode):
    test_walk(((), (0,), (0, 1), (2,)), 1, 2, 3, mode == '--walk')
    lift((1, 4, 1) if mode == '--weak' else (15, 15, 15), (3, 3, 3), mode == '--weak')
    owners = (0, 0, 1, 1, 2, 2)
    removed = {(v, k) for k, v in enumerate(owners)}
    if mode == '--box':
        removed.update({(0, 2), (1, 0), (1, 1)})
    check_box(owners, removed)
    interval_test([2], [(2, 0)], (0, 1, 2), [1], 2, mode == "--early")
    print("CONTROL_OK")


def self_test():
    for flag, code, message in [('--walk', 10, 'VIOLATION: walk-factor'),
                                ('--weak', 10, 'VIOLATION: no-lift'),
                                ('--early', 10, 'VIOLATION: blocker'),
                                ('--box', 10, 'VIOLATION: box'),
                                ('--control', 0, 'CONTROL_OK')]:
        case = subprocess.run([sys.executable, __file__, flag], capture_output=True, text=True)
        require(case.returncode == code and message in case.stdout,
                "calibration", [flag, case.returncode, case.stdout, case.stderr])
        print(flag, case.returncode, case.stdout.strip())


def main():
    args = sys.argv[1:]
    if args == ['--self-test']:
        self_test()
        return
    if len(args) == 1 and args[0] in ('--early', '--weak', '--box', '--walk', '--control'):
        controls(args[0])
        return
    require(args in ([], ['--emit'], ['--certificate']), 'usage', args)
    data, digest = suite()
    if args != ['--certificate']:
        source = Path(__file__)
        m = {'constants': data, 'script_sha256': hashlib.sha256(source.read_bytes()).hexdigest()}
        path = source.with_name('constants.json')
        if args == ['--emit']:
            path.write_text(json.dumps(m, sort_keys=True, indent=2) + '\n')
        else:
            require(json.loads(path.read_text()) == m, 'manifest', m)
    print(json.dumps(dict(data, case_sha256=digest), sort_keys=True))


if __name__ == '__main__':
    main()
