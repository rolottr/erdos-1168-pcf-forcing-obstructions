#!/usr/bin/env python3
"""Finite bookkeeping tests for Erdős 1168, Round 4."""
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import sys


def require(ok, label, evidence):
    if not ok:
        print("VIOLATION:", label, json.dumps(evidence))
        raise SystemExit(10)


def encode(masks, word, blind=False):
    addresses = []
    histories = [[], []]
    for i, width in enumerate((1, 2)):
        a, b = masks[2*i:2*i+2]
        index = (a if blind else a | b).bit_length()
        require(index < 3+i, 'no-block', [masks, index])
        addresses.append(index)
        value = (word >> i) & ((1 << width)-1)
        for history, mask in enumerate((a, b)):
            before = {k: history*((1 << width)-1) for k in range(3+i) if mask >> k & 1}
            after = dict(before)
            after[index] = value
            require(before.items() <= after.items(), 'overwrite', [masks, word, i, history])
            histories[history].append(after)
    for first, second in histories:
        restored = first[addresses[0]] + 2 * second[addresses[1]]
        require(restored == word, 'decode', [masks, restored, word])
    return addresses + [restored]


def bounds(table, leak=False):
    def value(x, y, z):
        return table >> (4*x+2*y+z) & 1
    successor = [1 + max(value(x, y, 0) for x in range(2)) for y in range(2)]
    regressive = 1 + max(value(x, 0, 0) for x in range(2))
    for x, y, z in product(range(2), range(2), range(2 if leak else 1)):
        require(value(x, y, z) < successor[y], 'future', [table, x, y, z])
        if y == 0:
            require(value(x, y, z) < regressive, 'regress', [table, x, y, z])
    return successor + [regressive]


def lift(masks, pair_only=False):
    a, b, c = masks
    pairwise = bool(a & b and b & c and a & c)
    worlds = [w for w in range(3) if all(mask >> w & 1 for mask in masks)]
    active = pairwise if pair_only else bool(a & b & c)
    require(active == bool(worlds), 'no-world', masks)
    return [int(pairwise), worlds]


def holes(rows):
    record = []
    for b in range(6):
        for a in range(b):
            if rows[b] >> a & 1:
                for t in range(a+1):
                    interval = (1 << a) - (1 << t)
                    earlier = rows[a] & interval
                    missing = interval & ~rows[b]
                    require(earlier & ~missing == 0, 'triangle', [a, b, t, earlier, missing])
                    record.append([earlier, missing])
    return record


def pool(cells, early=False):
    cuts = []
    for j in range(2):
        banned = cells[j] | cells[2+j]
        t = banned.bit_length() - int(early and banned != 0)
        require(t < 4 and banned >> t == 0, 'pool-hit', [cells, j, t])
        require(t == 0 or banned >> (t-1) != 0, 'nonminimal', [cells, j, t])
        cuts.append(t)
    return cuts


def cover(row, limits, omit=False):
    pairs = ((0, 1), (0, 2), (1, 2))
    chosen, merged = [], [-1]*3
    for k, pair in enumerate(pairs):
        for side, endpoint in enumerate(pair):
            bound = limits[2*k+side]
            if row[endpoint] <= bound:
                chosen.append(endpoint)
                merged[endpoint] = max(merged[endpoint], bound)
                break
        else:
            return None
    if omit:
        merged[chosen[0]] = -1
    require(all(any(row[v] <= merged[v] for v in pair) for pair in pairs),
            'missed-block', [row, limits, merged])
    return chosen + merged


def suite():
    words = [encode(m, w) for m in product(range(4), range(4), range(8), range(8))
             for w in range(8)]
    decisions = [bounds(t) for t in range(256)]
    triples = [lift(m) for m in product(range(1, 8), repeat=3)]
    edge_order = list(combinations(range(6), 2))
    gaps = []
    for mask in range(1 << len(edge_order)):
        rows = [0]*6
        for k, (a, b) in enumerate(edge_order):
            if mask >> k & 1:
                rows[b] |= 1 << a
        if any(rows[b] >> a & 1 and rows[b] & rows[a] for a, b in edge_order):
            continue
        gaps.append([mask, holes(rows)])
    pools = [pool(m) for m in product(range(8), repeat=4)]
    data = dict(words=len(words), decisions=len(decisions), triples=len(triples),
                pairOnly=sum(1 for ok, worlds in triples if ok and not worlds),
                graphs=len(gaps), intervals=sum(len(t) for _, t in gaps), pools=len(pools))
    covers = [cover(x, b) for x in product(range(3), repeat=3) for b in product(range(2), repeat=6)]
    data.update(corners=len(covers), covers=sum(c is not None for c in covers))
    cases = json.dumps([words, decisions, triples, gaps, pools, covers], separators=(',', ':'))
    return data, hashlib.sha256(cases.encode()).hexdigest()


def control(mode):
    encode((0, 1, 0, 0), 0, mode == 'overwrite')
    bounds(2, mode == 'future')
    lift((3, 5, 6), mode == 'no-world')
    holes([0, 1, 3 if mode == 'triangle' else 2, 0, 0, 0])
    pool((1, 0, 0, 0), mode == 'pool-hit')
    cover((0, 0, 0), (0,)*6, mode == 'missed-block')
    print("CONTROL_OK")


FAULTS = ('overwrite', 'future', 'no-world', 'triangle', 'pool-hit', 'missed-block')


def self_test():
    for name in FAULTS + ('control',):
        p = subprocess.run([sys.executable, __file__, '--' + name], capture_output=True, text=True)
        code, tag = (0, 'CONTROL_OK') if name == 'control' else (10, 'VIOLATION: ' + name)
        require(p.returncode == code and p.stdout.startswith(tag),
                'calibration', [name, p.returncode, p.stdout, p.stderr])
        print(name, p.returncode, p.stdout.strip())


def main(args):
    if args == ['--self-test']:
        return self_test()
    if len(args) == 1 and args[0] in ['--' + s for s in FAULTS + ('control',)]:
        return control(args[0][2:])
    if args not in ([], ['--certificate'], ['--emit']):
        raise SystemExit(2)
    data, digest = suite()
    if args != ['--certificate']:
        source = Path(__file__)
        manifest = dict(constants=data, script_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
        dest = source.with_name('constants.json')
        if args == ['--emit']:
            dest.write_text(json.dumps(manifest, sort_keys=True, indent=2) + '\n')
        else:
            require(json.loads(dest.read_text()) == manifest, 'manifest', manifest)
    print(json.dumps(dict(data, case_sha256=digest), sort_keys=True))


if __name__ == '__main__':
    main(sys.argv[1:])
