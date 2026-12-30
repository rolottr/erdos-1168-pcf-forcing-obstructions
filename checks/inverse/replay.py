"""Bit-parallel Boolean truth tables for the six-point certificate."""
from hashlib import sha256
from itertools import permutations, product
import json


def replay():
    # W,T,Z,V,C,X have indices 0..5. These pairs are listed in mask order.
    edges = [(2, 1), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2),
             (5, 0), (5, 1), (5, 2), (5, 3)]
    inputs = 2 ** len(edges)
    raw = {edge: sum(1 << m for m in range(inputs) if (m >> n) & 1)
           for n, edge in enumerate(edges)}
    one = two = tables = 0
    digest = sha256()
    for v, c, x in product(permutations((1, 2)), permutations((0, 1, 2)),
                           permutations((0, 1, 2, 3))):
        out = {}
        for src, row in ((2, (1,)), (3, v), (4, c), (5, x)):
            for idx, dst in enumerate(row):
                val = raw[src, dst]
                for prev in row[:idx]:
                    between = out.get((max(prev, dst), min(prev, dst)), 0)
                    val &= ~(between & out[src, prev])
                out[src, dst] = val
        for a, b, d in ((5, 3, 2), (5, 3, 1), (5, 2, 1), (4, 2, 1), (3, 2, 1)):
            if out[a, b] & out[a, d] & out[b, d]:
                raise SystemExit("triangle in truth table")
        cross = raw[5, 2]
        if x.index(1) < x.index(2):
            cross &= ~raw[5, 1]
        if x.index(3) < x.index(2):
            cross &= ~(raw[5, 3] & raw[3, 2])
        common = cross & raw[4, 2]
        if c.index(1) < c.index(2):
            common &= ~raw[4, 1]
        if cross & ~out[5, 2] or common & ~out[4, 2]:
            raise SystemExit("lost edge in truth table")
        one += bin(cross).count("1")
        two += bin(common).count("1")
        tables += inputs
        buf = bytearray(4 * inputs)
        for pos, word in enumerate([out[e] for e in edges] + [cross, common]):
            shift = pos if pos < 10 else 16 + 8 * (pos - 10)
            while word:
                bit = word & -word
                buf[4 * (bit.bit_length() - 1) + shift // 8] |= 1 << (shift % 8)
                word ^= bit
        digest.update(buf)
    print(json.dumps(dict(tables=tables, singles=one, doubles=two,
                          greedy_sha256=digest.hexdigest()), sort_keys=True))


if __name__ == "__main__":
    replay()
