"""Second implementation. Produce ordered graph and obstruction certificates."""
from hashlib import sha256
from itertools import combinations, product
import json


def graph(code):
    adj = [0]*15
    for r in range(1, 5):
        for j in (1, 2):
            for h in reversed(range(r)):
                if r-h > code[(r-1)*2+j-1]:
                    continue
                y = 5*j+h
                # The column-zero copy sees every possible intermediate.
                if adj[r] & adj[y]:
                    continue
                for i in range(j):
                    x = 5*i+r
                    adj[x] |= 1 << y
                    adj[y] |= 1 << x
    edges = [(x, y) for x, y in combinations(range(15), 2) if adj[x] & (1 << y)]
    if any(adj[x] & adj[y] for x, y in edges):
        raise SystemExit("common neighbour")
    return edges


def main():
    pairs = [list(product(range(n), repeat=2)) for n in (2, 3, 4, 5)]
    graphs = [graph(a+b+c+d) for a, b, c, d in product(*pairs)]
    requests = [5-(p & ~b).bit_length() for b in range(16) for p in range(16) if p & ~b]
    ranks = [[1+max(a, b), 1+max(c, d, e), f+1]
             for a, b, c, d, e, f in product(range(3), repeat=6)]
    rows = []
    for a in range(9**4):
        points = [(a//9**k)%9 for k in (3, 2, 1, 0)]
        rows.append([1 if (x//3+y//3)%2 else 2 if (x%3+y%3)%2 else 0
                     for x, y in combinations(points, 2)])
    raw = json.dumps([graphs, requests, ranks, rows], separators=(",", ":")).encode()
    print(json.dumps(dict(tables=len(graphs), edges=sum(len(g) for g in graphs),
                          requests=len(requests), charges=len(ranks), lifts=len(rows),
                          empty=rows.count([0]*6), case_sha256=sha256(raw).hexdigest()),
                     sort_keys=True))


if __name__ == "__main__":
    main()
