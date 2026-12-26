"""Check the signed sum separately for each ordered pair of partitions.

In a log of zeros and unknown cells, let U be its set of unknown cells.
A complete Boolean table is identified with the set T of its ones. Exactly
the tables T contained in U fit that log. The Boolean subset transform below
takes the OR of the complete-table answers over every such T. The computation
uses neither the grouped criterion nor the implementation in direct.py.
"""
import json
from itertools import product


def partitions(n):
    """Use a restricted growth string for each unlabeled partition."""
    for labels in product(range(n), repeat=n):
        if all(a <= 1 + max(labels[:i], default=-1) for i, a in enumerate(labels)):
            yield labels


def wins(part, m):
    """Enumerate policies and test containment of their required safe cells."""
    masks = [sum(1 << (x * m + f[c]) for x, c in enumerate(part))
             for f in product(range(m), repeat=1 + max(part))]
    return bytearray(any(t & mask == mask for mask in masks)
                     for t in range(1 << (len(part) * m)))


def subset_or(values, width):
    """Replace each entry indexed by U with the OR over all submasks of U."""
    for j in range(width):
        bit = 1 << j
        for start in range(bit, len(values), 2 * bit):
            for u in range(start, start + bit):
                values[u] |= values[u - bit]


def check(n, m, equal=False):
    parts = list(partitions(n))
    winning = {p: wins(p, m) for p in parts}
    signs = [(-1) ** bin(u).count("1") for u in range(1 << (n * m))]
    pairs = nonzero = max_h = 0
    histogram = {}
    for r in parts:
        for p in parts:
            if (r == p) != equal:
                continue
            if any(r[x] == r[y] and p[x] != p[y] for x in range(n) for y in range(x)):
                continue
            k = len(set(r))
            h = sum(len({r[x] for x in range(n) if p[x] == d}) >= 2 for d in set(p))
            possible = bytearray(v and not w for v, w in zip(winning[r], winning[p]))
            subset_or(possible, n * m)
            signed = sum(sign for sign, valid in zip(signs, possible) if valid)
            formula = (-1) ** (m * (n + k) + k) * (1 - m ** h)
            if signed != formula:
                raise AssertionError((n, m, r, p, k, h, signed, formula))
            pairs += 1
            nonzero += int(signed != 0)
            max_h = max(max_h, h)
            histogram[signed] = histogram.get(signed, 0) + 1
    return dict(n=n, m=m, relation="equal" if equal else "strict", pairs=pairs,
                log_pair_checks=pairs * len(signs), max_h=max_h,
                nonzero=nonzero, mismatches=0,
                signed_sum_histogram={str(s): histogram[s] for s in sorted(histogram)})


def summarize(rows):
    totals = {key: sum(r[key] for r in rows)
              for key in ("pairs", "log_pair_checks", "nonzero", "mismatches")}
    totals["max_h"] = max(r["max_h"] for r in rows)
    return totals


def run():
    primary = [check(n, m) for n, m in
               [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)]]
    extra = [check(4, 3)]
    edge = [check(n, 1) for n in (2, 3, 4)]
    edge += [check(n, m, equal=True) for n, m in [(1, 1), (2, 2), (3, 2), (4, 3)]]
    if (summarize(primary)["pairs"] != 62 or
            any(r["nonzero"] != r["pairs"] for r in primary + extra) or
            any(r["nonzero"] for r in edge)):
        raise AssertionError("Unexpected coverage or vanishing pattern")
    return dict(primary=primary, primary_totals=summarize(primary), extra=extra,
                strict_totals=summarize(primary + extra), boundary=edge,
                boundary_totals=summarize(edge), totals=summarize(primary + extra + edge))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
