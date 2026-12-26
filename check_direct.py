"""Compare the grouped scan with complete tables and deterministic policies.

Run python3 check_direct.py from the companion directory. The JSON separates
the six strict-refinement suites from extra boundary tests. All tests use
the standard library. The exponential oracle is not part of the algorithm.
"""
import json
from itertools import product
from pathlib import Path
from direct import classify, group_rows, scan_grouped


def partitions(n):
    """Enumerate each unlabeled partition once as a restricted growth string."""
    if n == 1:
        yield (0,)
        return
    for part in partitions(n - 1):
        for k in range(max(part) + 2):
            yield part + (k,)


class ReadLog:
    """Trace every log access independently of the algorithm's visit counter."""
    def __init__(self, cells):
        self.cells = cells
        self.reads = []

    def __getitem__(self, index):
        self.reads.append(index)
        return self.cells[index]


def check_size(n, m, equal=False):
    parts = list(partitions(n))
    pairs = [(r, p) for r in parts for p in parts
             if (r == p) == equal and all(r[i] != r[j] or p[i] == p[j]
                                          for i in range(n) for j in range(n))]
    # Oracle: explicitly try policies for each complete table, with no masks.
    tables = list(product((0, 1), repeat=n * m))
    winning = {}
    for part in parts:
        policies = list(product(range(m), repeat=1 + max(part)))
        winning[part] = {t for t in tables if any(
            all(t[i * m + f[part[i]]] for i in range(n)) for f in policies)}
    prepared = []
    for r, p in pairs:
        blocks = group_rows(r, p)
        expected = (n + 3 * len(set(r)) + 2 * len(set(p))) * m
        order = [x * m + a for block in blocks for rows in block
                 for x in rows for a in range(m)]
        if sorted(order) != list(range(n * m)):
            raise AssertionError(("Invalid grouping", r, p))
        prepared.append((r, p, blocks, winning[r] - winning[p], expected, order))
    totals = dict(checks=0, certain=0, ambiguous=0, excluded=0,
                  cell_reads=0, visits=0, mismatches=0, schedule_mismatches=0)
    for log in product((-1, 0, 1), repeat=n * m):
        completions = list(product(*[(0, 1) if b == -1 else (b,) for b in log]))
        for r, p, blocks, positive, expected, order in prepared:
            outcomes = {t in positive for t in completions}
            reference = ("certain" if outcomes == {True} else
                         "ambiguous" if True in outcomes else "excluded")
            traced = ReadLog(log)
            verdict, visits = scan_grouped(traced, m, blocks)
            totals["checks"] += 1
            totals[verdict] += 1
            totals["cell_reads"] += len(traced.reads)
            totals["visits"] += visits
            totals["mismatches"] += int(verdict != reference)
            totals["schedule_mismatches"] += int(
                visits != expected or visits > 6 * n * m or traced.reads != order)
            if totals["mismatches"] or totals["schedule_mismatches"]:
                raise AssertionError((n, m, r, p, log, reference, verdict, expected,
                                      visits, order, traced.reads))
    return dict(n=n, m=m, pairs=len(pairs), logs=3 ** (n * m),
                relation="equal" if equal else "strict", **totals)


def summarize(rows):
    keys = ("pairs", "checks", "certain", "ambiguous", "excluded",
            "cell_reads", "visits", "mismatches", "schedule_mismatches")
    return {k: sum(row[k] for row in rows) for k in keys}


def run():
    strict = [check_size(n, m) for n, m in
              [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)]]
    published = json.loads(Path(__file__).with_name("census.json").read_text())
    main = next(r for r in strict if r["n"] == r["m"] == 3)
    if (main["checks"] != published["checks"] or
            any(main[k] != v for k, v in published["results"].items())):
        raise AssertionError("Published 3x3 census disagrees")
    boundary = [check_size(1, 1, equal=True), check_size(2, 1), check_size(3, 1),
                check_size(2, 2, equal=True), check_size(3, 2, equal=True)]
    # Nonconsecutive fine labels and a coarse label other than zero.
    if classify([1, 0, 0, 1, 1, 0], 2, [2, 0, 2], [1, 1, 1]) != ("certain", 22):
        raise AssertionError("Unexpected result with gaps in labels")
    try:
        classify([1, 0, 0, 1], 2, [0, 0], [0, 1])
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted partitions without refinement")
    return dict(strict=strict, strict_totals=summarize(strict),
                boundary=boundary, boundary_totals=summarize(boundary),
                label_tests=["gapped labels", "non-refinement rejected"])


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
