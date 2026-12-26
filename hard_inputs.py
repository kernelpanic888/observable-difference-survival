"""Attain the full-query lower bound on the {0, ?} restriction.

A one bit represents an unknown cell, not a recorded one. The decision
procedure receives only a query callback and the public dimensions and
partitions. Its reference oracle enumerates policies on complete tables and
takes the OR over all compatible completions, as in check_parity.py.

The count is per fixed strict refinement and per output. It does not claim
that these are all hard inputs for trees on the full ternary alphabet.
"""
import json
import sys

sys.dont_write_bytecode = True
from check_parity import partitions, subset_or, wins


def prepare(fine, coarse):
    """Produce blocks of fine classes, visiting unmerged blocks first."""
    grouped = {}
    parent = {}
    for x, (c, d) in enumerate(zip(fine, coarse)):
        if parent.setdefault(c, d) != d:
            raise ValueError("The fine partition must refine the coarse one")
        grouped.setdefault(d, {}).setdefault(c, []).append(x)
    return sorted((list(g.values()) for g in grouped.values()),
                  key=lambda block: len(block) > 1)


def decide(blocks, m, query):
    """Decide Possible by probing individual cells. Never probe one twice."""
    def available(rows, a):
        # The short-circuit AND has one fully read pattern for each answer.
        return all(query(x, a) for x in rows)

    # Only the rows of merged blocks need to be revisited. A row is a
    # fine class, and its bit at a is the AND of its original unknown bits.
    active = []
    for block in blocks:
        if len(block) == 1:
            if not any(available(block[0], a) for a in range(m)):
                return False
        else:
            active.append(block)

    # The forbidden words F are constant separately on each active block.
    # Record the unread suffix after the first one of each compressed row.
    suffixes = []
    outside = False
    for j, block in enumerate(active):
        anchor = None
        for i, rows in enumerate(block):
            last = j == len(active) - 1 and i == len(block) - 1
            for a in range(m):
                if last and a == m - 1 and not suffixes:
                    # No earlier active row stopped before the last column.
                    # Either the final row is empty or the word is all last
                    # columns, with no possible alternative. Both give NO.
                    return False
                if available(rows, a):
                    if anchor is None:
                        anchor = a
                    elif a != anchor:
                        outside = True
                    if a + 1 < m:
                        suffixes.append((rows, a + 1))
                    break
            else:
                return False

    # A word outside F already separates a block. For a word in F, any
    # extra one suffices: swap to that action in its row and keep the
    # first choice in another row of the same (non-singleton) block.
    return outside or any(available(rows, a)
                          for rows, start in suffixes for a in range(start, m))


def probe_log(mask, blocks, m):
    """Return the answer and the number of distinct original cells probed."""
    visited = set()

    def query(x, a):
        address = x * m + a
        if address in visited:
            raise AssertionError(("repeated query", x, a))
        visited.add(address)
        return bool(mask & (1 << address))

    answer = decide(blocks, m, query)
    return answer, len(visited)


def strict_pairs(n):
    parts = list(partitions(n))
    return [(r, p) for r in parts for p in parts
            if r != p and len(set(zip(r, p))) == len(set(r))]


def check(n, m, pairs=None):
    exhaustive = pairs is None
    if exhaustive:
        pairs = strict_pairs(n)
    all_parts = {part for pair in pairs for part in pair}
    winning = {p: wins(p, m) for p in all_parts}
    by_h = {}
    yes = full_yes = full_no = expected_each = 0
    for r, p in pairs:
        blocks = prepare(r, p)
        k = len(set(r))
        h = sum(len(block) > 1 for block in blocks)
        by_h[h] = by_h.get(h, 0) + 1
        reference = bytearray(v and not w for v, w in zip(winning[r], winning[p]))
        subset_or(reference, n * m)
        full = [0, 0]
        for u, expected in enumerate(reference):
            answer, queries = probe_log(u, blocks, m)
            if answer != expected or queries > n * m:
                raise AssertionError((n, m, r, p, u, answer, expected, queries))
            yes += int(answer)
            if queries == n * m:
                # Every fully read compressed zero has exactly one recorded
                # zero, in its final original position. Fully read words have
                # k compressed ones for NO and k+1 for YES.
                weight = bin(u).count("1")
                target_weight = n * m - k * m + k + int(answer)
                if weight != target_weight:
                    raise AssertionError((n, m, r, p, u, answer, weight, target_weight))
                full[answer] += 1
        target = m ** h - 1
        if full != [target, target]:
            raise AssertionError((n, m, r, p, h, full, target))
        full_no += full[0]
        full_yes += full[1]
        expected_each += target
    checks = len(pairs) * (1 << (n * m))
    return dict(n=n, m=m, coverage="all strict pairs" if exhaustive else pairs,
                pairs=len(pairs), pairs_by_h={str(h): by_h[h] for h in sorted(by_h)},
                log_pair_checks=checks, yes=yes, no=checks - yes, full_yes=full_yes,
                full_no=full_no, predicted_per_answer=expected_each,
                full_weight_checks=full_yes + full_no, mismatches=0)


def totals(rows):
    return {key: sum(r[key] for r in rows) for key in
            ("pairs", "log_pair_checks", "yes", "no", "full_yes", "full_no",
             "predicted_per_answer", "full_weight_checks", "mismatches")}


def run():
    primary = [check(n, m) for n, m in
               [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)]]
    extra = [check(4, 3), check(6, 2, [((0, 1, 2, 3, 4, 5), (0, 0, 1, 1, 2, 2))])]
    if (totals(primary)["pairs"] != 62 or extra[0]["pairs"] != 45
            or extra[1]["pairs_by_h"] != {"3": 1}):
        raise AssertionError("Unexpected coverage")
    return dict(primary=primary, primary_totals=totals(primary),
                extra=extra, totals=totals(primary + extra))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
