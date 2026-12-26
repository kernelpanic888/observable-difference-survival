"""Three verdicts for independent completions and nested observations.

Use classify(log, m, fine, coarse) for a flat row-major log. A cell is
-1 (unknown), 0 (loss) or 1 (safe). The observation labels must be integers
in range(n), where n is the number of rows. A visit is one iteration of an
action loop, as in ScanCost.lean. It is not a machine instruction or a timer.
"""
from typing import NamedTuple


class ScanResult(NamedTuple):
    verdict: str
    visits: int


def group_rows(fine, coarse):
    """Build nonempty nested lists in O(n) time and space. Gaps are allowed."""
    n = len(fine)
    if n == 0 or len(coarse) != n:
        raise ValueError("Supply two equally sized nonempty label sequences")
    owner = [None] * n
    classes = [[] for _ in range(n)]
    blocks = [[] for _ in range(n)]
    for x, (c, d) in enumerate(zip(fine, coarse)):
        if not (0 <= c < n and 0 <= d < n):
            raise ValueError("Labels must be integers in range(n)")
        if owner[c] is None:
            owner[c] = d
            blocks[d].append(classes[c])
        elif owner[c] != d:
            raise ValueError("The fine partition must refine the coarse one")
        classes[c].append(x)
    return [block for block in blocks if block]


def scan_grouped(log, m, blocks):
    """Scan a valid log and the output of group_rows without early exits."""
    visits = 0
    all_known = all_allowed = True
    block_certain = block_possible = False
    for block in blocks:
        fixed_intersection, free_union, allowed_intersection = [], [], []
        free = 0
        for a in range(m):  # startBlock
            visits += 1
            fixed_intersection.append(True)
            free_union.append(False)
            allowed_intersection.append(True)
        for rows in block:
            known, allowed = [], []
            for a in range(m):  # startClass
                visits += 1
                known.append(True)
                allowed.append(True)
            for x in rows:
                for a in range(m):  # readRow
                    visits += 1
                    cell = log[x * m + a]
                    if cell not in (-1, 0, 1):
                        raise ValueError("Cells must be -1, 0 or 1")
                    known[a] &= cell == 1
                    allowed[a] &= cell != 0
            has_known = has_allowed = False
            for a in range(m):  # checkClass
                visits += 1
                has_known |= known[a]
                has_allowed |= allowed[a]
            all_known &= has_known
            all_allowed &= has_allowed
            free += int(not has_known)
            for a in range(m):  # mergeClass
                visits += 1
                allowed_intersection[a] &= allowed[a]
                if has_known:
                    fixed_intersection[a] &= known[a]
                else:
                    free_union[a] |= allowed[a]
        shared = outside = common_allowed = False
        union_size = 0
        for a in range(m):  # finishBlock
            visits += 1
            shared |= fixed_intersection[a]
            outside |= free_union[a] and not fixed_intersection[a]
            union_size += int(free_union[a])
            common_allowed |= allowed_intersection[a]
        block_possible |= not shared or outside or (free >= 2 and union_size >= 2)
        block_certain |= not common_allowed
    possible = all_allowed and block_possible
    certain = all_known and block_certain
    if certain and not possible:
        raise AssertionError("Inconsistent verdict")
    verdict = "certain" if certain else "ambiguous" if possible else "excluded"
    return ScanResult(verdict, visits)


def classify(log, m, fine, coarse):
    """Classify a log and return the verdict and the measured visit count."""
    if m <= 0 or len(log) != m * len(fine):
        raise ValueError("Expected n*m cells and at least one action")
    return scan_grouped(log, m, group_rows(fine, coarse))
