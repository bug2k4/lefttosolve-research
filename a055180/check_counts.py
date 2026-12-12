"""Finite sanity checks for DelayedCoverage.md, independent of the limit argument.

The simulation retains counts, not the full list. The discrete marked-report
inequality and its continuous relaxation are checked using integer arithmetic.
"""
from collections import Counter
from math import isqrt


def stages(seed, steps):
    """Yield the initial state, then each updated frequency table and reports."""
    counts = Counter({seed: 1})
    yield counts, Counter()
    for _ in range(steps):
        reports = Counter(counts.values())
        counts = counts + Counter(dict.fromkeys(counts, 1)) + reports
        yield counts, reports


def marked(seed, timeline, multiplicity):
    used = Counter()
    for reports in timeline:
        number = 0
        for label, amount in reports.items():
            if label == seed:
                continue
            delta = min(amount, multiplicity - used[label])
            used[label] += delta
            number += delta
        yield number


def energy6(q):
    """Six times F for constant heights on unit intervals.

    For unit squares strictly above the diagonal, the mean truncated gap
    is the integer height minus the lag if positive. At equality it is 1/6.
    Inside a diagonal half-square it is height/2 - 1/6 for positive height.
    """
    total = 0
    for j, height in enumerate(q):
        if not height:
            continue
        total += height * (3 * height - 1)
        for i in range(max(0, j - height), j):
            total += q[i] * max(1, 6 * (height - j + i))
    return total


def check(seed, t, cutoff):
    """Check all marked quantities up to L=T+m using stage 2T omissions."""
    if not (t >= 9 and 0 <= cutoff <= isqrt(t)):
        raise ValueError("outside the test range")
    horizon = t + cutoff
    sizes, reports = [], []
    for step, (counts, incoming) in enumerate(stages(seed, 2 * t)):
        sizes.append(len(counts))
        if 1 <= step <= horizon:
            reports.append(incoming)
    r = 1 + sum(i not in counts for i in range(1, cutoff + 1))
    p = list(marked(seed, reports, r))
    if not r * (sizes[t] - 1) <= sum(p) <= r * (sizes[horizon] - 1):
        raise ValueError("marked count out of range")
    diag = sum(x*x for x in p)
    cross = sum(p[i] * (value - j + i - cutoff)
                for j, value in enumerate(p)
                for i in range(max(0, j + cutoff - value), j))
    lhs2 = diag + 2 * cross
    rhs2 = (2 * r * sum((j + 2) * x for j, x in enumerate(p))
            + r * cutoff**2 * sizes[horizon])
    q = [max(0, x - cutoff - 1) for x in p]
    integral6 = energy6(q)
    if not integral6 <= 3 * lhs2 <= 3 * rhs2:
        raise ValueError("energy comparison failed")
    return sizes[t], r, sum(p), integral6


if __name__ == "__main__":
    for seed in range(1, 6):
        for t in (16, 36, 100):
            for m in (0, 1, isqrt(t)):
                check(seed, t, m)
    print("45 finite checks passed")
    print("Seed 4, T=400, m=0", check(4, 400, 0))
