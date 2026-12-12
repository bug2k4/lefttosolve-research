"""Exact finite checks for the weighted counting inequality in WaitingTimes.md."""
from collections import defaultdict

if __package__:
    from .check_counts import stages, energy6
else:
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from check_counts import stages, energy6


def verify(seed, horizon, r, m):
    """Classify once at the horizon, then check every prefix independently."""
    if min(seed, horizon, r) < 1 or m < 0:
        raise ValueError("invalid input")
    seen = defaultdict(list)
    sizes = [1]
    wait = initial = 0
    born = {seed: 0}
    for t, (counts, reports) in enumerate(stages(seed, horizon)):
        if t:
            sizes.append(len(counts))
        for x, hits in reports.items():
            if x != seed:
                born.setdefault(x, t)
                seen[x].extend([t - 1] * min(hits, r - len(seen[x])))
        if t < horizon:
            wait += sum(len(steps) < r for steps in seen.values())
            initial += sum(x != seed and n == t - born[x] + 1
                           for x, n in counts.items())
    p = [0] * horizon
    g = [0] * horizon
    weighted = [0] * horizon
    exceptions = delayed = 0
    for x, times in seen.items():
        b = times[0]
        last = times[-1] if len(times) == r else horizon - 1
        delayed += last - b
        if len(times) == r and last <= b + m:
            for t in times:
                g[t] += 1
                p[t] += 1
                weighted[t] += x
        else:
            exceptions += 1
            p[b] += r
            weighted[b] += r * x
    if wait != delayed or (r == 2 and initial != wait):
        raise AssertionError("waiting time")
    if sum(p) != r * (sizes[-1] - 1) or sum(p) - sum(g) != r * exceptions:
        raise AssertionError("mark mass")
    late = sizes[-1] - sizes[max(0, horizon - m)]
    if m * (exceptions - late) > wait:
        raise AssertionError("exception count")
    q = [max(0, a - m - 1) for a in g]
    count = value = lhs2 = payment = 0
    for t, a in enumerate(p):
        count += a
        value += weighted[t]
        payment += (t + 2) * a
        lhs2 += a * a + 2 * sum(p[s] * (g[t] - t + s - m)
                                for s in range(max(0, t + m - g[t]), t))
        rhs2 = 2 * r * payment + r * r * m * m * sizes[t + 1]
        if not (energy6(q[:t+1]) <= 3 * lhs2 and
                lhs2 <= lhs2 + 2 * r * value - count * count <= rhs2):
            raise AssertionError((seed, horizon, r, m, t))
    return sizes[-1], exceptions, wait, sum(g)


if __name__ == "__main__":
    for seed in range(1, 6):
        for horizon in (1, 14, 64, 144):
            for r in (1, 2, 3, 5, 9):
                for m in (0, 1, 3, 12):
                    verify(seed, horizon, r, m)
    print("400 cases passed, every prefix checked")
    print("Seed 4, T=400, r=2, m=20", verify(4, 400, 2, 20))
