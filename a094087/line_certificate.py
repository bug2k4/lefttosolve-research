"""Verify a cyclic integer inequality used in the torus domination bound."""

from collections import deque
from itertools import product


def local(a, b, c, k):
    """Lower bound on recentered cost and possible clipped excess values.

    States -3 and k denote all <= -3 and all >= k respectively.
    """
    p = max(a, 0) + max(c, 0)
    if b == -3:
        if p < 10 and k not in (a, c):
            return 0, ()
        # 3q+1 <= p_actual when the middle deviation is -q.
        return 2, range(8)
    base = (b if b >= 0 else 5 * b) - 3 + 2 * p
    w = a + 3 * b + c - 1
    if b < 0:
        base = max(base, -b - 1)
    low = 0 if -3 in (a, c) else min(7, w)
    high = 7 if k in (a, b, c) else min(7, w)
    return base, range(max(0, low), high + 1)


def bonus(t, u, v, w, x):
    """Charge the line w once both neighbours are known. Check isolation of v."""
    capacity = w >= 2 and min(v, x) >= 1 and max(v, x) >= 2
    good = v == 2 and t == u == w == x == 0
    return (0 if capacity else w) + 2 * good


def graph(k):
    # All pairs of clipped deviations and all four-line histories, even
    # histories that cannot occur for an actual dominating set.
    def successors(s):
        a, b, t, u, v, w = s
        for c in range(-3, k + 1):
            base, values = local(a, b, c, k)
            for x in values:
                yield (b, c, min(1, u), min(1, v), min(3, w), x), base + bonus(t, u, v, w, x)

    alphabet = range(-3, k + 1)
    states = product(alphabet, alphabet, range(2), range(2), range(4), range(8))
    return {s: list(successors(s)) for s in states}


def verify():
    edges = graph(7)
    dist = dict.fromkeys(edges, 0)
    queue = deque(edges)
    pending = set(edges)
    while queue:
        s = queue.popleft()
        pending.remove(s)
        for dest, weight in edges[s]:
            if dist[dest] > dist[s] + weight:
                dist[dest] = dist[s] + weight
                if dist[dest] < -6:
                    raise ValueError("unexpected potential below -6")
                if dest not in pending:
                    queue.append(dest)
                    pending.add(dest)
    for s, outgoing in edges.items():
        for dest, weight in outgoing:
            if dist[dest] > dist[s] + weight:
                raise ValueError("invalid potential")
    return len(edges), sum(map(len, edges.values())), min(dist.values())


if __name__ == "__main__":
    print(verify())
