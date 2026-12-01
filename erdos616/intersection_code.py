"""Exhaust the four-set families with pair intersections of size one or two."""

from itertools import combinations


def maximum_family(n):
    words = [frozenset(word) for word in combinations(range(n), 4)]
    neighbors = [
        sum(1 << j for j, other in enumerate(words) if len(word & other) in (1, 2))
        for word in words
    ]
    # Any nonempty family can be relabeled so that its first word is 0123.
    best = (0,)
    calls = 0

    def search(chosen, remaining):
        nonlocal best, calls
        calls += 1
        if len(chosen) > len(best):
            best = chosen

        # Greedily color the remaining compatibility graph. Each color class
        # is independent, so a clique uses at most one word of each color.
        order = []
        uncolored = remaining
        color = 0
        while uncolored:
            color += 1
            available = uncolored
            while available:
                bit = available & -available
                vertex = bit.bit_length() - 1
                order.append((bit, vertex, color))
                uncolored ^= bit
                available &= ~(bit | neighbors[vertex])

        # At each branch, the still-remaining vertices are a prefix of order,
        # so the last color in that prefix bounds any further extension.
        for bit, vertex, color in reversed(order):
            if len(chosen) + color <= len(best):
                break
            remaining ^= bit
            search(chosen + (vertex,), remaining & neighbors[vertex])

    search((0,), neighbors[0])
    return tuple(tuple(sorted(words[i])) for i in best), calls


def main():
    for n in (8, 9):
        witness, calls = maximum_family(n)
        if any(len(set(a) & set(b)) not in (1, 2) for a, b in combinations(witness, 2)):
            raise RuntimeError("invalid maximum-family witness")
        print(f"n={n}: maximum={len(witness)}, recursive calls={calls}")
        print("  " + " ".join("".join(map(str, word)) for word in witness))


if __name__ == "__main__":
    main()
