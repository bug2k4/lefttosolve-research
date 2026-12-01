"""Enumerate proper supports in KG(9,4) with one neighbor at every outside vertex."""

import argparse
from collections import Counter
from itertools import combinations


GROUND_SIZE = 9
VERTICES = tuple(mask for mask in range(1 << GROUND_SIZE) if mask.bit_count() == 4)
VERTEX_BITS = tuple(1 << index for index in range(len(VERTICES)))
ALL_VERTICES = (1 << len(VERTICES)) - 1
NEIGHBORS = tuple(
    sum(bit for other, bit in zip(VERTICES, VERTEX_BITS) if vertex & other == 0)
    for vertex in VERTICES
)
ROOT_OUTSIDE = 0b000001111
ROOT_INSIDE = 0b011110000


def vertex_bit(vertex):
    return VERTEX_BITS[VERTICES.index(vertex)]


def enumerate_supports(minimum_size):
    """Return every support of sufficient size with the fixed outside-to-inside arc."""
    supports = set()
    calls = 0

    def search(inside, outside):
        nonlocal calls
        calls += 1
        while True:
            if len(VERTICES) - outside.bit_count() < minimum_size:
                return
            previous = inside, outside
            choice = 0
            for center, adjacent in zip(VERTEX_BITS, NEIGHBORS):
                if center & inside:
                    continue
                count = (adjacent & inside).bit_count()
                available = adjacent & ~outside
                if count > 1 or not available:
                    if center & outside:
                        return
                    inside |= center
                elif center & outside:
                    if count == 1:
                        outside |= available & ~inside
                    elif available.bit_count() == 1:
                        inside |= available
                    elif not choice or available.bit_count() < choice.bit_count():
                        choice = available
            if previous == (inside, outside):
                break

        assigned = inside | outside
        if assigned == ALL_VERTICES:
            supports.add(frozenset(vertex for vertex, bit in zip(VERTICES, VERTEX_BITS) if bit & inside))
            return

        if choice:
            # This outside center needs exactly one of its remaining neighbors.
            candidates = choice
            while candidates:
                chosen = candidates & -candidates
                search(inside | chosen, outside | (choice ^ chosen))
                candidates ^= chosen
        else:
            branch, _ = max(
                ((bit, adjacent) for bit, adjacent in zip(VERTEX_BITS, NEIGHBORS)
                 if not bit & assigned),
                key=lambda entry: (entry[1] & assigned).bit_count(),
            )
            search(inside, outside | branch)
            search(inside | branch, outside)

    # Every proper support has an edge from an outside vertex to its unique
    # inside neighbor. Ground permutations are transitive on ordered disjoint
    # four-sets, so one such edge may be moved to this fixed pair.
    search(vertex_bit(ROOT_INSIDE), vertex_bit(ROOT_OUTSIDE))
    return supports, calls


def validate_support(support):
    """Check the definition independently by listing four-subsets of complements."""
    ground = frozenset(range(GROUND_SIZE))
    sets = {frozenset(point for point in ground if mask & (1 << point)) for mask in support}
    for word in map(frozenset, combinations(ground, 4)):
        if word in sets:
            continue
        count = sum(frozenset(other) in sets for other in combinations(ground - word, 4))
        if count != 1:
            raise RuntimeError(f"outside vertex {sorted(word)} has {count} neighbors in the support")


def normalized_parity_supports():
    supports = set()
    for left, right in combinations(range(GROUND_SIZE), 2):
        pair = (1 << left) | (1 << right)
        if (ROOT_OUTSIDE & pair).bit_count() != 1 or (ROOT_INSIDE & pair).bit_count() == 1:
            continue
        supports.add(frozenset(vertex for vertex in VERTICES if (vertex & pair).bit_count() != 1))
    return supports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-size", type=int, default=56, help="minimum support size (default 56)")
    args = parser.parse_args()
    if not 1 <= args.min_size <= len(VERTICES):
        parser.error(f"minimum size must be from 1 to {len(VERTICES)}")

    supports, calls = enumerate_supports(args.min_size)
    for support in supports:
        validate_support(support)
    parity = normalized_parity_supports()
    if len(parity) != 4 or any(len(support) != 56 for support in parity):
        raise RuntimeError("unexpected parity-support count or size")
    for support in parity:
        validate_support(support)
    expected = parity if args.min_size <= 56 else set()
    if {support for support in supports if len(support) >= 56} != expected:
        raise RuntimeError("large supports differ from the normalized parity supports")

    counts = dict(sorted(Counter(map(len, supports)).items()))
    print(f"normalized supports of size >= {args.min_size}: {counts}")
    print(f"recursive calls: {calls}")
    print("verified: no proper support exceeds 56, and all size-56 supports have even pair parity")


if __name__ == "__main__":
    main()
