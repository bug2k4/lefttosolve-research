"""Verify that the saturated KG(9,4) support profiles cannot cover all directed arcs."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from time import monotonic

from saturated_supports import GROUND_SIZE, ROOT_INSIDE, ROOT_OUTSIDE, VERTICES, enumerate_supports


VERTEX_INDEX = {vertex: index for index, vertex in enumerate(VERTICES)}
ALL_VERTICES = (1 << len(VERTICES)) - 1
DIRECTED_ARCS = tuple(
    (source, target)
    for source, vertex in enumerate(VERTICES)
    for target, neighbor in enumerate(VERTICES)
    if vertex & neighbor == 0
)
ALL_ARCS = (1 << len(DIRECTED_ARCS)) - 1
OUTGOING = [[] for _ in VERTICES]
for index, (source, target) in enumerate(DIRECTED_ARCS):
    OUTGOING[source].append((target, 1 << index))


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def support_mask(vertices):
    return sum(1 << VERTEX_INDEX[vertex] for vertex in vertices)


def vertex_label(index):
    return "".join(map(str, bit_indices(VERTICES[index])))


def swap_ground_points(vertex, point):
    if ((vertex >> point) ^ (vertex >> (point + 1))) & 1:
        return vertex ^ (3 << point)
    return vertex


def support_orbits(normalized_supports):
    swaps = [
        tuple(1 << VERTEX_INDEX[swap_ground_points(vertex, point)] for vertex in VERTICES)
        for point in range(GROUND_SIZE - 1)
    ]
    normalized = {support_mask(support) for support in normalized_supports}
    inside = support_mask((ROOT_INSIDE,))
    outside = support_mask((ROOT_OUTSIDE,))
    seen = set()
    orbits = defaultdict(list)
    for seed in sorted(normalized):
        if seed in seen:
            continue
        orbit = {seed}
        pending = [seed]
        # Adjacent transpositions generate all permutations of the ground set.
        for support in pending:
            members = tuple(bit_indices(support))
            for swap in swaps:
                image = sum(swap[index] for index in members)
                if image not in orbit:
                    orbit.add(image)
                    pending.append(image)

        normalized_images = {mask for mask in orbit if mask & inside and not mask & outside}
        if normalized_images != normalized & orbit:
            raise RuntimeError("orbit and normalized enumeration disagree")
        size = seed.bit_count()
        if len(orbit) * (len(VERTICES) - size) != len(normalized_images) * len(DIRECTED_ARCS):
            raise RuntimeError("orbit and normalized arc counts disagree")
        seen.update(orbit)
        orbits[size].append((seed, orbit))
    return orbits


def entering_arcs(support):
    arcs = 0
    for source in bit_indices(ALL_VERTICES ^ support):
        entries = [arc for target, arc in OUTGOING[source] if support & (1 << target)]
        if len(entries) != 1:
            raise RuntimeError("an orbit image violates the one-sided support condition")
        arcs |= entries[0]
    return arcs


def verify_profile(profile, by_size, orbits):
    anchor_size = min(set(profile), key=lambda size: (len(by_size[size]), size))
    remaining = list(profile)
    remaining.remove(anchor_size)
    # A cover has some support of anchor_size. Relabel its ground points to
    # the representative of its orbit, then allow all other compatible supports.
    for anchor, _ in orbits[anchor_size]:
        anchor_arcs = entering_arcs(anchor)
        covered = anchor_arcs
        compatible = {}
        for size in sorted(set(remaining)):
            choices = [arcs for arcs in by_size[size] if arcs & anchor_arcs == 0]
            compatible[size] = len(choices)
            for arcs in choices:
                covered |= arcs
        uncovered = ALL_ARCS & ~covered
        if not uncovered:
            raise RuntimeError(f"profile {profile}, anchor {anchor:032x} has no uncovered-arc certificate")
        source, target = DIRECTED_ARCS[next(bit_indices(uncovered))]
        print(f"{profile}, anchor {anchor:032x}: {compatible}; "
              f"uncovered arc {vertex_label(source)}->{vertex_label(target)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proper-count", type=int, choices=(7, 8, 9), help="restrict to one proper-support count")
    args = parser.parse_args()
    start = monotonic()
    if len(DIRECTED_ARCS) != 630:
        raise RuntimeError("unexpected directed-arc count")

    normalized, calls = enumerate_supports(1)
    print(f"normalized supports: {dict(sorted(Counter(map(len, normalized)).items()))}; "
          f"enumeration calls: {calls}", flush=True)
    orbits = support_orbits(normalized)
    orbit_sizes = {size: [len(orbit) for _, orbit in orbits[size]] for size in sorted(orbits)}
    print(f"orbit sizes: {orbit_sizes}", flush=True)
    by_size = {size: [entering_arcs(support) for _, orbit in group for support in orbit]
               for size, group in orbits.items()}
    for proper_count in (args.proper_count,) if args.proper_count else (7, 8, 9):
        for profile in combinations_with_replacement(sorted(by_size), proper_count):
            # Each proper support contributes one arc per outside vertex.
            if sum(len(VERTICES) - size for size in profile) == len(DIRECTED_ARCS):
                verify_profile(profile, by_size, orbits)
    print(f"all requested profiles excluded in {monotonic() - start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
