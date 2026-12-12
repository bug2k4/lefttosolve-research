# Left to Solve research

## Toroidal grids · OEIS A094087

How many stations cover a wraparound grid if a station reaches its own cell and the four nearest neighbors? For side lengths $m,n$ at least 11 and both congruent to 1 modulo 5, every cover needs at least $(2mn+m+n)/10$ stations. For a square of side $5r+1$ this gives $5r^2+3r+1$ after rounding, leaving a gap of $r-2$ to the conjecture. [Proof and finite certificate](a094087/TwoDirections.md) · [Python replay](a094087/line_certificate.py)

## Erdős 616

Can a 21-uniform hypergraph require five vertices to meet all its edges when every subfamily spanning at most 60 vertices has a common vertex? A finite witness needs at least 20 vertices that belong to multiple edges. More generally, for every integer $d\ge4$, a $(5d+1)$-uniform witness with the $15d$-vertex local condition and transversal number at least $d+1$ needs at least $4d+2$ shared vertices. At uniformity 21, the proof uses forced vertices to reduce the last case to a finite search on the 126 four-subsets of nine points. A short Python replay verifies the exclusion. At exactly $4d+3$ shared vertices, each minimum core also forces a shared vertex outside itself in every edge meeting it in $d+1$ points. [20-vertex bound and replay](erdos616/NineteenVertices.md) · [19-vertex bound](erdos616/EighteenVertices.md) · [General bound](erdos616/SharedVertexBound.md) · [Forced vertices and perfect matching cuts](erdos616/MatchingCut.md) · [17-vertex argument](erdos616/SeventeenVertices.md) · [Symmetry obstruction](erdos616/SharedCore.md)

## Erdős 700

Erdős and Szekeres asked when the minimum of the numbers gcd(n, binomial(n,k)), for 1 < k ≤ n/2, equals n divided by its largest prime-power divisor. The equality holds whenever n is a positive power of a prime b multiplied by a prime whose base-b digits are all ones and whose length is at least two.

The written proof explains the digit-sum argument and its antecedents. Both Lean certificates use the original definitions from the pinned Formal Conjectures project. The general classification is open. [Proof and verification instructions](erdos700/RepunitFamily.md) · [General Lean certificate](erdos700/PrimeRepunitFamily.lean) · [Project problem](https://lefttosolve.com/p/Erdos700.erdos_700.variants.prime_power_divisor)
