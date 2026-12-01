# Left to Solve research

## Erdős 616

Can a 21-uniform hypergraph require five vertices to meet all its edges when every subfamily spanning at most 60 vertices has a common vertex? A finite witness needs at least 20 vertices that belong to multiple edges. More generally, for every integer $d\ge4$, a $(5d+1)$-uniform witness with the $15d$-vertex local condition and transversal number at least $d+1$ needs at least $4d+2$ shared vertices. At uniformity 21, the proof uses forced vertices to reduce the last case to a finite search on the 126 four-subsets of nine points. A short Python replay verifies the exclusion. At exactly $4d+3$ shared vertices, each minimum core also forces a shared vertex outside itself in every edge meeting it in $d+1$ points. [20-vertex bound and replay](erdos616/NineteenVertices.md) · [19-vertex bound](erdos616/EighteenVertices.md) · [General bound](erdos616/SharedVertexBound.md) · [Forced vertices and perfect matching cuts](erdos616/MatchingCut.md) · [17-vertex argument](erdos616/SeventeenVertices.md) · [Symmetry obstruction](erdos616/SharedCore.md)

## Erdős 700

Erdős and Szekeres asked when the minimum of the numbers gcd(n, binomial(n,k)), for 1 < k ≤ n/2, equals n divided by its largest prime-power divisor. The equality holds whenever n is a positive power of a prime b multiplied by a prime whose base-b digits are all ones and whose length is at least two.

The written proof explains the digit-sum argument and its antecedents. Both Lean certificates use the original definitions from the pinned Formal Conjectures project. The general classification is open. [Proof and verification instructions](erdos700/RepunitFamily.md) · [General Lean certificate](erdos700/PrimeRepunitFamily.lean) · [Project problem](https://lefttosolve.com/p/Erdos700.erdos_700.variants.prime_power_divisor)
