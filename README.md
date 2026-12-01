# Left to Solve research

## Erdős 616

Can a 21-uniform hypergraph require five vertices to meet all its edges when every subfamily spanning at most 60 vertices has a common vertex? A finite witness cannot have exactly 17 shared vertices. The proof uses expansion of a 126-vertex graph to force common vertices across families of edges. A second argument excludes transitive actions on shared vertices at every remaining core size. These are independently reviewed written proofs. [17-vertex exclusion](erdos616/SeventeenVertices.md) · [Symmetry obstruction](erdos616/SharedCore.md)

## Erdős 700

Erdős and Szekeres asked when the minimum of the numbers gcd(n, binomial(n,k)), for 1 < k ≤ n/2, equals n divided by its largest prime-power divisor. The equality holds whenever n is a positive power of a prime b multiplied by a prime whose base-b digits are all ones and whose length is at least two.

The written proof explains the digit-sum argument and its antecedents. Both Lean certificates use the original definitions from the pinned Formal Conjectures project. The general classification is open. [Proof and verification instructions](erdos700/RepunitFamily.md) · [General Lean certificate](erdos700/PrimeRepunitFamily.lean) · [Project problem](https://lefttosolve.com/p/Erdos700.erdos_700.variants.prime_power_divisor)
