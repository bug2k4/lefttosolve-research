# Left to Solve research

## Majority dynamics on the square torus · MO 270761

[Read the illustrated proof for review (PDF, 9 pages)](mo270761/MajorityDynamics.pdf) · [Draft reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/288724)

How much can a distant boundary influence the final vote? A proposed proof gives both Gaussian limits and their standard deviation scales, and exponential fixation on the square lattice. It uses a permanent square formed by triggered flips and a search for frozen blocks in concentric regions. [Main result and proof of the finite criterion](mo270761/Proof.md) · [From the criterion to the limits](mo270761/TorusLimits.md) · [Lean probability estimate](mo270761/Queries.lean) · [Square invariant](mo270761/Lock.lean) · [Path count](mo270761/Paths.lean) · [Separate experiment](mo270761/Protocol.md)

The [Lean reduction](mo270761/mo-270761.R2.lean) isolates two remaining formal tasks. A four-block argument controls the characteristic functions, and a fourth-moment estimate rules out unusually large contributions from the tails. [Written proofs of the two hypotheses](mo270761/FourBlocks.md)

## Unlabeled distances in trees · arXiv 1908.05879

A second result covers trees of arbitrary degree. A test on the longest paths guarantees that a given resolving set can be replaced by one of size at most $n-D+1$, where $D$ is the diameter. [Proof using restricted sums](tree1908/OuterLevels.md) · [Polynomial construction](tree1908/outer_levels.py) · [Distinct representatives](tree1908/distinct_sums.py) · [Small-tree comparison](tree1908/check_outer.py)

Can sensors locate a vertex when the distances arrive without sensor IDs? A recursive family of trees with maximum degree three needs at most as many sensors as leaves. It includes every tree of maximum degree at most three in which no two leaves have a common neighbor. [Proof and family](tree1908/LeafBound.md) · [Lean profile induction](tree1908/Profiles.lean) · [Constructor and distance checks](tree1908/leaf_bound.py) · [Independent count](tree1908/count_shapes.py)

## Signed matrix representations · MO 393807

How many row-sparse matrices with entries in $\{-1,0,1\}$ does it take to span all row indicators? Pooling several random walk lengths improves the leading lower-bound coefficient from 0.56725 to 0.57056 in front of $n\log_2 n$. Whether order $n\log n$ suffices remains open. [Argument and attribution](mo393807/LayerMixing.md) · [Lean comparison lemmas](mo393807/LayerMixing.lean) · [Integer certificate](mo393807/verify_entropy.py)

## Arithmetic progressions · OEIS A113459

How many terms of an arithmetic progression can share a prime signature when its start is fixed and squarefree? The two largest prime factors give an upper bound and determine which steps could reach it. The exact maxima from 30 and 42 are six and seven. [Results and a conditional converse](a113459/SquarefreeStarts.md) · [Lean proof of the unconditional bounds and examples](a113459/Strip.lean)

## Tree symmetry · OEIS A080070

An iteration alternates two kinds of tree reflection and adds one vertex per step. Whenever the last root is childless, can we predict when this happens again? Each extra branch along a specific path shortens the deadline by at least two steps. The return cannot fall exactly one step short of the longest possible wait. The original symmetry question remains open. [Return bound](a080070/ReturnCost.md) · [Lean proof](a080070/ReturnCost.lean)

## Cumulative counting · OEIS A055180

Each update appends every distinct number paired with its current count. If many small numbers are still missing after twice as many updates, this limits how quickly the set of numbers could have grown. The proof gives a finite-time estimate and an explicit asymptotic constant. Whether every positive integer appears remains open. [Growth bound and finite checks](a055180/DelayedCoverage.md)

If the set grows fast enough, many labels must wait a long time for another report. A weighted estimate quantifies this link. Separate computations through 100,000 stages found all positive integers up to 10,301,315. [Waiting-time bound](a055180/WaitingTimes.md) · [Lean proof of the finite block estimate](a055180/BlockEstimate.lean) · [Initial runs and simulation](a055180/InitialRuns.md)

## Toroidal grids · OEIS A094087

How many stations cover a wraparound grid if a station reaches its own cell and the four nearest neighbors? For side lengths $m,n$ at least 16 and both congruent to 1 modulo 5, the excess coverage of every cover satisfies $5|D|-mn\ge11(m+n)/20$. The argument uses six possible arrangements of a seven-row band. A weaker bound holds starting at side length 11. [Seven-row proof and verifiers](a094087/SevenRows.md) · [Initial two-direction bound](a094087/TwoDirections.md)

## Erdős 616

Can a 21-uniform hypergraph require five vertices to meet all its edges when every subfamily spanning at most 60 vertices has a common vertex? A finite witness needs at least 20 vertices that belong to multiple edges. More generally, for every integer $d\ge4$, a $(5d+1)$-uniform witness with the $15d$-vertex local condition and transversal number at least $d+1$ needs at least $4d+2$ shared vertices. At uniformity 21, the proof uses forced vertices to reduce the last case to a finite search on the 126 four-subsets of nine points. A short Python replay verifies the exclusion. At exactly $4d+3$ shared vertices, each minimum core also forces a shared vertex outside itself in every edge meeting it in $d+1$ points. [20-vertex bound and replay](erdos616/NineteenVertices.md) · [19-vertex bound](erdos616/EighteenVertices.md) · [General bound](erdos616/SharedVertexBound.md) · [Forced vertices and perfect matching cuts](erdos616/MatchingCut.md) · [17-vertex argument](erdos616/SeventeenVertices.md) · [Symmetry obstruction](erdos616/SharedCore.md)

## Erdős 700

Erdős and Szekeres asked when the minimum of the numbers gcd(n, binomial(n,k)), for 1 < k ≤ n/2, equals n divided by its largest prime-power divisor. The equality holds whenever n is a positive power of a prime b multiplied by a prime whose base-b digits are all ones and whose length is at least two.

The written proof explains the digit-sum argument and its antecedents. Both Lean certificates use the original definitions from the pinned Formal Conjectures project. The general classification is open. [Proof and verification instructions](erdos700/RepunitFamily.md) · [General Lean certificate](erdos700/PrimeRepunitFamily.lean) · [Project problem](https://lefttosolve.com/p/Erdos700.erdos_700.variants.prime_power_divisor)
