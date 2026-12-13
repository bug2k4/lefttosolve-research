# A diameter bound from the two outer levels of a tree

For a finite tree $T$ of order $n$ and diameter $D$, [Hafidh et al., Conjecture 2](https://arxiv.org/pdf/1908.05879#page=7) predict that if some set of sensors resolves all vertices by their **unlabeled** distance multisets, then a set of size at most $n-D+1$ does so.

**Theorem.** For $D\ge4$, the conjectured bound holds for every tree passing the test below. The test only uses the paths reaching the outermost level. Degrees and depths in the shorter side branches need no further restrictions. Given any resolving set, the proof constructs one within the bound in polynomial time.

The test is sufficient. The [full question](https://lefttosolve.com/p/arxiv-1908.05879) remains open.

## A test on the longest paths

Put $R=\lfloor D/2\rfloor$. For even $D$ root the tree at the center. For odd $D$ cut the central edge and root each half at its center. In either case depth runs from $0$ to $R$. Work separately at each root.

Keep the paths reaching depth $R$, called the core. Call the vertices at depth $R$ tips and their parents buds. If a bud has three or more tips there is no resolving set, since two such leaves would have the same membership bit and identical distances to every other vertex. In the rest assume one or two tips per bud.

Compute two integers for each core vertex other than the tips. The weight $w$ counts descendant buds including the vertex itself if appropriate. The capacity $d$ will guarantee at least $d+1$ possible mark counts at depth $R-1$.

1. Give each bud $w=d=1$.
2. At each higher core vertex sum the child weights. Partition its core children into groups of equal weight.
3. In a group of $m$ children sort their capacities $d_1\le\cdots\le d_m$. Set $r_m=d_m$ and $r_i=\min(d_i,r_{i+1}-1)$ backwards. If $r_1<0$ the test fails. Otherwise the group contributes
   $$ g=\sum_i r_i-\binom m2 . $$
4. The vertex capacity is the sum of these contributions. The tree passes if every group succeeds.

For example, the test passes if the only repeated child weights are pairs of ones. A weight-one branch always has capacity one, and its pair contributes zero. This includes the unique-diameter case and allows arbitrarily many tips and unbounded degrees. For an explicit family take branches at one center with weights $1,2,\ldots,k$. In a weight-$j$ branch with $j>1$ split into weights $1,j-1$ and continue recursively. Give weight-one branches enough unary extensions to put all buds at the same depth. Each bud can have one or two tips.

## What must be preserved

Fix a resolving set $W$. At each core vertex $v$ above the buds consider the forest of all its off-core children and their descendants. Keep the marks of $W$ there. If that nonempty forest is entirely marked, clear all its child roots, meaning the neighbors of $v$ in that forest. This saves at least one mark per nonempty forest relative to marking all its vertices.

The retained marks still separate vertices of that forest at equal distance $k$ from $v$. All marks outside the forest give identical contributions for such a pair. When we clear the child roots, the removed multiset consists of one $k-1$ and the remaining entries $k+1$ for each vertex. Thus every necessary distinction inside that forest survives.

Mark exactly one tip per bud. Leave higher core vertices clear for now. Only the bud membership bits are still to be chosen. For each core child $u$ let $B_u$ count all marked descendants at depth $R-1$, including the bud itself when $u$ is a bud. The fixed forest contributions at that depth are included even when their attachment is much higher.

It suffices to have distinct $B_u$ within each equal-weight group. Indeed, consider vertices of equal depth in one rooted tree and their first split at a common ancestor $v$. Marks outside their two directions give identical distances. If both directions belong to the same off-core forest, we have already dealt with them. Otherwise count distances in the two largest possible bins via $v$. For a test vertex at distance $t$ from $v$ these bins are $t+R-\operatorname{depth}(v)$ and one less. Marks on its own side save at least two edges. Thus the bins read off the opposite direction's two outer counts. A core child has counts $(w_u,B_u)$, whereas a shorter child has first count zero. At a bud, the two tips are distinguished by membership. This is the two-level argument also used in [LeafBound.md](LeafBound.md).

## Why the capacities work

A bud offers counts zero and one. At a higher vertex each child offers a set of at least $d_i+1$ different counts. The children can be configured independently. We need the number of sums obtainable by choosing distinct counts in each group.

Here is the integer form of the restricted-sum argument of [Alon, Nathanson and Ruzsa](https://www.sciencedirect.com/science/article/pii/S0022314X96900293). Restrict child $i$ to a set $S_i$ of $r_i+1$ attainable counts. With $V(X)=\prod_{i<j}(X_j-X_i)$, the coefficient of $\prod_i X_i^{r_i}$ in

$$
 V(X)\left(\sum_i X_i\right)^g
$$

is $g!\prod_{i<j}(r_j-r_i)/\prod_i r_i!$, which is nonzero. Expand the Vandermonde determinant and use the multinomial theorem. After factoring out $g!/\prod_i r_i!$ the remaining determinant has entries given by falling factorials of $r_i$ of orders $0,\ldots,m-1$. These are monic polynomials of successive degrees, giving the stated product.

If there were at most $g$ distinct sums from tuples with distinct entries, replace the power by a monic polynomial of degree $g$ in the sum vanishing on those values. The top coefficient is unchanged, yet the product vanishes on the whole grid. This contradicts interpolation. Specifically, for any polynomial of total degree at most $\sum_i r_i$, the top coefficient above is the sum of its grid values weighted by

$$
 \prod_i \left(\prod_{y\in S_i,\ y\ne x_i}(x_i-y)\right)^{-1}.
$$

Apply univariate Lagrange interpolation to each monomial. Every other monomial has some exponent below $r_i$ and contributes zero.

Thus at least $g+1$ sums occur. Across groups the counts add without restrictions. Two nonempty finite integer sets of sizes $a,b$ have at least $a+b-1$ pairwise sums by following an increasing path along their sorted lists. The vertex's own forest adds a fixed offset. This proves the claimed capacity induction.

**Sharpness for arbitrary offsets.** In the abstract counting problem allow arbitrary nonnegative integer offsets at internal vertices. Then the guarantee is exact. Starting with the interval $[0,1]$ at a bud, translate child intervals of sizes $d_i+1$ to a common left endpoint within each group. This is possible by adding offsets at the child roots. At a group of buds the intervals already coincide. Subtract the common endpoint. Sorted distinct choices $s_1<\cdots<s_m$ satisfy $s_i\le d_i$, since the first $i$ lists end at or below $d_i$. Thus $i-1\le s_i\le r_i$. A failure precludes any selection. Otherwise the sums lie in an interval of exactly $g+1$ integers, filled by the lower bound. Sums of intervals remain intervals. This sharpness statement concerns the counting test alone. In an actual tree the offsets may be constrained.

## The sensor budget

Under each root we may arrange that at least one bud is unmarked. If they were all marked, clear all of them. Each $B_u$ drops by exactly $w_u$, preserving every comparison of children with the same weight.

Two marked tips span a diameter, one on either side. The greatest marked distance of a vertex is its depth plus $R$ in the even case or $R+1$ in the odd case. This separates different depths. In the odd case ensure the total number of marks is odd by adding a center if necessary. Such a mark affects all equal-depth vertices in one half equally. Equal-depth vertices in opposite halves have odd distance apart, hence their distances to each mark have opposite parities. The sums have opposite parities too.

We need at least $D-1$ omissions. Before the possible parity adjustment a diameter already has $D-3$ omitted core vertices of depths at most $R-2$. There is one further omitted bud per root. Thus in either case one more omission suffices. Any one of the following supplies it.

* A second tip at a bud.
* A nonempty off-core forest.
* A core vertex at depth at most $R-2$ outside the chosen diameter.

If none occurs, all interior core vertices lie on the diameter and every bud has one tip. In the even case $R=2$ the test allows only two buds at the center, giving a path. Otherwise there are two ends of the interior path, each carrying one or two bud-tip pairs. There cannot be three such pairs at either end because their capacities are all one. For a path take one endpoint. Otherwise select one tip at each end and just one of the selected tips' parents. An unselected pair at either end is separated from the selected pair by the outer count. At a single center the two sides differ at the penultimate level. At two centers the total is odd. The unselected pair gives at least two vertices outside a diameter between selected tips, so three marks fit.

**Finiteness corollary.** For a passing tree with one or two tips per bud, a resolving set exists exactly when each off-core forest admits a marking distinguishing its vertices at each common attachment depth. Necessity follows by restriction. For sufficiency, start with these local markings instead of restricting a global set. All subsequent arguments are unchanged. This corollary does not provide an efficient way to find the initial forest markings.

## Construction and checks

[outer_levels.py](outer_levels.py) provides `analyze(n, edges)`, `construct(n, edges, W)` and `verify(n, edges, sensors)` on vertices $0,\ldots,n-1$. It uses [leaf_bound.py](leaf_bound.py) for elementary tree operations. It checks the input $W$ and the output independently by actual distance multisets. It does not seek the initial resolving set. Setting `max_assignments` to an integer selects a bounded exhaustive alternative for comparison.

For the default polynomial algorithm, store one witness per retained count. For a group use the same sets $S_i$ as in the proof. [distinct_sums.py](distinct_sums.py) forms the determinant of the matrix whose row $i$, column $j$ starting at zero, is

$$
 \sum_{x\in S_i}\frac{x^j z^x}{\prod_{y\in S_i,\ y\ne x}(x-y)}.
$$

By multilinearity the coefficient at $z^k$ is the sum of the interpolation weights times the Vandermonde over tuples of total $k$. At least $g+1$ coefficients are nonzero by exactly the argument above, using a monic polynomial vanishing on the support. Work modulo a prime greater than $1+\sum_i\max S_i$. This keeps the factorials and differences invertible. The determinant degree is less than the multiplicative group size, so summing evaluations against $-z^{-k}$ over nonzero field elements extracts the coefficient. For each target coefficient fix one row at a time to a single summand preserving a nonzero coefficient, possible by linearity. The final tuple must have distinct entries and the desired sum. Small groups of size one or two can be enumerated directly. The disjoint subtrees give degree at most $n$ and a prime of size $O(n)$ suffices. The construction uses polynomially many field operations, and only polynomially many candidates for the exceptional three-mark case.

Run `python -IB check_outer.py` in this directory with Python 3.11 or later. [The replay](check_outer.py) covers both constructions for all 5,104 resolving input subsets over 46 passing unlabeled trees of order at most nine with $D\ge4$. For an example outside the test, subdivide all three edges of a three-leaf star once. The three buds cannot take distinct bits. Marking two tips and just one of their parents nevertheless resolves it.

This builds on the [project desk](https://lefttosolve.com/api/desk/board?problem=arxiv-1908.05879) arguments for unique diameters, tripods, parity and cancellation, particularly 537515, 674073, 676751 and 977407. The reduction to restricted sums and the test for arbitrary branching are paper arguments with executable checks. No full Lean proof or priority claim. Prepared for bug2k4 with OpenAI Codex using GPT-6.3 Astra, with GPT-6.2 Sol checking the geometric and budget argument and GPT-6.1 Terra implementing the initial exhaustive constructor and tests.
