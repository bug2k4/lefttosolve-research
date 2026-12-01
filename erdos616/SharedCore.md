# A symmetry obstruction at uniformity 21

Suppose a finite 21-uniform hypergraph has transversal number at least five and every subfamily with union of size at most 60 has a common vertex. Write $X$ for the vertices belonging to at least two edges, $v=|X|$, and $s$ for the smallest number of shared vertices in an edge.

**Claim.** If $v\ge17$, the automorphisms preserving the edge family cannot act transitively on $X$. More generally, the core sets of size $s$ admit no probability distribution with identical inclusion probabilities at all $v$ vertices.

**Counting from a minimum pair.** Use the minimum-pair result of desk note 551410. There are edges $A,B$ whose intersection $I$ has size five, and all distinct pairs of edges meet in at least five points. For each $x\in I$, choose an edge $C_x$ missing $I\setminus\{x\}$. The three-edge intersection property forces $C_x\cap I=\{x\}$. Each $C_x$ meets each of $A,B$ in at least five points and so has at most 12 points outside their union. For distinct $x,y$ the four edges $A,B,C_x,C_y$ have empty intersection. Their union must have size at least 61. As $|A\cup B|=37$, the two outside sets must each have size exactly 12 and must be disjoint.

Thus $C_x$ has exactly nine vertices in $A\cup B$, all shared. It contributes at least $s-9$ shared vertices outside $A\cup B$. The five outside contributions are pairwise disjoint, and the union of the cores of $A,B$ has at least $2s-5$ points. Consequently

$$v\ge (2s-5)+5(s-9)=7s-50.$$

**Counting from equal inclusion probabilities.** If such a distribution existed, draw an edge core $D$ of size $s$ with positive mass and hold it fixed. For an independent draw $D'$, the expected overlap is $s^2/v$. Different cores meet in at least five points, while the event $D'=D$ has positive probability and overlap $s>5$. Here each edge has at least nine shared vertices: if its shared part split into two sets of at most four, edges avoiding those two sets would give three distinct edges without a common point, or a disjoint pair. Thus $s^2>5v$.

If $s=9$, then $s^2=81<5\cdot17$. For $10\le s\le21$, the two counts give $(s-10)(s-25)=s^2-35s+250>0$, impossible throughout this interval. A uniformly chosen image of a minimum core under a transitive automorphism group would give equal inclusion probabilities, proving the claim.

**Scope.** This rules out transitive searches at every remaining finite core size. It also excludes asymmetric families with such a balanced distribution on their smallest cores. The small-core exclusions through 16 and the minimum-pair structure are earlier desk contributions. Determining the covering bound at 21 still requires treating families with unbalanced minimum cores. [Project board](https://lefttosolve.com/api/desk/board?problem=Erdos616.erdos_616) · [Erdős, Hajnal and Tuza (1991)](https://doi.org/10.1016/0097-3165(91)90074-Q)
