# A 21-uniform witness needs at least 20 shared vertices

Let $\mathcal H$ be a finite 21-uniform hypergraph with transversal number at least five. Suppose each nonempty subfamily whose union spans at most 60 vertices has a common vertex. Write $X$ for the set of vertices belonging to two or more edges, and call $A\cap X$ the *core* of an edge $A$.

**Theorem.** Under these assumptions at least 20 vertices are shared. The [preceding bound](EighteenVertices.md) handles up to 18. At 19, a combinatorial argument first forces all 126 representatives around each nine-point core to have ten-point cores. A finite enumeration of four types of vertex sets in $KG(9,4)$ then rules out this last case. The two Python files needed to reproduce the enumeration use the standard library.

## The disjointness graph around a minimum core

The [minimum-pair argument](MatchingCut.md) shows that the minimum intersection of two distinct edges is five and that the minimum core size $s$ satisfies $s\ge9$ and $7s-50\le19$. Thus $s=9$. Fix any edge $A$ with a nine-point core $K$. For every four-subset $T$ of $K$, choose an edge $E_T$ avoiding $T$. Its core is $(K\setminus T)\cup L_T$, where $L_T\subseteq X\setminus K$ and $|L_T|=4+e_T$, $e_T\ge0$.

The graph $G=KG(9,4)$ has the 126 four-subsets of $K$ as vertices, with adjacency given by disjointness. Each vertex has five neighbors. As proved in the [forced-label argument](MatchingCut.md), adjacent $T,U$ have $|L_T\cap L_U|=4$, and the sets $L_U\setminus L_T$ over the five neighbors $U$ of $T$ are pairwise disjoint. Since $|X\setminus K|=10$,

$$e_T+\sum_{U\sim T}e_U\le6,\qquad \sum_T e_T\le126.$$

For $w\in X\setminus K$, let $S_w=\{T:w\in L_T\}$. A vertex outside $S_w$ has at most one neighbor in $S_w$. The centered-indicator inequality gives $|\partial S_w|\ge 2|S_w|(126-|S_w|)/126$, so a proper support has size at most 63. We use both consequences: a vertex with at least two neighbors in $S_w$ belongs to $S_w$, and a support of size at least 64 is universal. The [perfect-matching-cut obstruction](MatchingCut.md) gives at least one universal label at every nine-point core. Each is forced in every edge meeting the anchor in exactly five, since replacing a single representative retains at least 125 occurrences.

Two adjacent vertices cannot have zero excess. Otherwise $A,E_T,E_U$ have nine-point cores with five-point pair intersections and singleton triple intersection. Their cores are $\{x\}\cup P\cup Q$, $\{x\}\cup P\cup R'$, $\{x\}\cup Q\cup R'$ for disjoint four-sets $P,Q,R'$. The two partners of each anchor contain all its forced labels, so each anchor has a forced label in its missing block. This is precisely the configuration excluded by the [four-edge contradiction](SeventeenVertices.md#four-edges-spanning-at-most-60). That argument uses the five-point minimum overlap, the local rule, and a forced label in each of two missing blocks. An edge missing one of these labels must meet the corresponding anchor in at least six. The argument applies with 19 shared vertices.

## A zero forces four universal labels

Suppose $e_R=0$ at a four-subset $R$ of $K$ and put $B=E_R$. Then $B$ has a nine-point core and meets $A$ in five. The argument below applies to any nine-core anchor with a zero for some choice of representatives. Each such anchor has a nine-core partner meeting it in five, so the partner also admits a choice with a zero, with the original edge as its zero representative.

Every forced label of $B$ lies in $R$, because $A$ meets $B$ in five and its shared vertices outside the core of $B$ are exactly $R$. Given a nonempty set $M$ of forced labels of $B$, we have

$$|L_T\cap L_R|\ge4-|T\cap R|+\mathbf1_{T\cap M\ne\varnothing}.$$

For $T\ne R$, the intersection of $E_T$ and $B$ inside $K$ has size $1+|T\cap R|$. The full intersection has size at least five and has size at least six when $T$ contains a forced label of $B$, since $E_T$ avoids $T$. The inequality for $T=R$ follows from $|L_R|=4$.

Take $M$ to be a single forced label. Each point of $R$ belongs to $\binom83=56$ four-subsets of $K$, so the sum of the overlaps is at least $504-224+56=336$. This sum equals $\sum_{w\in L_R}|S_w|$. One universal label would give an upper bound of $126+3\cdot63=315$. Thus every nine-core anchor admitting a zero has at least two universal labels.

Now take two forced labels of $B$ as $M$, and put $P=R\setminus M$. For any $w\in L_R$, the support $S_w$ contains $R$, its disjoint neighbors, and all four-sets whose intersection with $R$ is a single point of $M$. Classify a node by $(i,j)=(|T\cap M|,|T\cap P|)$. These initial types are $(2,2),(0,0),(1,0)$. A node of type $(0,2)$ has two neighbors of type $(1,0)$, and a node of type $(1,2)$ has four neighbors of type $(1,0)$. Once type $(0,2)$ enters the support, a node of type $(2,0)$ enters because it has three neighbors of type $(0,2)$. These counts follow by choosing a four-subset of the five-point complement. All $\binom74+\binom72=56$ nodes meeting $P$ evenly are therefore in $S_w$.

An odd node has one even neighbor and four odd neighbors. The graph induced on odd nodes is bipartite according to which point of $P$ the node contains. Each component has at least four nodes on each side because every node has degree four. If an odd node entered $S_w$, the two-neighbor rule would bring in its entire odd component, giving at least $56+8=64$ nodes. Thus a proper support among the four supports of $L_R$ has exactly 56 nodes.

With two marks, $2\binom83-\binom72=91$ four-sets contain at least one mark. The overlap sum is therefore at least $504-224+91=371$. If there were exactly two universal labels, the sum would be $2\cdot126+2\cdot56=364$. Thus every nine-core anchor admitting a zero has at least three universal labels.

Mark three forced labels of $B$ and denote the remaining point of $R$ by $b$. For each $w\in L_R$, the support contains $R$, its five disjoint neighbors, and the $3\binom53=30$ four-sets meeting $R$ in exactly one marked point. Each of the $3\binom52=30$ four-sets meeting $R$ in $b$ and one marked point has two disjoint neighbors meeting $R$ in one of the other marked points. Each of the $\binom32\cdot5=15$ four-sets meeting $R$ in $b$ and two marked points has four disjoint neighbors meeting $R$ in just the remaining marked point. These 45 additional nodes take $|S_w|$ to at least 81, forcing all four labels of $L_R$ to be universal.

## Four universal labels rule out a zero

For each of the six remaining outside vertices $w$, its support is an independent set in the square of $G$. Adjacent vertices in $S_w$ would share the four universal labels and $w$, exceeding the required overlap of four. Two members of $S_w$ with a common neighbor would force that neighbor into $S_w$, again giving an adjacent pair. Thus any two distinct four-sets in such a support intersect in one or two points, since disjoint pairs are adjacent in $G$ and pairs overlapping in three have a common neighbor.

**Packing bound.** A family of four-sets meeting pairwise in one or two points has size at most 12 on nine points, and at most 10 on eight points. To see this, write $m$ for the family size, $k$ for the number of unordered pairs of members with intersection size two, and $r_i,\lambda_{ij}$ for the point and pair incidences. Double counting gives

$$\sum_i r_i=4m,\qquad \sum_i r_i^2=m(m+3)+2k,\qquad \sum_{i<j}\lambda_{ij}^2=6m+2k,\qquad \sum_{j\ne i}\lambda_{ij}=3r_i.$$

On an $n$-point ground set, let $\mu=6m/\binom n2$ and $x_i=3(r_i-4m/n)/(n-2)$. The array $\lambda_{ij}-\mu-x_i-x_j$ has zero row sums, so it is orthogonal to the arrays $\mu$ and $x_i+x_j$ in the sum over unordered pairs. Those two arrays are orthogonal since $\sum_i x_i=0$. Also $\sum_{i<j}(x_i+x_j)^2=(n-2)\sum_i x_i^2$. Therefore

$$6m+2k\ \ge\ \frac{36m^2}{\binom n2}+\frac9{n-2}\left(m(m+3)+2k-\frac{16m^2}{n}\right).$$

For $n=9$ this gives $k\le15m/4$. It suffices to exclude a family of size $m=13$. Here $k\le48$, but the 36 nonnegative integer pair incidences sum to 78, so their squared sum is at least $30\cdot2^2+6\cdot3^2=174$. This gives $k\ge48$. Equality forces every pair incidence to be at least two, so each $3r_i\ge16$ and $r_i\ge6$. This contradicts $\sum_i r_i=52$. For $n=8$ the inequality gives $k\le 3m(m+7)/14$. Cauchy–Schwarz gives $\sum_i r_i^2\ge2m^2$ and hence $k\ge m(m-3)/2$. At $m=11$ the lower bound is 44 and the upper bound is $297/7<43$. This excludes a family of size 11. [Independent enumeration](intersection_code.py)

The six supports therefore have total size at most $6\cdot12=72$. Every positive vertex belongs to at least one of them, so at least $126-72=54$ vertices have zero excess. The zeros form an intersecting family of four-sets. The Hilton–Milner theorem bounds any such family with empty total intersection by $\binom83-\binom43+1=53$. Consequently all zeros contain some common point $a$. All $\binom84=70$ vertices avoiding $a$ are positive. Restricting the six supports to these eight ground points covers at most $6\cdot10=60$ vertices, a contradiction. [Hilton and Milner, *Some intersection theorems for systems of finite sets* (1967)](https://doi.org/10.1093/qmath/18.1.369)

Thus around every nine-point core and for every choice of representatives, all $e_T\ge1$. Since their sum is at most 126, all $e_T=1$. Each edge meeting a nine-core anchor in five can be chosen as a representative, so each such edge has a ten-point core.

## The saturated case

Every $L_T$ now has five elements among ten outside points. For a fixed $T$, each of its five neighbors contributes a single new point. Those points are distinct, so each missing point appears in exactly one neighbor. On every directed graph edge $T\to U$, exactly one label is present at $U$ and absent at $T$.

For each outside label, take its support $S$. If it is proper, define its entering arcs as those whose source lies outside $S$ and whose target belongs to $S$. There are exactly $126-|S|$ of these arcs, one from each outside vertex. A universal label has none. Different proper supports must have disjoint entering arcs, and together they must cover all $126\cdot5=630$ directed arcs. Even assigning a proper support to two distinct labels is impossible, since they would cover the same arc twice.

The [support enumeration](saturated_supports.py) fixes the directed arc $0123\to4567$ to enter a support. Every ordered pair of disjoint four-sets can be relabeled to this pair. The search assigns vertices inside or outside. An outside vertex with one inside neighbor forces its other neighbors outside. If an outside vertex has just one neighbor that can still be inside, that neighbor is forced inside. An unassigned vertex with two inside neighbors, or with no remaining possible inside neighbor, must be inside. When an outside vertex still needs a neighbor, the search branches over all remaining choices. Otherwise it branches on the two assignments of an undecided vertex. These rules exhaust the assignments satisfying the condition. Ground permutations generated by adjacent transpositions recover all supports from the normalized ones.

| Support size | Supports entered by the fixed arc | Supports on the labeled nine-point ground set |
|---:|---:|---:|
| 32 | 1,128 | 7,560 |
| 45 | 36 | 280 |
| 46 | 960 | 7,560 |
| 56 | 4 | 36 |

Each row is a single orbit under ground permutations. In particular every proper support size is between 32 and 56, so a cover needs seven to nine supports. Requiring that the numbers of entering arcs sum to 630 leaves the four profiles below. For each profile fix a support from the indicated orbit. Among supports of the remaining sizes, keep only those whose entering arcs are disjoint from this fixed set of arcs. Even the union of all their entering arcs together with the anchor's misses the displayed arc. Here a four-digit string denotes the set of its four ground points.

| Required support sizes (with multiplicities) | Fixed support size | A missing directed arc for the representative used in the replay |
|---|---:|---|
| $32^5,46^2$ | 32 | $1234\to0568$ |
| $32^2,45^2,56^4$ | 56 | $1234\to0567$ |
| $46^7,56$ | 56 | $0123\to4568$ |
| $56^9$ | 56 | $1234\to0567$ |

The [arc check](saturated_cover.py) carries out the orbit and overlap checks. Run the following in this directory with Python 3.10 or later.

```sh
python saturated_cover.py
```

The run takes about eleven seconds on the campaign laptop. It enumerates 2,128 normalized supports, checks the entering-arc property on their relabelings, and verifies that each admissible profile leaves an arc uncovered. Thus the required labels cannot exist. This excludes 19 shared vertices; the exact value of $t(21)$ remains open.

OpenAI Codex coordinated the proof, with GPT-6.2 Sol research assistants deriving the packing argument, implementing the support enumeration and checking the mathematical reduction independently. A separate CNF encoding and replay of three ordered unit-propagation certificates gave the same exclusion. [Erdős, Hajnal and Tuza (1991)](https://doi.org/10.1016/0097-3165(91)90074-Q) · [Project desk](https://lefttosolve.com/api/desk/board?problem=Erdos616.erdos_616)
