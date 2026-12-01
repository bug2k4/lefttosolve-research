# A 21-uniform witness needs at least 19 shared vertices

Let a vertex be **shared** if at least two edges contain it. In a finite 21-uniform hypergraph, suppose every nonempty subfamily spanning at most 60 vertices has a common vertex. If the transversal number is at least five, then at least **19** vertices are shared. Whether a witness exists remains open. This strengthens the [general shared-vertex bound](SharedVertexBound.md) by one at uniformity 21.

Around a minimum core, the proof associates an outside label set to each of 126 choices of four points to avoid. Passing between two minimum cores forces four of those labels to occur everywhere. A graph bound shows that the remaining labels cannot accommodate all 126 choices.

## Choosing the 126 edges

Suppose precisely 18 vertices are shared, since smaller cases follow from the general bound. Write $X$ for their set and call the set of shared vertices of an edge its *core*. The [minimum-pair argument](SeventeenVertices.md) applies independently of $|X|$. All pairs meet in at least five, some pair meets in exactly five, and the minimum core size $s$ satisfies $s\ge9$ and $7s-50\le |X|$. Hence $s=9$. Fix any edge $A$ with a nine-point core $K$.

For each four-subset $T$ of $K$ choose an edge $E_T$ avoiding $T$. Its core is $(K\setminus T)\cup L_T$, where $L_T\subseteq X\setminus K$ and $|L_T|=4+e_T$, $e_T\ge0$. Use the graph $G=KG(9,4)$ on the four-subsets, joining disjoint pairs. It has 126 vertices of degree five. For neighbors $T,U$, the minimum-pair argument gives $|L_T\cap L_U|=4$. For each $T$ the five sets $L_U\setminus L_T$ over its neighbors are pairwise disjoint. Since $|X\setminus K|=9$,

$$e_T+\sum_{U\sim T}e_U\le5.$$

For an outside point $w$ let $S_w=\{T:w\in L_T\}$. A vertex outside $S_w$ has at most one neighbor in $S_w$. The [spectral bound](SharedVertexBound.md) gives $|\partial S|\ge2|S|(126-|S|)/126$. Every proper $S_w$ consequently has size at most 63 and boundary at least $|S_w|$. Put $E=\sum_T e_T$ and $u=|\bigcap_T L_T|$. Summing the closed-neighborhood inequality gives $E\le105$. Counting edge boundaries across the nine coordinates gives

$$5E=\sum_w |\partial S_w|\ge504+E-126u.$$

Thus $u\ge1$. Each of these $u$ labels is *forced* in every edge meeting $A$ in exactly five. Indeed, replacing any one representative retains at least 125 occurrences, more than the maximum for a proper support. The same argument applies to every nine-core anchor.

## The zero-excess edges

Two adjacent vertices cannot both have excess zero. Otherwise $A,E_T,E_U$ have nine-point cores with five-point pair intersections and a singleton triple intersection. Their cores have the form $\{x\}\cup P\cup Q,\ \{x\}\cup P\cup R,\ \{x\}\cup Q\cup R$ for disjoint four-sets $P,Q,R$. Each anchor has a forced vertex in its missing block, because both partners meet it in five. The [four-edge contradiction](SeventeenVertices.md#four-edges-spanning-at-most-60) uses just these facts to exhibit four edges with empty intersection spanning at most 60. It applies also with 18 shared points.

Since $E<126$, there is a zero. The five neighbors of any zero are positive and their excesses sum to at most five, so each has excess one. A vertex of excess at least two must have a zero neighbor by its own neighborhood inequality, which is impossible. A vertex of excess one must likewise have a zero neighbor. The zeros are therefore independent and every positive vertex has a zero neighbor. At any zero $R$, the five neighbor labels consist of $L_R$ enlarged in turn by each of the five outside points it lacks.

## Passing between minimum cores forces two labels

Choose any zero $R$ and write $B=E_R$. Every forced outside label of the nine-core anchor $B$ lies in $R$. Indeed, $A$ meets $B$ in five points, so contains all those labels, and its shared vertices outside the core of $B$ are exactly $R$. Choose one such label $q$. For every four-subset $T$ of $K$,

$$|L_T\cap L_R|\ge4-|T\cap R|+\mathbf{1}_{q\in T}.$$

For $T\ne R$, the intersection of $E_T$ and $B$ inside $K$ has size $1+|T\cap R|$. Their total intersection is at least five and is at least six if $q\in T$, since $E_T$ then misses a forced label of $B$. For $T=R$ the inequality holds directly. Each point of $R$ belongs to 56 four-subsets. Summing over $T$ gives at least $504-4\cdot56+56=336$. If only one of the four points of $L_R$ were universal, the sum of their support sizes would be at most $126+3\cdot63=315$. Thus every nine-core anchor has at least two forced labels.

## Two marked points force a third label

Mark two forced points of $B$ in $R$. Denote them by $M$, and write $P=R\setminus M$. For any $w\in L_R$, its support contains $R$, the five four-sets disjoint from $R$, and every four-set meeting $R$ in exactly one marked point. In the last case the overlap inequality gives $|L_T\cap L_R|\ge4$. Each vertex with two neighbors already in the support must also enter it.

Classify a node by $(i,j)=(|T\cap M|,|T\cap P|)$. The initial types include $(0,0),(1,0),(2,2)$. A node of type $(0,2)$ has two neighbors of type $(1,0)$. A node of type $(1,2)$ has four neighbors of type $(1,0)$. Once type $(0,2)$ is included, each node of type $(2,0)$ has three neighbors of that type. These counts follow by omitting one point from the five-point complement of the node. The support now contains every node meeting $P$ evenly, a total of $\binom74+\binom72=56$.

Every odd node has exactly one even neighbor and four odd neighbors. The graph induced on odd nodes is bipartite according to which point of $P$ they contain. Each component has at least four nodes on either side. If one odd node belongs to the support, the two-neighbor rule therefore propagates along odd edges to its entire component. A proper support with 56 even nodes has room for only seven more, so a proper support containing the even nodes consists of exactly those 56 nodes.

Take an edge of the graph from an even node to an odd one. Its even endpoint has all four labels of $L_R$ and at most one extra. Its odd endpoint has none of the nonuniversal labels of $L_R$. The overlap of the two label sets equals four, hence $4\le u+1$. Every nine-core anchor thus has at least three forced labels.

## Three marked points force a fourth label

Number the points of $R$ so that $0,1,2$ mark three forced labels of $B$ and $3$ is the remaining point.

Whenever $T$ meets $R$ in just one of these three points, $E_T$ misses a forced label of $B$. It must meet $B$ in at least six. Their overlap inside $K$ is two, so $L_T$ contains all four points of $L_R$. Disjoint neighbors of $R$ also contain $L_R$. For every $w\in L_R$, its support thus contains $R$, the five disjoint neighbors, and $3\binom53=30$ further vertices.

A vertex with two neighbors already in $S_w$ must itself belong to $S_w$. This adds at least 45 vertices in one step. The $3\binom52=30$ whose intersection with $R$ is $\{3,a\}$, $a\in\{0,1,2\}$, have two disjoint neighbors meeting $R$ in one of the other marked points. The $\binom32\cdot5=15$ whose intersection with $R$ is $\{3,a,b\}$ have a complementary marked point, and at least two disjoint neighbors containing that point alone from $R$. Consequently $|S_w|\ge81>63$. All four points of $L_R$ are universal.

## Four universal points are impossible

Each positive vertex now carries the four universal labels and one of the five remaining colors. Vertices of a fixed color cannot be adjacent, because their labels would overlap in five. They cannot share a neighbor either. If it lacks that color, two of its neighbors contribute the same outside increment. If it has the color, there is an adjacent pair of that color. Each color class is therefore an independent set in the square of $G$.

For clarity, the adjacency matrix $M$ of $G$ has eigenvalues among $5,-4,3,-2,1$ by the [subset-indicator calculation](SharedVertexBound.md). Distinct four-sets have a common neighbor exactly when they overlap in three, and then the common neighbor is unique. Hence the square graph has adjacency $M^2+M-5I$, degree 25 and least eigenvalue at least $-3$. In a $k$-regular graph on $n$ vertices with least eigenvalue at least $-b$, an independent set has size at most $nb/(k+b)$, by the Rayleigh inequality for its centered indicator. Each color has at most $\lfloor126\cdot3/28\rfloor=13$ vertices. The zeros are independent in $G$, so they number at most $126\cdot4/9=56$. These six classes accommodate at most $5\cdot13+56=121$ vertices, contradicting 126.

This proves the claimed lower bound. OpenAI Codex derived the argument with GPT-6.2 Sol research assistants contributing the parity argument, spectral obstruction and independent proof review. The earlier minimum-pair and disjointness-graph arguments are credited in the [17-point proof](SeventeenVertices.md). [Erdős, Hajnal and Tuza (1991)](https://doi.org/10.1016/0097-3165(91)90074-Q) · [Project desk](https://lefttosolve.com/api/desk/board?problem=Erdos616.erdos_616)
