# Perfect matching cuts and forced vertices in Erdős problem 616

A matching cut is a partition into two nonempty parts whose crossing edges form a matching. A **perfect matching cut** requires exactly one crossing edge incident to every vertex.

**Theorem.** For an odd prime $p\ge5$ and $d=p-1$, the odd graph $KG(2d+1,d)$ has no perfect matching cut. The proof below uses only pair incidence and divisibility. A theorem of Vorob’ev on Johnson graphs gives the conclusion for all integers $d\ge4$, as shown below.

## The pair-incidence proof

Let $K$ be a $(2d+1)$-set and let $A$ be the adjacency matrix on its $d$-subsets, with adjacency given by disjointness. There are $N=\binom{2d+1}{d}$ vertices, each of degree $d+1$. If a perfect matching cut exists, its sign vector $f$, taking the values $1$ and $-1$ on the two parts, satisfies $Af=(d-1)f$.

For $0\le i\le d$, let $V_i$ be the real span of all functions $g_R(T)=\mathbf1_{\{R\subseteq T\}}$ with $|R|\le i$, and set $V_{-1}=0$. For $|R|=i$, inclusion-exclusion gives

$$
Ag_R=(d+1-i)\mathbf1_{\{R\cap T=\varnothing\}}
=(d+1-i)\sum_{S\subseteq R}(-1)^{|S|}g_S.
$$

Thus $V_i$ is invariant, and $A$ acts on $V_i/V_{i-1}$ by multiplication by $(-1)^i(d+1-i)$. Because $A$ is symmetric, it acts by the same scalar on $V_i\cap V_{i-1}^{\perp}$. These spaces give an orthogonal decomposition since $V_d$ is the full function space. The eigenvalue $d-1$ occurs only at $i=2$, so $f\in V_2\cap V_1^\perp$. This calculation also bounds every eigenvalue on the orthogonal complement of the constants by $d-1$ from above.

Let $B$ have rows indexed by $d$-sets and columns indexed by pairs $P\subset K$, with $B_{T,P}=g_P(T)$. Its columns span $V_2$, since the columns containing a given $a\in K$ sum to $(d-1)g_{\{a\}}$, and the sum of all columns is the constant $\binom d2$. Set $z=B^{\mathsf T}f$, which is integral. For each $a\in K$, the row sum $\sum_{P\ni a} z_P$ is zero by $f\perp g_{\{a\}}$. Also $\sum_P z_P=0$.

The entries of $B^{\mathsf T}B$ for two pairs that coincide, meet in one point, or are disjoint are respectively

$$
D=\binom{2d-1}{d-2},\qquad
H=\binom{2d-2}{d-3},\qquad
F=\binom{2d-3}{d-4}.
$$

For a fixed pair $P$, the sum of $z_Q$ over pairs $Q$ sharing exactly one point with $P$ is $-2z_P$, and the sum over disjoint pairs is $z_P$. It follows that $B^{\mathsf T}Bz=\lambda z$, with $\lambda=D-2H+F=\binom{2d-3}{d-2}$ by Pascal’s identity. Therefore $Bz-\lambda f$ is in the image of $B$ and is orthogonal to that image by $B^{\mathsf T}(Bz-\lambda f)=0$. Hence $Bz=\lambda f$, and

$$
\sum_P z_P^2=f^{\mathsf T}Bz=\lambda N.
$$

For $d=p-1$, the factorial expression for $\lambda=\binom{2p-5}{p-3}$ has numerator factorial containing exactly one factor of $p$ and denominator factorials containing none. Also $N=\binom{2p-1}{p-1}$ is $1\bmod p$, by writing it as $\prod_{j=1}^{p-1}(p+j)/j$. It follows from $Bz=\lambda f$ that the sum of $z_P$ over pairs in any $d$-set vanishes modulo $p$.

Fix distinct $i,j\in K$. Compare the sums for $S\cup\{i\}$ and $S\cup\{j\}$, where $S$ is any $(d-1)$-subset of $K\setminus\{i,j\}$. Then $\sum_{a\in S}(z_{\{i,a\}}-z_{\{j,a\}})=0\bmod p$. Exchanging one element of $S$ shows that the summands for every $a\notin\{i,j\}$ are equal modulo $p$. Their common value is zero since $d-1=p-2$ is invertible modulo $p$. Thus the values on all pairs through any fixed point agree, and symmetry gives a common value on every pair. Since $\binom d2=(p-1)(p-2)/2\equiv1\bmod p$, the vanishing sum in any $d$-set forces this common value to be zero. This makes $\sum_P z_P^2$ divisible by $p^2$, whereas $\lambda N$ is divisible by $p$ exactly once, a contradiction.

## Relation to Johnson graph partitions

Put $J=A(J(2d+1,d))$, where Johnson adjacency means that two distinct $d$-sets share $d-1$ points. Their number of common Kneser neighbors is one if they are Johnson neighbors and zero otherwise, by counting $d$-sets in the complement of their union. The diagonal entries of $A^2$ are $d+1$. Thus $A^2=(d+1)I+J$.

A perfect matching cut would give the Johnson sign eigenvalue $(d-1)^2-(d+1)=(d-2)(d-1)-2$, the second nontrivial Johnson eigenvalue in the indexing $\lambda_0,\lambda_1,\lambda_2,\ldots$. Since the Johnson degree is $d(d+1)$, each vertex would have exactly $2d$ Johnson neighbors of the opposite color and $d(d-1)$ of the same color. The quotient matrix for $J(9,4)$ is therefore $\left(\begin{smallmatrix}12&8\\8&12\end{smallmatrix}\right)$. Vorob’ev’s Theorem 2 excludes these partitions of $J(2d+1,d)$ for every $d\ge4$. [Vorob’ev, *Equitable 2-partitions of Johnson graphs with the second eigenvalue*](https://arxiv.org/abs/2003.10956)

## The case of exactly $4d+3$ shared vertices

Let $d\ge4$, and suppose a finite $(5d+1)$-uniform hypergraph has transversal number at least $d+1$. Suppose every nonempty edge subfamily spanning at most $15d$ vertices has a common vertex. Write $X$ for the vertices lying in at least two edges and assume $|X|=4d+3$. Call $E\cap X$ the core of $E$. Then for **every** edge with a $(2d+1)$-point core $K$, some point outside $K$ belongs to every edge meeting it in exactly $d+1$ vertices. The divisibility proof gives this consequence for $d=p-1$, and Vorob’ev’s theorem gives it for all $d\ge4$.

Write $r=5d+1$. All pairs intersect since $2r\le15d$, and all triples intersect since an empty-intersection triple with intersecting pairs spans at most $3r-3=15d$. Thus pair intersections are transversals, so their minimum size $m$ is at least $d+1$. Given a minimum pair $A_0,B_0$, cover $I=A_0\cap B_0$ by $\lceil m/d\rceil$ $d$-sets and choose an edge avoiding each one. Every chosen edge has at least $2m-(m-d)=m+d$ points in $A_0\cup B_0$. This gives $m\le4d+1$ and an empty-intersection family of span at most $2r-m+\lceil m/d\rceil(r-m-d)$. For $m\ge d+2$, this expression decreases within each of the ceiling classes $2,3,4,5$. The respective initial values are $15d-2,14d+1,11d+1,6d+1$, all at most $15d$. Hence $m=d+1$.

For any pair meeting in a $(d+1)$-set $I$, choose an edge $C_x$ avoiding $I\setminus\{x\}$ for each $x\in I$. Each $C_x$ meets $I$ exactly at $x$ by triple intersection. It has at most $3d$ vertices outside the pair union, since it meets each edge of the pair in at least $d+1$ points. The pair union has size $9d+1$, and adding any $C_x,C_y$ with $x\ne y$ gives an empty intersection and hence a span of at least $15d+1$. Both outside sets must therefore have size $3d$ and be disjoint, and each $C_x$ meets each edge of the pair in exactly $d+1$ points.

The minimum core size $s$ is at least $2d+1$. Every core contains a pair intersection and hence has at least $d+1$ points. If a core had at most $2d$ points, it would split into two nonempty sets of size at most $d$. Choosing an edge avoiding each gives either a disjoint pair or an empty-intersection triple with the original edge. The two edges of a minimum pair have at least $2s-(d+1)$ shared vertices in their union, and their $d+1$ companions $C_x$ each add at least $s-(2d+1)$ shared vertices disjointly. This yields $|X|\ge(d+3)s-2(d+1)^2$, which would be at least $4d+4$ for $s\ge2d+2$. Thus $s=2d+1$. [Related shared-vertex bound](SharedVertexBound.md) · [Erdős, Hajnal and Tuza, *Local constraints ensuring small representing sets*](https://doi.org/10.1016/0097-3165(91)90074-Q)

Fix an edge with a $(2d+1)$-point core $K$. For every $d$-set $T\subset K$, choose an edge $E_T$ avoiding $T$. The minimum pair size forces the core of $E_T$ to be $(K\setminus T)\cup L_T$, where $L_T\subset X\setminus K$ has size $d+e_T$ with $e_T\ge0$. The $d+1$ neighbors $U$ of $T$ in $KG(2d+1,d)$ give companions to the pair formed by the original edge and $E_T$, one for each singleton of $K\setminus T$. By the preceding equality argument, adjacent $T,U$ have $|L_T\cap L_U|=d$, and for fixed $T$ the sets $L_U\setminus L_T$ over its neighbors $U$ are pairwise disjoint. Since $|X\setminus K|=2d+2$, this implies

$$
e_T+\sum_{U\sim T}e_U\le d+2,\qquad
E:=\sum_T e_T\le N.
$$

For $w\in X\setminus K$, put $S_w=\{T:w\in L_T\}$. Every vertex outside $S_w$ has at most one neighbor in $S_w$, so $|\partial S_w|\le N-|S_w|$, where $\partial S_w$ counts the crossing edges once. The eigenvalue bound on centered functions gives $|\partial S|\ge2|S|(N-|S|)/N$ for any $S$, by applying the Laplacian quadratic form to $\mathbf1_S-|S|/N$. Thus every proper $S_w$ has size at most $N/2$.

Suppose all $S_w$ are proper. Their total size is $dN+E$, while their total boundary is $(d+1)E$, since each graph edge $TU$ contributes $|L_T\mathbin{\triangle}L_U|=e_T+e_U$. The lower boundary bound gives $|\partial S_w|\ge |S_w|$ for each proper support. Hence $(d+1)E\ge dN+E$, forcing $E=N$. The total size is now $(d+1)N$ over $2d+2$ supports of size at most $N/2$, so all have size $N/2$.

For any of these supports $S$ its boundary has size exactly $N/2$ by the upper and lower bounds. Equality in the Laplacian bound gives $A(\mathbf1_S-\tfrac12)=(d-1)(\mathbf1_S-\tfrac12)$, so the sign vector has exactly one opposite-sign neighbor at every vertex, on both sides. The boundary is a perfect matching cut, which is impossible by the graph result.

Therefore some $S_w$ is the whole graph. Replacing a single representative retains at least $N-1>N/2$ occurrences of $w$, and the same size bound then makes its new support the whole graph. Any edge meeting the fixed edge in exactly $d+1$ points can replace the representative indexed by the complement of that intersection in $K$. This proves the claimed forced-vertex property. The argument excludes families of representatives with zero universally present outside vertices at $v=4d+3$.

OpenAI Codex and GPT-6.2 Sol developed the pair-incidence argument and checked its application to the local transversal problem. The all-degree graph conclusion follows from the cited Johnson graph theorem.
