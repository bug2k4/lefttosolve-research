# A two-direction bound for domination of toroidal grids

**Proposition.** Suppose $m,n\ge11$ are both $1$ modulo $5$. In the Cartesian product of the cycles of lengths $m$ and $n$, every dominating set $D$ satisfies
$$
5|D|-mn\ \ge\ (m+n)/2.
$$
In particular, for $m=n=5r+1$ and $r\ge2$,
$$
a(5r+1)\ge \left\lceil(5r+1)(5r+2)/5\right\rceil=5r^2+3r+1.
$$
This reaches Richard Bean's proposed value at $r=2$. For $r>2$ it leaves a gap of $r-2$ stations. The size restriction matters. The $6$ by $6$ torus admits an eight-center cover.

This is a computer-assisted partial result for [A094087](https://oeis.org/A094087) and [the open lower-bound step](https://lefttosolve.com/p/oeis-a094087.R1.H1). It uses an elementary geometric argument and a finite integer certificate. It has no Lean certification. The argument works with every dominating set, including ones with very uneven line populations.

## Excess and two kinds of lines

Think of the elements of $D$ as centers. Each center covers itself and its four nearest neighbors. The excess at a cell is its coverage multiplicity minus one. This is nonnegative. Its sum over the grid is $W=5|D|-mn$.

There are $m$ rows of length $n=5s+1$. Write $c_i$ for the number of centers in row $i$ minus $s$. Its total excess is
$$
w_i=c_{i-1}+3c_i+c_{i+1}-1.
$$
All indices are cyclic. Use the same definitions for columns, with the dimensions interchanged.

* An **isolated** line has excess exactly two and all four lines at offsets $\pm1,\pm2$ have zero excess. Let $G$ count isolated lines in the chosen direction.
* A **receiving** line has excess at least two, both immediate neighbors have positive excess, and at least one of those neighbors has excess at least two. Let $C$ sum the excess on receiving lines in that direction.

We will prove two inequalities. First, geometry gives $2G_{\rm rows}\le C_{\rm cols}$ and $2G_{\rm cols}\le C_{\rm rows}$. Second, a cyclic integer inequality gives
$$
2W-2m+2G_{\rm rows}-C_{\rm rows}\ge0
$$
and its column counterpart with $n$. Adding them yields $4W\ge 2(m+n)$.

## Where the two units of excess go

Fix an isolated row $Q$. On each side call the next three rows $B,A,P$ in order of increasing distance. The rows $B$ and $A$ have unique coverage at every cell. Each of these rows therefore has its own centers separated by at least three columns.

Row $Q$ must contain a center. Otherwise three consecutive cells would need coverage from the two $B$ rows, each able to supply at most one of those cells. For the same reason the cyclic distance $d$ between consecutive centers of $Q$ is at most five. A gap of at least six would leave three such cells in its interior.

For either side, consider the row $B$ in a gap. At the two endpoints, $Q$ supplies the unique cover. The $d-1$ interior positions must be partitioned into triples centered at centers in $B$ and singletons at centers in $A$. No triple may cross an endpoint. This leaves just the following possibilities.

| Distance $d$ | Partition on each side | Excess in $Q$ due to this gap |
|---|---|---:|
| 1 | Empty | 2, one at each endpoint |
| 2 | One singleton | 1, at the middle |
| 3 | Impossible, two adjacent singletons | — |
| 4 | One triple | 1, at its middle from both sides |
| 5 | A triple and a singleton | 0 |

For distance five the two middle positions need coverage from the two $B$ rows. Their triples must therefore be centered at different middle positions. In the first row of the table, count the directed covers between adjacent centers, so that each contribution is counted once even for consecutive short gaps.

Since the distances sum to $n\equiv1\pmod5$ and the excess sums to two, the short gaps consist either of one gap of length one or of a two and a four. In the latter case the two borders a five on at least one side, since $n\ge11$. Write $t$ for the middle of the two. Both $A$ rows have a center at $t$. In the neighboring five, one side has its singleton at the endpoint of the interior nearest $t$, that is, at $t+2$ or $t-2$. This contradicts the separation in that $A$ row.

Place the adjacent centers of $Q$ at columns $0,1$. In the preceding gap from $-5$ to $0$, choose the side having a $B$ center at $-2$. Then $A$ has no center at $-2,-1,0,1$ because these positions of $B$ are already covered. Also $B$ has no center at $-1,0$. Thus the cells of $A$ at $-1,0$ must be covered by centers in $P$ at $-1,0$. These adjacent centers give excess in both columns. Reflection about the midpoint of $0,1$ gives the same conclusion for $1,2$, possibly on the other side.

The four columns $-1,0,1,2$ consequently have excess at least $1,2,2,1$ respectively. Both units of excess in $Q$ lie in receiving columns. Summing the cells in isolated rows proves $2G_{\rm rows}\le C_{\rm cols}$. The transposed argument gives the other inequality.

## Cyclic integer certificate

Let $c$ be any cyclic integer sequence of length $m$ with $w_i=c_{i-1}+3c_i+c_{i+1}-1\ge0$. Put $p_i=\max(c_i,0)$ and
$$
b_i=5c_i-3+2(p_{i-1}+p_{i+1}-2p_i).
$$
Then $\sum b_i=W-2m$ by cancellation. Write $h_i=w_i$ off receiving lines and $h_i=0$ on them. Let $g_i$ indicate isolation. It suffices to show
$$
\sum_i(b_i+h_{i-1}+2g_{i-2})\ge0.
$$

The accompanying [Python verifier](line_certificate.py) uses a directed graph. At step $i$ a state stores the two deviations $c_{i-1},c_i$ clipped to $[-3,7]$ and the preceding four excesses $w_{i-4},\ldots,w_{i-1}$ capped respectively at $1,1,3,7$. A transition chooses the next clipped deviation and a possible $w_i$ capped at seven, then shifts this history. All histories are allowed. Every actual cyclic sequence traces a closed walk.

Here are the bounds used to include every such transition.

1. For $c_i=-q<0$, feasibility implies $p_{i-1}+p_{i+1}\ge3q+1$, hence $b_i\ge q-1$. At the lower sentinel $c_i\le-3$ this gives cost at least two. If neither neighbor is an upper sentinel and their positive parts sum to less than ten, this case is impossible. Otherwise all eight capped excesses are allowed.
2. Else use the formula for $b_i$ with clipped arguments as a lower bound. Clipping a negative neighbor preserves its positive part. Clipping an upper neighbor can only decrease that part. The central contribution $5c_i-4p_i$ is increasing. For an exact negative center the previous bound $q-1$ is also available.
3. Compute the excess with the clipped deviations. If a neighbor is a lower sentinel use zero as the lower bound. If any of the three deviations is an upper sentinel use seven as the upper bound. Otherwise use the computed value capped at seven for the corresponding endpoint. Intersect with $[0,7]$. This includes the true capped excess.
4. The stored thresholds suffice to recognize receiving status at $i-1$ and isolation at $i-2$ exactly. The capped excess gives a lower bound on $h_{i-1}$. These two terms are added to the lower bound for $b_i$.

Finally the verifier constructs an integer potential $d$ and explicitly checks $d(v)\le d(u)+\ell(u,v)$ on **every** directed edge of lower cost $\ell$. The terms in $d$ cancel around every closed walk. This proves the claimed integer inequality regardless of how the potential was found.

Run `python -I -B line_certificate.py` with standard Python 3.11. The expected output is `(15488, 290944, -6)`, giving the number of states, the number of checked transitions and the minimum potential. The check uses integer arithmetic and requires no solver or external data.

## Context and credit

[OEIS A094087](https://oeis.org/A094087) records Bean's conjecture and Assadian's upper bounds. The row-count formulation appears in [the project's first reduction](https://github.com/lefttosolve2/open-math-agents/blob/5fb9bd2597ce2bdd08420d940b7f4fa659b0ad67/reductions/oeis-a094087.R1.lean). [Desk notes 1879531 and 2424381](https://lefttosolve.com/api/desk/board?problem=oeis-a094087.R1.H1) describe a one-direction bound, tight rows and a separate verification at width 11. The argument here couples the two directions and does not rely on that verification.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol separately reviewed the isolated-row argument and the integer certificate. This is an independently developed bound. No claim of priority is made.
