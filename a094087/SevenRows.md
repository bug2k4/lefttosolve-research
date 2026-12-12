# A seven-row argument for domination on tori

**Theorem.** Suppose $m,n\ge16$ and $m\equiv n\equiv1\pmod5$. For every dominating set $D$ in $C_m\square C_n$,
$$
5|D|-mn\ge \frac{11}{20}(m+n).
$$
For the [square problem](https://lefttosolve.com/p/oeis-a094087.R1.H1) this gives
$$
a(5r+1)\ge 5r^2+3r+\left\lceil\frac{5r+21}{50}\right\rceil,\qquad r\ge3.
$$
This strengthens the [two-direction estimate](TwoDirections.md). It falls short of the [conjecture recorded in OEIS A094087](https://oeis.org/A094087), which would require excess at least $2m-8$ in the square case. The finite parts of this proof have Python verifiers. No Lean certificate is claimed.

## Two patterns that force excess in the other direction

Keep the conventions of [the preceding proof](TwoDirections.md). A center covers itself and its four nearest neighbors. A cell of multiplicity $k$ has $k-1$ units of excess. Their total is $W=5|D|-mn$. Let $w_i$ be the excess summed over row $i$. With $c_i$ the number of centers in that row minus $(n-1)/5$, we have
$$
w_i=c_{i-1}+3c_i+c_{i+1}-1.
$$
There is a corresponding sequence for columns. Call a line heavy if its excess is at least two.

Count the cyclic occurrences of the exact strings $00200$ and $0021200$ in the row excess sequence by $G$ and $H$ respectively. Each singles out an entire maximal run of positive entries, so their positive parts are pairwise disjoint. We use some of the units in those runs to assign a total charge of $26G+10H$ to columns.

**The first pattern.** By the isolated-row argument, the middle row has adjacent centers at $j,j+1$ and one unit of excess in each of those two columns. Charge 13 to each of those units. The two columns are heavy, and the two outside neighbors are positive.

Write $g_j$ for the number of such rows using this pair. Each forces a pair at $j-1,j$ in a row three steps away on one of the two sides. This second row cannot belong to the same group of $g_j$ rows, since a row in the group has exactly one adjacent pair. At most two sources can give the same second row. Thus the excess $x$ of column $j$ is at least $g_j+\lceil g_j/2\rceil$. The same holds for column $j+1$ by reflection. Either endpoint therefore bounds $g_j$ by $\lfloor 2x/3\rfloor$.

**The second pattern.** Place column zero at the unique unit of excess in the middle row of the seven. The strip check below gives one of two alternatives, up to reflection.

* Three in-band units lie in column zero and both neighboring columns have positive excess. Charge $10/3$ to each of the three units.
* Columns 2 and 3 each contain an in-band unit and both columns are heavy on the full torus. Charge 5 to each of those two units.

All units charged from rows are distinct. The identical argument can be made from columns to rows.

## The strip check

[The transfer verifier](strips.py) reads a cyclic sequence of seven-bit columns. A bit indicates a center. A state consists of the previous and current columns. Each choice of the next column determines the multiplicities in all five interior cells of the current column. At the two outer cells it determines the multiplicity except for the possible center just outside the strip. Since the outer rows are clean, this partial count can be zero or one, with zero forcing the outside center.

For completeness, the program first counts the contributions within the current column. It enumerates every possible subset of left neighbors that respects the row budgets. All uncovered interior cells require the corresponding right neighbor. Additional right neighbors are allowed where the budget permits, including at a boundary hole. Trimming states without incoming or outgoing edges preserves every closed walk. There are 164 states after trimming.

Require the first edge to use the unique middle unit. For every path length keep the counts indexed by initial state, current state and the remaining budgets in the two rows of excess two. Transitions after the first have zero cost in the middle row and simply subtract the other two expenses, disallowing a negative remainder. This is a fixed recurrence independent of the width.

The **entire vectors** at lengths 16 and 21 agree, with 204 nonzero entries. Thus they agree at every length $16+5k$. The entries with identical initial and current states and exhausted budgets sum to six. At width 16 the verifier separately enumerates all six normalized words. In each, edges 5 through 9, indexed from zero, form a closed walk of cost zero. Repeating these edges $k$ additional times yields six distinct words of width $16+5k$. They exhaust the count, since the columns outside this loop already distinguish the six words.

In two words, the in-band excess at columns $-1,0,1$ is $1,3,1$. In the other four it is $1,2,0,1,1$ at $-1,0,1,2,3$ up to reflection. In this second case the boundary holes force adjacent exterior centers at 3 and 4 on one side and exterior centers at 1 and 3 on one side. These supply an additional unit at 3 and at 2 respectively. The repeated loop preserves all these tests, including the neighbor needed at column 5. This proves the claimed alternatives for every permitted width.

## Bounding the incoming charge

For a line of excess $x$ write $(a,b,x,d,e)$ for its five consecutive line totals, with $x$ in the middle. Define a retained amount $F$ so the incoming charge is at most $13x-F$.

1. For $x<2$, take $F=13x$. No charged unit can land here.
2. If $x\ge2$ and both $b,d<2$, the three-unit alternative is the only possible charge. Take $F=13x-10\lfloor x/3\rfloor$ if both neighbors are positive, and $13x$ otherwise.
3. Otherwise at least one neighbor is heavy. If either neighbor vanishes, the first pattern is impossible. Take $F=8x$, since all charges are at most five per unit.
4. In all remaining cases put
$$
P(s,t)=
\begin{cases}
0 & s=0\ \text{or}\ t<2,\\
1 & s>0,\ t=2,\\
\lfloor2x/3\rfloor & s>0,\ t\ge3.
\end{cases}
$$
Take $F=8\max(0,x-P(a,b)-P(e,d))$. Indeed the number of units charged 13 is at most the sum of these two allowances by the bound on $g_j$ at each endpoint and the positive outer neighbors. Every other unit carries at most five.

## The second finite check

For every cyclic sequence of integers $c_i$ with nonnegative $w_i=c_{i-1}+3c_i+c_{i+1}-1$, [the potential verifier](stronger.py) proves
$$
7W-22m+\sum_i F_i+26G+10H\ge0,\qquad W=\sum_i w_i.
$$
Equivalently, $20W-22m$ plus outgoing charge minus capacity for incoming charge is nonnegative. Add the row and column versions. The outgoing total is at most the combined incoming capacity, so $40W\ge22(m+n)$.

Here are the details that reduce the infinite family of inequalities to a finite graph.

* Recenter $7W-22m$ as a sum of $35c_i-29+14(p_{i-1}+p_{i+1}-2p_i)$ with $p_i=\max(c_i,0)$. For $c_i=-q<0$, the true neighbor positive sum $p$ satisfies $p\ge3q+1$. The recentered term is at least $7q-15$ and at least $(7p-52)/3$.
* Clip deviations to $[-6,13]$. For the lower sentinel, $q\ge6$ requires $p\ge19$, so discard smaller neighbor sums unless an upper sentinel occurs. Use the maximum of the two lower bounds above, rounding down and using clipped positives. Allow every capped excess. Otherwise, evaluate the recentered term with clipped entries, retaining the $7q-15$ bound for exact negative centers. This is safe because the central term is increasing and the positive parts are underestimated.
* Cap excesses at seven. Use the same interval rule as [before](TwoDirections.md) for all possible capped values. At a lower neighbor sentinel allow the lower endpoint zero. At an upper sentinel allow seven as the upper endpoint. All remaining endpoints follow the formula for $w$. These intervals contain the actual capped excess.
* $F$ is nondecreasing in $x$ above seven. In case 4 with two large allowances it vanishes. With at most one large allowance, increasing $x$ by one increases their sum by at most one. The other cases follow directly. Capping $x$ is therefore safe. The other four arguments only need comparisons with zero, one and two.
* The state retains two clipped deviations and four previous excesses capped, oldest first, at $1,3,7,7$. A new excess determines $F$ two positions back. A separate suffix records the longest proper prefix of either target pattern matching the end of the history, treating values above two as a single other symbol. This counts every completed pattern. Enumerating all extensions from a history of zeros suffices, since after six symbols both the suffix and the four excesses depend only on those symbols. Reading a cyclic sequence periodically thus traces a closed walk.
* The edge cost adds the recentered lower bound, the delayed $F$ and the pattern bonuses. Finally the verifier checks $d(v)\le d(u)+\text{cost}(u,v)$ on all 5,292,658 transitions. Telescoping the potential gives the claimed inequality.

## Reproduction and attribution

Run both commands from this directory with standard Python 3.11. No packages or network access are required.

```text
python -IB strips.py
(164, 204, Counter({'side': 4, 'center': 2}))
python -IB stronger.py
(514, 205600, 5292658, -92)
```

The second output lists the number of history states, total states, transitions and minimum potential. Both checks use integer arithmetic.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol separately reviewed the band enumeration and the weighted inequality. [The preceding proof](TwoDirections.md) gives the source problem and earlier project work. This is a partial result with no claim of priority.
