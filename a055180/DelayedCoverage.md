# Delayed coverage in Kimberling's cumulative counting sequences

Start with the one-term list $[4]$. In each step, append each distinct label currently present paired with its current total count. All counts in one step are read before any appends. This is [A055180](https://oeis.org/A055180), the seed-four case of Clark Kimberling's method B. The [Left to Solve conjecture](https://lefttosolve.com/p/oeis-a055180) asks whether every positive integer eventually appears. The bounds below are partial. They also work for any fixed positive one-term seed.

## Result

Let $U_t$ be the set of labels after $t$ updates, $N_t=|U_t|$, and for each large integer $T$ choose an integer $0\le m\le\sqrt T$. Set
$$
r=1+\big|\{1,\ldots,m\}\setminus U_{2T}\big|.
$$

**Theorem.** Uniformly in the choice of $m$,
$$
N_T=O\left(\frac{T^{3/2}}{\sqrt r}\right).
$$
If $m=o(\sqrt T)$, allowing both $m$ and $r$ to vary with $T$, then
$$
\limsup_{T\to\infty}\frac{N_T\sqrt r}{T^{3/2}}
\le\frac{2}{3\sqrt{\alpha}}=0.985942\ldots,\qquad
\alpha=\frac{27-\sqrt{153}}{32}.
$$

Thus even labels that eventually appear count against the growth bound if they are still missing at the observation time. For example, if at least a fixed positive fraction of the first $\lfloor\sqrt T\rfloor$ integers are missing at stage $2T$, then $N_T=O(T^{5/4})$ along those times. If just one positive integer is permanently absent, the upper limit of $N_T/T^{3/2}$ is at most $0.697167$. Establishing growth above that threshold would suffice to prove coverage. We do not have such a lower bound.

## 1. Marking incoming reports

Step $t$ reads the list at stage $t$ and produces stage $t+1$. Every active label $x$ reports its count $c_t(x)$. Each producer reports a particular number at most once, since its count strictly increases. Calling a report of $y$ an incoming report to $y$, let $H_t(y)$ count such reports in steps before $t$. If $y$ is a nonseed first reported in step $b$, then
$$
c_t(y)=t-b-1+H_t(y)\qquad(t\ge b+1).
$$
For the seed the formula is $1+t+H_t(y)$. The extra occurrences arise because every active label is also printed once as a noun per step.

Mark the first $r$ incoming reports of each nonseed, breaking ties arbitrarily. All references to marked reports may be restricted to steps before $2T$. If $b+m+1<2T$, all $r$ marks of that label occur in steps $b,\ldots,b+m$. Indeed its count at stage $u=b+m+1$ exceeds $m$. The $m+1$ distinct counts reported by this label at stages $b+1,\ldots,u$ avoid all the $r-1$ missing numbers. There are exactly $c_u(y)-(m+1)=H_u(y)-1$ skipped positions through that last count. Hence $H_u(y)\ge r$.

Write $p_t$ for the number of marked reports in step $t$ and $P_L=\sum_{t<L}p_t$. We use horizons $L\le\lfloor 3T/2\rfloor$ for sufficiently large $T$, so every label born before $L$ has the required look-ahead. For $L\ge m$,
$$
r(N_{L-m}-1)\le P_L\le r(N_L-1).
$$

## 2. A discrete inequality

Let $V$ be the sum of the values of all marked reports before $L$. Since a positive integer is used at most $r$ times, sorting the values gives $V\ge P_L^2/(2r)$.

For an upper bound, fix $t$ and consider the $p_t$ distinct producers of the marked reports in that step. The initial and noun contributions to their counts total at most $(t+1)p_t$. Reports made by the seed before $t$ contribute at most $p_t$ in total, since its outputs are distinct.

Any other source that has already received all $r$ marks before $t$ can have contributed at most one report per selected producer. Also, for each of its marks at step $s<t$ its birth report occurred no earlier than $s-m$. It could therefore have contributed at most $\min(p_t,t-s+m)$ reports. Average this upper bound over its $r$ marks, and then allow all prior marks in the sum.

An active source still lacking marks at $t$ has $b+1\le t\le b+m$. It has made only $t-b-1$ reports before $t$. Summed over all times its contribution while incomplete is bounded by $m(m-1)/2$. Consequently
$$
V\le\sum_{t<L}(t+2)p_t+
\frac1r\sum_{0\le s<t<L}p_s\min(p_t,t-s+m)+\frac{m(m-1)}2 N_L.
$$

Put $x_+=\max(x,0)$. Subtracting the ordered cross products from $P_L^2/2$ gives
$$
\frac12\sum_{t<L}p_t^2+
\sum_{s<t<L}p_s(p_t-t+s-m)_+
\le r\sum_{t<L}(t+2)p_t+\frac{r m^2}2 N_L. \tag{1}
$$

For a nonnegative bounded step function $q$ supported on $[0,L]$, define
$$
\mathcal F(q)=\int_{s<t}q(s)(q(t)-t+s)_+\,ds\,dt.
$$
Use $q(t)=(p_j-m-1)_+$ on $[j,j+1)$ for $0\le j<L$. On two distinct time intervals $i<j$, the displacement is at least $j-i-1$, so their contribution is bounded by the matching summand of (1). The triangle inside a single interval contributes at most $p_j^2/2$. Thus the right side of (1) bounds $\mathcal F(q)$.

## 3. Controlling bursts of reports

**Lemma.** Let $M=\int q$ and $F=\mathcal F(q)$, where $q$ is any nonnegative bounded step function supported on $[0,L]$, $L>0$. Then
$$
F\ \ge\ \alpha\,\frac{(M-\sqrt{2F})_+^3}{(L+M/L)^2}. \tag{2}
$$

**Proof.** Associate to each $t$ the interval $[t-q(t),t]$. Let
$$
A(s)=|\{t\ge s:t-q(t)\le s\}|,\qquad
B(s)=\int_{t\ge s}(s-t+q(t))_+\,dt,
$$
where the bars denote length. Integration gives $\int A=M$. The function $B$ has compact support and is absolutely continuous with $B'=A-q$ almost everywhere, by differentiating the integral including the moving endpoint. Hence
$$
F=\int qB=\int AB.
$$
For $u\le s$ at most $s-u$ of the measure of intervals covering $u$ can end before $s$. Thus $A(s)\ge A(u)-(s-u)$. Integrating the measure of intervals that cover both $u$ and $s$ over $u\le s$ gives
$$
B(s)\ge\int_{u\le s}(A(u)-s+u)_+\,du.
$$

Let $g$ be $A$ restricted to $[0,L]$ and zero elsewhere, with mass $X$. Since $B'=A$ to the left of zero and $A$ vanishes beyond $L$,
$$
M-X=B(0),\qquad F\ge\int_{s<0}AB=\tfrac12 B(0)^2.
$$
In particular $X\ge M-\sqrt{2F}$. The case $X=0$ is immediate. Write $P=L+M/L$, $b=X/P$, and regard $g$ as periodic on $[0,P)$ with its zero padding. Denote by $v$ its variance divided by $b^2$.

First, in $\int AB$ restrict $u$ to $[0,L]$ and keep all future $s$. Both factors in the integrand dominate $(A(u)-s+u)_+$. This gives
$$
F\ge\int g^3/3\ge P b^3(1+v)^2/3,
$$
where the last step uses $(\int g^2)^2\le X\int g^3$ over one period.

Second, restrict the lag $z=s-u$ to $[0,b]$, retain both positions in $[0,L]$, and replace the positive part by its argument. As $b\le M/L$, the padding prevents any wrapped product for these lags. Bounding the subtracted linear term by $zX$ gives
$$
F\ge\int_0^b\left(\int_0^P g(u+z)g(u)\,du-zX\right)dz.
$$
By the Fourier series identity for periodic autocorrelation, each nonconstant mode of the average correlation over these lags is weighted by $\sin w/w$, with $w=2\pi k b/P$. This follows by expanding the correlation into the squared absolute Fourier coefficients times cosines. Their sum converges by Parseval. The multiplier is at least $-1/4$. For $0\le w\le\pi$ it is nonnegative, for $\pi\le w\le4$ use $\sin w\ge-(w-\pi)\ge-w/4$, and beyond four use $|\sin w|\le1$. Negative frequencies give the same bound. The constant mode contributes $Pb^3$, so
$$
F\ge P b^3(1/2-v/4).
$$
The minimum over $v\ge0$ of the larger of the two bounds in parentheses is $\alpha$, at $v=(\sqrt{153}-11)/8$. Thus $F\ge\alpha X^3/P^2$, proving (2).

## 4. A uniform estimate before taking limits

A rough bound $N_t=O(t^2)$ follows by summing all reports. Their value sum through step $t-1$ is at least $(N_t-1)^2/2$, since every nonseed is reported. It is at most $t+t^2 N_t$, since the list at stage $j$ has length $1+2\sum_{i<j}N_i$.

Set $d=\max(1,m)$. There is an integer $L$ between $T+m$ and $\lfloor3T/2\rfloor$ for which $N_L\le2N_{L-d}$. Otherwise the successive intervals of length $d$ in this range would give at least a constant times $\sqrt T$ consecutive doublings, contradicting the rough bound. In particular $P_L\ge r(N_{L-d}-1)$, so $rN_L\le2P_L+2r$.

If $P_L\le 6T^{3/2}\sqrt r$ the desired order bound already follows. Otherwise (1) and $m^2\le T$ give $F=O(rTP_L)$. Also $M\ge P_L-(m+1)L\ge P_L/2$ for large $T$, and $\sqrt{2F}=o(P_L)$ uniformly because $r\le1+\sqrt T$. By (2),
$$
P_L^2=O\big(r T(T+P_L/T)^2\big).
$$
Taking square roots, the coefficient of $P_L$ on the right is $O(\sqrt{r/T})=o(1)$ and can be absorbed. This proves $P_L=O(T^{3/2}\sqrt r)$ and also $N_{T+m}\le N_L=O(T^{3/2}/\sqrt r)$.

## 5. The leading constant

Now suppose $m=o(\sqrt T)$. Put $B=T+m$, $S=T^{3/2}\sqrt r$. We have $P_B=O(S)$, $N_B=O(S/r)$ and $F=O(rTS)$ on the full horizon $B$. Fix an integer $J\ge1$ and split $[0,B]$ at integer times $t_i=\lfloor iB/J\rfloor$. Write $L_i=t_i-t_{i-1}$, and let $M_i$ denote the **marked count** in block $i$.

The mass of $q$ on each block is $M_i+o(S)$ because $(m+1)B=o(S)$. Let $F_i$ be the integral using only pairs within that block. Then $\sqrt{2F_i}=o(S)$ because $F_i\le F$ and $rT/S=o(1)$. The padded length in (2) is $L_i+o(T)$, since $S=o(T^2)$. With $J$ fixed, (2) gives
$$
F_i\ge\alpha M_i^3/L_i^2-o(rTS).
$$

Every prefix of blocks satisfies (1). Cross-block terms of the continuous integral are nonnegative, and the total incomplete-source error is $O(m^2 S)=o(rTS)$. Thus for all $k\le J$,
$$
\sum_{i\le k}(\alpha M_i^3/L_i^2-r t_i M_i)\le o(rTS).
$$
The tangent inequality for the cubic at $M_i=L_i\sqrt{rt_i/\alpha}$ implies
$$
\sum_{i\le k}t_i\left(M_i-L_i\sqrt{rt_i/\alpha}\right)\le o(TS).
$$
Multiply successive partial sums by $1/t_i-1/t_{i+1}$ and the final one by $1/t_J$. These weights are nonnegative and total $1/t_1=O_J(1/T)$. Summation by parts therefore gives
$$
P_B\le\sqrt{r/\alpha}\sum_{i=1}^J L_i\sqrt{t_i}+o(S).
$$
Divide by $S$, first let $T$ tend to infinity and then let $J$ grow. The right-endpoint sums converge to $\int_0^1\sqrt{x}\,dx=2/3$. Finally $r(N_T-1)\le P_B$, proving the theorem.

## Context and status

[Desk note 2393676 by brennanmceachran](https://lefttosolve.com/api/desk/board?problem=oeis-a055174) gives the early repeat observation for seed two. [Desk note 2403930 by wzwzwz9394](https://lefttosolve.com/api/desk/board?problem=oeis-a055177) reports a coefficient of one for a fixed number of permanent omissions for seed three, without a derivation in the note. The argument here treats a growing cutoff and finite-time omissions and derives the coefficient explicitly. The infinite coverage conjecture remains open. This is a written proof without Lean certification or a claim of priority.

Run `python -IB check_counts.py` with standard Python 3.11 for [finite consistency checks](check_counts.py) of the recurrence, marked counts, inequality (1) and its integral relaxation. The checks use the observed value of $r$, which is one in these examples. They do not test permanent omissions or prove the limit.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol contributed the producer deficit estimate and independently reviewed the discrete counting and continuous inequalities.
