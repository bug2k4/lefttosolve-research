# How growth forces long waits in A055180

Start with $[4]$. In each step, append each distinct label and its current count, reading all counts before the update. A **report** of $y$ occurs when a label with count $y$ is processed. A nonseed label is born in the step of its first incoming report. Its count then increases at least once per step because it is printed as a label. Until a second incoming report, it runs through $1,2,3,\ldots$ without a jump. Simultaneous first and second reports give a run of length zero.

The question in [A055180](https://oeis.org/A055180) is whether every positive integer appears. This note gives a conditional bound, with a quantitative version for finite observations in the limit. The question stays open.

## A growth test

Let $N_T$ be the number of labels at stage $T$, after steps $0,\ldots,T-1$. Let $H_t(y)$ count reports of $y$ in steps before $t$. For a fixed integer $r\ge 1$ set

$$
W_r(T)=\sum_{t<T}\#\{y\text{ active at stage }t:y\ne4,\ H_t(y)<r\}.
$$

Thus $W_2(T)$ sums the lengths of initial runs, restricted to stages $t<T$ and excluding the seed. More generally, if $b$ is a birth step and $s$ the step of the $r$-th report, that label contributes $s-b$ when $s<T$, and $T-1-b$ otherwise.

Write $\alpha=(27-\sqrt{153})/32$ and $C=2/(3\sqrt{\alpha})=0.985942\ldots$.

**Theorem.** For any fixed $\lambda>0$, as $T\to\infty$,

$$
\frac{N_T}{T^{3/2}}\le
\frac{C}{\sqrt r}
+\frac32\left(\frac{W_r(T)}{\lambda T^2}+\frac{\lambda}{r}\right)
+\frac{3C}{4}\lambda^2+o(1). \tag{1}
$$

In particular, on any subsequence where $W_r(T)=o(T^2)$, the upper limit of $N_T/T^{3/2}$ is at most $C/\sqrt r$. Take the upper limit first, then let $\lambda$ decrease to zero. This also applies to any other fixed positive singleton seed with the seed excluded in $W_r$.

For $r=2$, growth exceeding $0.697167\,T^{3/2}$ infinitely often would force $W_2(T)$ to be at least a positive constant times $T^2$ along those times. Indeed choose $\lambda$ so the last two constant errors are smaller than the excess over $C/\sqrt{2}$. The previous [delayed coverage estimate](DelayedCoverage.md) already gives full coverage under that growth hypothesis. The new conclusion concerns **how much** time labels have to spend in initial runs. Growth that fast has not been established. A permanently absent $m$ would bound each initial run by $m-1$, giving $W_2(T)\le(m-1)N_T$.

## 1. Recording late reports at birth

Fix the observation time $T$ and let $m=\lceil\lambda\sqrt T\rceil$. For each nonseed label born in a step $b<T$, take the first $r$ reports if all occur by step $b+m$ and before $T$. Break simultaneous ties arbitrarily. Call these genuine marks. For every other label, put $r$ copies of its first report at step $b$ instead. Call these labels exceptions and write $E$ for their number. The choice is fixed for all prefixes. The copies are bookkeeping weights.

Let $p_t$ count all marks and $g_t$ count just the genuine marks in step $t$. Then

$$
\sum_{t<T}p_t=r(N_T-1),\qquad \sum_{t<T}(p_t-g_t)=rE.
$$

There are few births in the final $m$ steps even when $m$ is comparable with $\sqrt T$. Let $a_t$ count births and let $D$ be their sum over those steps. The discrete inequality (1) of [DelayedCoverage](DelayedCoverage.md) with one mark and zero delay bounds

$$
\frac12\sum_{t<T}a_t^2+\sum_{s<t<T}a_s(a_t-t+s)_+
\le (T+1)(N_T-1)=O(T^{5/2}).
$$

Here we used its unconditional $r=1$ growth estimate. Restrict both sums to the final $m$ steps. Replacing the positive part by its argument costs at most $m^2D$ relative to $D^2/2$. Consequently $D=O(T^{5/4}+m^2)=o(T^{3/2})$. Every earlier exception contributes at least $m$ to $W_r(T)$, from stages $b+1,\ldots,b+m$. Thus

$$
E\le W_r(T)/m+o(T^{3/2}). \tag{2}
$$

## 2. A weighted inequality for every prefix

For $L\le T$ write $P=\sum_{t<L}p_t$. The value sum $V$ of the marks before $L$ is at least $P^2/(2r)$ by sorting, since each positive value has weight at most $r$.

For the upper bound consider step $t$. Its selected producers have total weight $p_t$, with $g_t$ genuine producers of weight one. Counts have an initial and label contribution at most $t+1$ apiece. Earlier reports issued by the seed add at most $p_t$ in total, since its own count increases strictly.

Each other active source has a birth step $b$. Suppose all its marks precede $t$. For each of its marks at step $s$ we have $b\ge s-m$. The source has made at most $t-s+m$ reports before $t$, and can have reported to any one selected producer at most once. Its weighted contribution to the selected counts is therefore at most

$$
(p_t-g_t)+\min(g_t,t-s+m)=p_t-(g_t-t+s-m)_+.
$$

Average over the source's $r$ marks. Since the bound is nonnegative, the resulting sum can be enlarged to include every earlier mark, with factor $1/r$.

A still incomplete active source satisfies $b+1\le t\le b+m$. It can contribute at most $r(t-b-1)$ because each selected producer has weight at most $r$. Summed over the times it is incomplete this costs at most $rm^2/2$ per source. Combining the two estimates on $V$ and cancelling cross products yields

$$
\frac12\sum_{t<L}p_t^2+\sum_{s<t<L}p_s(g_t-t+s-m)_+
\le r\sum_{t<L}(t+2)p_t+\frac{r^2 m^2}{2}N_L. \tag{3}
$$

Keeping $p_s$ on the left and only $g_t$ inside the positive part lets us retain the full sorted mass even when a few reports arrive arbitrarily late.

## 3. From prefixes to the coefficient

Put $q=(g_t-m-1)_+$ on $[t,t+1)$. As in Sections 2–3 of [DelayedCoverage](DelayedCoverage.md), the left side of (3) bounds the integral $\mathcal F(q)=\int_{s<t}q(s)(q(t)-t+s)_+\,ds\,dt$ on the prefix. In particular it is $O(T^{5/2})$ for fixed $r,\lambda$.

Split at $t_i=\lfloor iT/J\rfloor$ for $0\le i\le J$, keeping $J$ fixed as $T$ grows. In block $i=1,\ldots,J$ let $L_i=t_i-t_{i-1}$, $M_i$ be the sum of $p_t$, and $G_i$ the integral of $q$. All masses are $O(T^{3/2})$. By the integral lemma (2) in the earlier note, the within-block integral is at least $\alpha G_i^3/L_i^2-o(T^{5/2})$. Indeed the mass correction is $O(T^{5/4})$, and the length correction is $O_J(\sqrt T)$. Cross-block terms are nonnegative. By (3), every prefix of blocks satisfies

$$
\sum_{i\le k}\alpha G_i^3/L_i^2
\le \sum_{i\le k}r t_i M_i + \frac{r^2m^2}{2}N_{t_k}+o(T^{5/2}).
$$

Choose a common nonnegative error $o(T^{5/2})$ for all these finitely many prefixes. Set $H_0=0$ and $H_i=r^2m^2N_{t_i}/2$ plus that error for $i>0$. Put $w_i=rt_i$, $e_i=(H_i-H_{i-1})/w_i$, $A_i=\alpha/L_i^2$, $u_i=\sqrt{w_i/A_i}$. Tangency of $A_i x^3$ at $u_i$ gives

$$
\sum_{i\le k} w_i\left(M_i-u_i-\tfrac32(M_i-G_i)-e_i/2\right)\le0.
$$

Since the weights are positive and increasing, summation by parts removes them and preserves the inequality. The [Lean certificate](BlockEstimate.lean) verifies this finite implication from the prefix cubic bounds, indexing the blocks from zero. It assumes the bounds, and does not formalize the sequence, the integral lemma or the limit.

Now $\sum(M_i-G_i)\le rE+(m+1)T$. By summation by parts again and $N_{t_i}\le(C+o(1))t_i^{3/2}$ from the earlier estimate,

$$
\sum_i e_i
\le \frac{rm^2}{2}(C+o(1))
\sum_i\frac{t_i^{3/2}-t_{i-1}^{3/2}}{t_i}+o(T^{3/2})
\le \frac{3rm^2}{2}(C+o(1))\sqrt T+o(T^{3/2}).
$$

The first inequality uses nonnegative coefficients $1/t_i-1/t_{i+1}$ and $1/t_J$ on the cumulative bounds. The second integrates $3/(2\sqrt{x})$ over $[0,T]$. Divide the unweighted estimate by $rT^{3/2}$ and use (2). For each fixed $J$ the normalized sum of $u_i$ tends to the right endpoint sum for $\sqrt{x/(r\alpha)}$ on $[0,1]$. This sum bounds the upper limit of the left side of (1) after subtracting the terms containing $\lambda$. Letting $J$ grow gives $C/\sqrt r$ and proves (1).

## Reproduction and attribution

Run `python -IB check_waits.py` with Python 3.11 for [400 finite checks](check_waits.py) of the weighted value bounds, integral comparison, endpoints and waiting counts. In the Formal Conjectures environment at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` run `lake env lean BlockEstimate.lean`. Lean 4.33.1 reports only `propext`, `Classical.choice` and `Quot.sound` for the block theorem.

[Reduction 274958 by istamenkovic](https://github.com/lefttosolve2/open-math-agents/pull/274958) motivated looking at initial-run mass. See also the [numerical evidence](InitialRuns.md). This is a partial result with no claim of mathematical priority. Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol suggested the aggregate waiting statistic, derived an earlier weaker exponent and independently checked the weighted counting argument for negligible exceptions.
