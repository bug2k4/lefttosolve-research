# A four-block reduction of the two normal limits

[Question by co.sine](https://mathoverflow.net/questions/270761/torus-graph-dynamics) · [Lean statement by William7743](https://github.com/lefttosolve2/open-math-agents/blob/a9b3cab7c9f205b5762474231dc4af492c09d4dd/statements/mo-270761.lean) · [Reduction file](mo-270761.R2.lean)

This is a second route through the final part of the argument in [TorusLimits.md](TorusLimits.md). It starts from the exponential locality and covariance estimates established there and in [Proof.md](Proof.md). It does not need the central limit theorem from those notes as an input.

## What the reduction proves

Use the law of either observable, with exactly the conditioning in the project statement. Standardize by that law's own mean and standard deviation. Let $\phi_n$ denote the resulting characteristic function for side $m=n+3$. There are two hypotheses.

* **H1, subdivision.** For every real $t$, $\phi_n(t)-\phi_{\lfloor n/2\rfloor}(t/2)^4\to0$. Only laws of the original dynamics appear here.
* **H2, moments.** Eventually the original standard deviation is positive and the standardized law has mean zero, second moment one and bounded absolute third moment, uniformly along the sequence.

The Lean theorem proves that these two hypotheses imply both CDF limits in the original statement. The two hypotheses still require formal proofs. This note gives the mathematical details for discharging them.

To see the mechanism, write $\gamma(t)=\exp(-t^2/2)$. The characteristic functions have modulus at most one. Taylor's estimate gives $|\phi_n(t)-\gamma(t)|\le K|t|^3$ near zero, uniformly for large $n$. Also $\gamma(t)=\gamma(t/2)^4$. On the complex unit disk taking a fourth power multiplies the error by at most four, while halving the argument divides the cubic bound by eight. After any fixed $j$ subdivisions with $|t|\le2^j$ the limiting upper bound on the error is $K|t|^3/2^j$. Taking $j$ arbitrarily large gives characteristic function convergence. Lévy's theorem and continuity of the Gaussian CDF give exactly the conclusion for each original law.

## H1 from a coupling

Keep the notation $I,F,N=m^2,D=F-I$ of the other notes. Put $S_m=F-N/2$ or $S_m=D$, both centered on the unconditioned torus. By covariance convergence and the independent ring estimate there is a constant $\tau>0$, depending on the choice, such that $\mathbb E S_m^2/m^2\to\tau^2$. Both cases have bounded single-site summands and the variance of the sum over any subset is at most a constant times its size.

In the side-$m$ torus pack four disjoint squares of side $d=\lfloor m/2\rfloor$. Make four independent tori of side $b=\lfloor n/2\rfloor+3$. For the two possible parities $b-d$ is one or two. Couple each smaller torus to its own packed square using identical bits and clocks there and independent data on the extra rows and columns. The four smaller tori are independent of one another.

Keep sites at distance greater than $A\log m$ from the boundary of each packed square. By the local approximation bound in Part I, each pair of matched sites agrees in both bits except with probability at most $Cm^{-cA}$, since both can use the same local box. Choose $A$ so that even after summing over all the sites the failure probability is $o(m^{-2})$. The sum error on this exceptional event is bounded by $O(m^2)$ and hence has $L^2$ norm $o(m)$. Dropped centered sums on all five tori have $L^2$ norm $O(\sqrt{m\log m})$ by the variance estimate. Thus

$$
 \left\|\frac{S_m}{\tau m}
 -\frac12\sum_{j=1}^4\frac{S_b^{(j)}}{\tau b}\right\|_2\longrightarrow0,
$$

using $b/m\to1/2$ and bounded second moments of the normalized sums. At a fixed frequency $t$, the error of the characteristic functions is bounded by $|t|$ times this norm. Independence gives the fourth power.

For the count, replacing $\tau m$ by the actual standard deviation costs $o(1)$ in $L^2$. For the ratio, under the positive-start law the moment argument in Part I gives

$$
 \left\|m(R-1)-2D/m\right\|_2\to0,\qquad
 m(\mathbb E R-1)\to0,\qquad m\operatorname{sd}(R)\to2\tau.
$$

These facts use only the binomial tail and covariance convergence. They imply that the standardized ratio differs from $D/(\tau m)$ by $o(1)$ in conditional $L^2$. Removing the conditioning for the latter characteristic function costs at most $2\cdot2^{-N}$ since the integrand has modulus one. Applying these comparisons at both sizes proves H1.

## H2 by isolating one index

For either centered sum write $S_m=\sum_x Y_x$. For an ordered quadruple of indices $x_1,\ldots,x_4$, allowing repetitions, put

$$
 h=\max_i\min_{j\ne i} d(x_i,x_j)
$$

using the periodic Chebyshev distance. The expectation of the product of the four $Y$'s is bounded in absolute value by $C e^{-ch}$. For large $h$, replace all four by centered radius-$\lfloor h/5\rfloor$ approximations. Boundedness and exponential approximation accuracy give the error bound by telescoping. One of the four centered approximations is independent of the other three together, so the approximating product has expectation zero. Boundedness handles small $h$.

For $h\le k$ connect indices within distance $k$. The resulting graph on the four labels has no isolated vertex. Either it is connected, in which case a spanning tree gives at most $C m^2(k+1)^6$ choices, or it is two connected pairs, with at most $C m^4(k+1)^4$ choices. There are only constantly many labeled forests. Summing these counts against $C e^{-ck}$ bounds $\mathbb E S_m^4$ by $O(m^4)$.

This proves bounded fourth moments for the standardized count. On $I\ge N/4$, $|m(R-1)|\le4|D|/m$. On $0<I<N/4$ use the polynomial bound $m(N+1)$ and the exponentially small binomial tail. Conditioning on $I>0$ preserves boundedness. Centering and dividing by $m\operatorname{sd}(R)\to2\tau>0$ therefore also give bounded standardized fourth moments for the ratio. The absolute third moments follow by $|x|^3\le1+|x|^4$. All these finite distributions have finite moments, and ordinary standardization gives the remaining identities in H2.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol independently reviewed the statement correspondence and these two proof routes. The separate [adaptive query certificate](Queries.lean) verifies a probability estimate used earlier in the proof of locality.
