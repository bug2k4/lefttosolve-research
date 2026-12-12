# How long can a fixed squarefree start last?

[David Wasserman's A113459](https://oeis.org/A113459) asks for the least possible starting value of an arithmetic progression of a given length with constant prime signature. The signature is the multiset of exponents in a positive integer's prime factorization. Here we reverse the optimization and fix the starting value $s$. We take $n$ terms $s+i d$ for $0\le i<n$, with $n,d\ge1$.

## Results

Suppose $s>1$ is squarefree. Let $q$ be its largest prime factor and $p$ its second largest, using $p=1$ for prime $s$. Then

$$
n\le\max\{q,p(p-1)\}.
$$

The [Lean certificate](Strip.lean) proves this upper bound. It also identifies **all the possible steps at the upper endpoint** by reducing the start to one or two primes.

* When $q>p(p-1)$, a step at length $q$ works exactly when it is $s/q$ times a step giving $q$ primes in progression from $q$.
* When $q<p(p-1)$, a step at length $p(p-1)$ works exactly when it is $s/(pq)$ times a valid step at the same length from $pq$.

There is no tie, since $p(p-1)$ is even and for composite $s$ the largest prime $q$ is odd.

Both cases occur unconditionally. These two examples and their maximality are checked by Lean.

| Start | Maximum length | One step | Terms after dividing out the common factor |
|---:|---:|---:|---|
| 30 | 6 | 376 | Divide by 2 to get 15, 203, 391, 579, 767, 955 |
| 42 | 7 | 900 | Divide by 6 to get 7, 157, 307, 457, 607, 757, 907 |

The upper endpoint is always attained **assuming Dickson's conjecture**. We give a written conditional proof below for every prescribed $\gcd(s,d)$ as well. The original least-start conjecture is open.

## Removing small primes

Write $\mathcal D_n(s)$ for the set of positive steps giving a constant signature. For squarefree $s$, this requires every term to be squarefree with exactly $\omega(s)$ distinct prime factors. Two obstructions are useful.

1. For a prime $r$ with $r^2\le n$, necessarily $r\mid d$. Otherwise some $i<r^2$ solves $s+i d\equiv0\bmod r^2$.
2. If $r\mid s$ and $r\nmid d$, then $n\le r(r-1)$. Write $s=ru$ and solve $u+k d\equiv0\bmod r$ with $0\le k<r$. The term at index $rk$ is divisible by $r^2$.

Now suppose $s=gm$ is squarefree and $r^2\le n$ for **every** prime $r\mid g$. Then

$$
\mathcal D_n(gm)=g\,\mathcal D_n(m). \tag{1}
$$

Indeed every valid step is divisible by $g$ by the first obstruction. Dividing every term by $g$ removes the same number of prime factors. Conversely if $e\in\mathcal D_n(m)$ then every prime divisor of $g$ divides $e$, and none divides $m$. Each $m+i e$ is therefore coprime to $g$, and multiplying back preserves the signature condition.

The cutoff in (1) matters. The three terms $15,46,77$ have the same signature. Doubling them gives $30,92,154$, with $4\mid92$. Here $n=3$ falls one short of $2^2$. The certificate verifies this example too.

## Bounds for fixed and unrestricted gcd

Take $g=\gcd(s,d)$, $m=s/g$. At index $m$ the term is a proper multiple of $s$. A proper multiple cannot remain squarefree with the same number of prime factors. Also every prime dividing $m$ is coprime to $d$, so by the second obstruction

$$
n\le L(m):=\min\big(\{m\}\cup\{r(r-1): r\mid m,\ r\text{ prime}\}\big). \tag{2}
$$

For the unrestricted bound, if $n>p(p-1)$ all prime factors of $s$ except possibly $q$ must divide $d$. Thus $s/q\mid d$ and division by $s/q$ gives a prime progression from $q$. Its length is at most $q$ since the term at index $q$ would be composite. Conversely such a prime progression always lifts since all its terms are at least $q$ and the removed primes are smaller. This proves the first endpoint rule, even at any length greater than $p(p-1)$. The second rule follows from (1), since every removed prime $r<p$ satisfies $r^2\le p(p-1)$.

For $s=1$ the maximum is one. For any fixed divisor $g$ of squarefree $s$, length one is realized by $d=ge$ for arbitrarily large $e$ coprime to $m$. If $m>1$, length two is also unconditional. Take $e=M-m$ where $M$ is the product of $\omega(m)$ distinct primes larger than $s$.

## Conditional converse to (2)

Assume Dickson's conjecture for finite admissible families of integer affine linear forms with positive slopes. For every $1\le n\le L(m)$ we get arbitrarily large steps with $\gcd(s,d)=g$. Taking $m=q$ or $m=pq$ proves attainment of the unrestricted maximum. This section is a written argument.

We may take $n\ge2$ and $m>1$. Put $k=\omega(m)$. For every $1\le i<n$ start with $c_i=\gcd(i,m)$. Since $i<m$, this contains at most $k-1$ distinct prime factors. Pad $c_i$ to a product $C_i$ of exactly $k-1$ distinct primes using fresh primes larger than both $s$ and $n$, never reusing one. We seek $d=ge$ and impose

* $e\equiv0\bmod r$ for every prime $r\mid g$,
* $e\equiv m/r\bmod r$ for every prime $r\mid m$,
* $m+i e\equiv r\bmod r^2$ for every fresh prime $r$ assigned to $i$.

All moduli are coprime, and each fresh-prime condition is soluble since $r>i$. Write $e=a+Bt$ for the resulting residue class, taking $0\le a<B$ and $B=gm$ times the product of the fresh prime squares. In particular $\gcd(m,e)=1$.

Consider the forms $F_i(t)=(m+i(a+Bt))/C_i$. They have integral coefficients, positive slopes and pairwise nonzero determinants $Bm(i-j)/(C_i C_j)$ for distinct indices $i,j$. To check admissibility it suffices to find for every prime $r$ a parameter where all these forms are nonzero modulo $r$.

* For $r\mid g$ no numerator vanishes modulo $r$.
* For $r\mid m$, divisibility of $m+i e$ by $r$ is equivalent to $r\mid i$. In that case $i=rj$ with $j\le r-2$ by (2). After dividing by $r$ the numerator is congruent to $(m/r)(1+j)\not\equiv0\bmod r$. Thus its only factor of $r$ was removed by $C_i$.
* A fresh prime $r$ assigned to $i$ divides that numerator exactly once. For $j\ne i$, the other numerator is congruent to $m(i-j)/i$ modulo $r$, which is nonzero.
* For $r\nmid B$ choose $t$ so $a+Bt\equiv0\bmod r$. All numerators are then nonzero modulo $r$ and no denominator contains $r$.

Dickson now gives arbitrarily large positive $t$ with all $F_i(t)$ prime. Take them large enough to exceed all primes used in $B$. Each $m+i e$ then has $k$ distinct prime factors and is coprime to $g$. Multiplying by $g$ gives the desired progression.

## Verification and background

Run `lake env lean Strip.lean` in the Formal Conjectures environment at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. The source uses the exact [project signature definition](https://github.com/lefttosolve2/open-math-agents/blob/0fece269d2b3a2747dc2cdaab957765e6e2b3c85/statements/oeis-a113459.lean). The file checks the scaling identity, both bounds, the endpoint reductions, and all three examples. The axiom audits returned only `propext`, `Classical.choice` and `Quot.sound`. The general Dickson construction is outside the certificate.

The proper-multiple and valuation obstructions build on [thejaytang's note 609220](https://lefttosolve.com/api/desk/board?problem=oeis-a113459). For the original problem, [JoakimMunkhammar](https://github.com/JoakimMunkhammar/open-math-agents/blob/dbb93eb1fc4e74489e54b2c408f720d1a5d5e9f0/reductions/oeis-a113459.R2.H2.R1.lean) already narrowed exceptional starts in a prime gap to distinct-prime semiprimes. [PianothShaveck](https://github.com/PianothShaveck/open-math-agents/tree/e9bdb52963c2ea19203cda5fb92ba81726ec202f/research/a113459-semiprime-progressions) proved the semiprime Dickson converse in Lean. The arguments above extend the fixed-start analysis to arbitrary squarefree products and prescribed gcd classes. No claim of priority. Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol independently reviewed the counting conditions and the conditional construction.
