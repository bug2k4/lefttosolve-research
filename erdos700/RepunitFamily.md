# A family for the prime-power version of Erdős problem 700

Let $f(n)$ be the minimum of $\gcd(n,\binom nk)$ over $1<k\le n/2$, and let $Q(n)$ be the largest prime power dividing $n$. Erdős and Szekeres gave the upper bound obtained by taking a prime-power component as the index. The following family gives equality. [Erdős and Szekeres, 1978, p. 98](https://static.renyi.hu/~p_erdos/1978-46.pdf)

**Proposition.** Suppose $b$ is prime, $r\ge2$, and the base-$b$ repunit $q=1+b+\cdots+b^{r-1}$ is prime. For every integer $a\ge1$,

$$
f(qb^a)=\min(q,b^a)=\frac{qb^a}{Q(qb^a)}.
$$

Thus the base-two cases include $3\cdot2^a,\ 7\cdot2^a,\ 31\cdot2^a$. Base three gives $13\cdot3^a$. Each example allows arbitrarily large $a$.

**Digit estimate.** Write $s_b(x)$ for the sum of the base-$b$ digits of $x$, and put $M=b^r-1=(b-1)q$. For $j>0$, let $c$ be the representative of $j\bmod(b-1)$ in $\{1,\ldots,b-1\}$. Then $s_b(qj)\ge rc$.

To see this, start with $x=qj$. While $x\ge b^r$, replace it by $\lfloor x/b^r\rfloor+(x\bmod b^r)$. This decreases the positive integer $x$, preserves its residue modulo $M$, and cannot increase its digit sum. The two summands partition the original digit string, and each carry in their addition reduces the digit sum by $b-1$. The terminal integer lies in $[1,M]$, so it equals $cq$. Its $r$ base-$b$ digits all equal $c$.

Clokie, Lidbetter, Molina Lovett, Shallit and Witzman use this folding operation in Theorem 5 and treat repunits in Corollaries 7–8. Here the residue of each summand is retained so the two digit estimates can be added. [*Computational Aspects of Sturdy and Flimsy Numbers*, pp. 4–5](https://arxiv.org/pdf/2002.02731#page=4)

**Lower bound.** Set $n=qb^a$. If $q\nmid k$, the identity $k\binom nk=n\binom{n-1}{k-1}$ implies $q\mid\binom nk$. Hence the gcd is at least $q$.

Otherwise write $k=qj$, with $0<j<b^a$. For $j$ and $b^a-j$ the two positive representatives modulo $b-1$ sum to $b$. Indeed their sum lies in $[2,2b-2]$ and is congruent to $1$ modulo $b-1$. This also holds for $b=2$, when both representatives are one. Thus

$$
s_b(k)+s_b(n-k)\ge br,\qquad s_b(n)=r.
$$

By Legendre's factorial formula, the exponent of $b$ in $\binom nk$ is $(s_b(k)+s_b(n-k)-s_b(n))/(b-1)\ge r$. Consequently $b^{\min(a,r)}$ divides the gcd. This is at least $\min(q,b^a)$, since $q<b^r$.

**Upper bound.** Both $k=b^a$ and $k=q$ lie in the allowed range because $b^a,q\ge2$. Lucas's theorem gives $\binom{qb^a}{b^a}\equiv q\equiv1\pmod b$ and $\binom{qb^a}{q}\equiv b^a\not\equiv0\pmod q$. Their gcds with $n$ therefore divide $q$ and $b^a$, respectively. Taking the smaller bound proves the proposition. The only prime-power components of $n$ are $q$ and $b^a$.

**Scope and attribution.** This is a partial answer to the largest-prime-power reading of equation (7). The paper supplies the upper witnesses. The paired digit argument gives the matching lower bound for these inputs. OpenAI Codex developed the argument with independent mathematical checking and formalization assistance by GPT-6.2 Sol. Mathematical priority is undetermined. [Project problem](https://lefttosolve.com/p/Erdos700.erdos_700.variants.prime_power_divisor)

**Formal verification.** Lean checked the entire proposition against Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The theorem `LeftToSolve.Erdos700.repunit_prime_family` uses that project's definitions of $f$ and $Q$. Its axiom audit returned `propext`, `Classical.choice` and `Quot.sound`. To reproduce the check in that project's environment, run `lake env lean PrimeRepunitFamily.lean`. To repeat the audit, append `#print axioms LeftToSolve.Erdos700.repunit_prime_family` to a copy of the file and run the same command on the copy. A second Lean proof treats $b=2$, $q=3$, $a\ge2$ directly through two binary carries. [General Lean proof](PrimeRepunitFamily.lean) · [Binary special case](ThreeTimesPowerOfTwo.lean)
