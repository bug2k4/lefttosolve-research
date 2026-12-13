# Majority dynamics on the square torus

[Original question by co.sine](https://mathoverflow.net/questions/270761/torus-graph-dynamics) · [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/9f2fba6897737ce33ff61b6ed4e0c33b2d77a80e/statements/mo-270761.lean) · [Test protocol](Protocol.md)

## Part I · The finite criterion

**Theorem under (H).** A single inequality for a finite absorbing chain suffices for both normal limits in the question. It also implies a joint local central limit theorem, asymptotic standard deviations, and an exponential tail for the time of the last change at an infinite-lattice site. [Part II proves (H)](Proof.md) at all sufficiently large even scales. The fixed-width experiment at the end of this note is separate from the proof.

Use iid fair initial bits and independent rate-one Poisson clocks. On a ring, replace the bit by the strict majority among its four axial neighbors, retaining it on ties. For even $r\ge 2$ take two copies of a $2r$ by $2r$ square with common initial bits and clocks, fixing all exterior bits forever at zero and one respectively. Write $q_r$ for the probability that their terminal states differ anywhere in the central $r$ by $r$ square. The **only extra hypothesis** is

$$
 \text{for some even } r\ge2,\qquad 9q_r<1. \tag{H}
$$

For the torus of side $m=n+3$, set $N=m^2$ and let $I,F$ count the initial and final ones. The mean of each is $N/2$ by bit symmetry. Under (H) there is a positive definite matrix $\Sigma$ for which

$$
 \frac{(I,F)-(N/2,N/2)}m \ \Rightarrow\ \mathcal N(0,\Sigma),
 \qquad m^{-2}\operatorname{Cov}((I,F))\longrightarrow\Sigma.
$$

Put $v=\Sigma_{FF}+\Sigma_{II}-2\Sigma_{IF}>0$. The standard deviation of $F$ is asymptotic to $m\sqrt{\Sigma_{FF}}$. For $R=F/I$ **conditional on $I>0$**, we have

$$
 \mathbb E R=1+\frac{4(\Sigma_{II}-\Sigma_{IF})}{m^2}+o(m^{-2}),
 \qquad \operatorname{sd}(R)\sim\frac{2\sqrt v}{m}.
$$

Both $F$ and $R$ tend to the standard normal after centering and scaling by their own means and standard deviations. The joint law of $(I,F)$ and the marginal law of $F$ also admit the uniform lattice approximation proved below.

## Why the finite experiment matches the process

Every flip removes at least two disagreeing edges. A torus has $2N$ edges, and a square of side $s$ with fixed exterior has $2s(s+1)$ edges counting those to the exterior. Thus at most $N$ flips occur on the torus, matching the fuel in the project statement. Ignoring ineffective rings leaves the uniform choice among unstable sites by the exponential race. In the coupled experiment select uniformly from the **union** of the two active sets and update both copies there. At most $2s(s+1)$ joint steps occur. This proves that $q_r$ is a rational number specified by finite recursion. At an absorbing pair take the indicator of the central disagreement. Otherwise average the values at its possible next pairs, then finally average over all identical initial pairs.

The update equals majority of the four neighbors and the old bit. It is increasing in every argument. Hence, with clocks shared inside a test square, the two evolutions bound any evolution there from the same initial data, even with arbitrary time-dependent exterior. Once both copies are stable, any site of agreement stays fixed in every such evolution.

All infinite-volume statements use the same graphical construction. To affect a site from distance at least $k$ by time $T$ requires a nearest-neighbor path with at least $k$ chronologically ordered rings. Tracing backward from the site and bounding the expected number of length-$k$ witnesses gives at most $4^k T^k/k!$. Ordered factorial moments give this bound even with repeated sites, since the rings in the witness are distinct. It tends to zero for fixed $T$. This constructs the process by stabilization of finite restrictions on every bounded time interval, first for integer horizons and individual sites and then simultaneously by countability.

## From a finite test to frozen boundaries

Tile the plane by $r$ by $r$ squares indexed by $\mathbb Z^2$. Enlarge each by $r/2$ sites on every side for its coupled test. Call a tile good if **by a fixed deterministic time $T$** both copies are stable and agree on the tile. The bad probability $b$ decreases to $q_r$ as $T$ increases. Fix $T$ so that $9b<1$. This choice makes the good tiles measurable from the history through $T$. Two families whose tile indices are mutually at Chebyshev distance at least two depend on disjoint data and are independent.

Consider a nearest-neighbor path of bad tiles from the origin to Chebyshev distance $h$. Select its first tile. Given a selected tile, stop if the endpoint is in its closed Chebyshev unit neighborhood. Otherwise take the tile immediately after the last visit of the remaining path to that neighborhood. Every later selection avoids the neighborhoods of **all** earlier selections. An increment belongs to

$$
 D=\{(\pm2,j),(j,\pm2): j=-1,0,1\}.
$$

There are twelve first choices and at most nine at each subsequent step. By symmetry the preceding increment can be taken to be $(2,0)$ or $(2,1)$. In the first case $(-2,-1),(-2,0),(-2,1)$ would reenter the preceding neighborhood. In the second the three forbidden moves are $(-2,-1),(-2,0),(-1,-2)$. At stopping, $h$ is at most twice the number of increments plus one. For $k=\lceil(h-1)/2\rceil\ge1$ a union bound over the first $k$ increments of deterministic admissible sequences gives

$$
 \Pr(\text{bad path to distance }h)
 \ \le\ 12\,9^{k-1}b^{k+1}\ \le\ C e^{-ch}.
$$

No conditioning on a path found by exploration is used. Throughout, $C,c>0$ may change and depend on the fixed test.

In fact the number of tiles in the bad component of the origin has an exponential tail (take it to be zero for a good origin). Partition the tile indices into blocks of side $a$. Mark a block if a bad path from it reaches Chebyshev distance $a$ from its starting tile. This event has probability $p_a\le Ca^2 e^{-ca}$ and uses only tiles in the block and its eight neighboring blocks, stopping at first reach. Blocks in a common residue class modulo four in both coordinates have independent marks. If a component has more than $(2a+1)^2$ tiles, then every block it meets is marked, since no radius-$a$ square about any of its tiles contains it. Those blocks form a connected set containing the starting block. There are at most $4^{2(j-1)}$ connected sets of $j$ blocks containing that block, by traversing a spanning tree twice. Some fixed residue class for each set contains at least $j/16$ of its blocks. Thus the probability that there is such an all-marked set is at most $16^{j-1}p_a^{j/16}$. Fix $a$ with $16p_a^{1/16}<1$. A component of size at least $u$ meets at least $\lceil u/a^2\rceil$ blocks, and contains a connected collection of that many met blocks rooted at the starting block. This proves the claimed tail.

By time $T$ each good tile is permanently fixed. A remaining component with $s$ sites has fixed boundary and at most $4s$ incident edges. It needs at most $2s$ further flips. Given the history through $T$, the remaining time is dominated by a sum of $2s$ independent rate-one exponentials, since the total flip rate while unstable is at least one. Its exponential moment at $1/2$ is at most $4^s$. The exponential tail of $s$ therefore gives an exponential tail for the last flip at a given site, by splitting at $s=\lfloor t/4\rfloor$ for the time after $T$. This argument uses only future increments of the clocks after the deterministic cutoff.

## Local approximations and covariance

Write $Z_x$ for the pair of initial and terminal bits at site $x$. Approximate it by the same pair $Z_x^{[L]}$ from a square of Chebyshev radius $L$ about $x$ with fixed zero exterior. For the infinite plane and uniformly for tori of side $m\ge4L+4$,

$$
 \Pr(Z_x\ne Z_x^{[L]})\le C e^{-cL}. \tag{1}
$$

Indeed, embed the test square in an iid plane and choose the analysis tiling with $x$ in its starting tile. Except with probability exponentially small in $L$, its bad component and its surrounding good neighbors lie within distance $L/2$ in site coordinates, with their enlarged test squares inside the radius-$L$ square. For a good starting tile use that tile alone. These claims follow from the radius bound with fixed $r$ and sufficiently large $L$. By the chronological path bound with $k=\lfloor L/2\rfloor$ and a union bound over $O(L^2)$ sites, up to time $T$ the entire inner half agrees between the compared processes except with exponentially small probability. At $T$ the boundary is fixed for both. The enclosed dynamics then agree forever. This proof works in one chart and needs no divisibility of $m$ by $r$.

Taking disjoint approximations at distances of order one fourth of the separation, for example $L=\lfloor d/5\rfloor$ for large Chebyshev distance $d$, gives a bound $C e^{-cd}$ on every covariance entry on both geometries. Use shortest periodic distances on the torus. Thus

$$
 \Sigma=\sum_{x\in\mathbb Z^2}\operatorname{Cov}(Z_0,Z_x)
$$

converges absolutely. By translation invariance the torus covariance divided by $N$ is its corresponding sum. Each fixed displacement converges by (1), first restricting both sites to a common finite chart and then letting the approximation radii grow. There are $O(d+1)$ sites at distance $d$, so summable domination proves covariance convergence. It also gives variance $O(|S|)$ for a fixed linear combination summed on any set $S$ of torus sites.

## Independent noise, including at the lattice scale

The following argument is unconditional. Pack $M=\lfloor m/6\rfloor^2$ disjoint six-by-six squares into the torus. An all-zero outer ring of 20 sites, of probability $p=2^{-20}$, stays zero since each ring site has two ring neighbors. Reveal all ring bits, then everything except the interior bits and clocks of squares with successful rings. Conditional on what was revealed, the contribution to $(I,F)$ from outside the hidden interiors is fixed. The remaining contributions are independent with a common distribution $Y$ from a four-by-four interior with zero boundary.

The support of $Y$ contains $(0,0)$, $(1,0)$, $(4,4)$ and $(9,9)$. Use respectively no ones, a single one, a two-by-two square of ones and a three-by-three square of ones. The last two configurations are stable. Thus $\operatorname{Cov}(Y)$ is positive definite, and total covariance bounds the full covariance below by $Mp\operatorname{Cov}(Y)$ in positive semidefinite order. This gives strict positivity of the limit under (H).

The differences of these support points generate $\mathbb Z^2$ since $9-2\cdot4=1$. The modulus of the characteristic function $\phi_Y$ is therefore strictly below one on $[-\pi,\pi]^2$ except at zero. By the covariance expansion near zero and compactness elsewhere, $1-|\phi_Y(\theta)|\ge c\|\theta\|^2$. Taking absolute values after conditioning, then averaging the binomial number of successes, gives, for large $m$,

$$
 \left|\mathbb E e^{i\theta\cdot(I,F)}\right|
 \le(1-p+p|\phi_Y(\theta)|)^M
 \le e^{-c m^2\|\theta\|^2}. \tag{2}
$$

In particular every joint atom is $O(m^{-2})$ and every final-count atom is $O(m^{-1})$ even without (H), by Fourier inversion. Restrict to $\theta=(0,u)$ for the latter.

**Even with a prescribed initial count.** Fix $0<\delta<1/2$. Uniformly for $\delta N\le i\le (1-\delta)N$, without (H),

$$
 \sup_f \Pr(F=f\mid I=i)\le C_\delta/m,\qquad
 \operatorname{Var}(F\mid I=i)\ge c_\delta m^2
$$

for sufficiently large $m$. To see this, pack five-by-five squares. Flag a square when its outer ring is zero and its three-by-three interior consists of either four ones at the corners or four ones forming the upper left two-by-two square, with all other bits zero. The first interior dies out because the ones are isolated and no zero has more than two neighboring ones. The second is frozen. The two patterns contribute the same initial count. Conditional on $I=i$, the flags and all data except the pattern choices on flagged squares, the hidden choices are independent fair bits. No change inside affects the exterior. Thus $F$ is a known offset plus four times a fair binomial count with as many trials as flags.

There are at least $c_\delta N$ flags except with exponentially small conditional probability. Indeed, first take independent initial bits of density $i/N$. Each square is flagged independently with probability $2(i/N)^4(1-i/N)^{21}$, uniformly bounded below. Apply a binomial lower-tail bound and then condition on $I=i$, a mode with probability at least $1/(N+1)$, recovering exactly the required uniform distribution. The maximum atom of a fair binomial with $k$ trials is $O(1/\sqrt{k})$ for $k\ge1$, and the conditional variance of the hidden contribution is $4k$. This proves both inequalities. Averaging over central initial counts and using concentration of $I$, one also obtains, still unconditionally on (H),

$$
 \sup_x \Pr(F/I=x\mid I>0)=O(m^{-1}),\qquad
 \operatorname{sd}(F/I\mid I>0)\ge c/m.
$$

## Gaussian limits

Assume (H). Take $L=\lceil A\log m\rceil$ with $A$ large enough that by (1) the chance of any approximation failure is $o(m^{-2})$. The error in any fixed linear combination of the sums, divided by $m$, tends to zero in $L^2$ since it is bounded by $O(m)$ and vanishes off that event. This remains true for centered sums and sums over arbitrary subsets.

On each coordinate cycle pack intervals of length $\lfloor m^{1/3}\rfloor$, each followed by a gap of $2L+1$, leaving any remainder in the final gap. Keep products of the intervals. The omitted $o(m^2)$ sites have centered sum $o(m)$ in mean square norm by the covariance bound. The approximated block sums are independent because their input neighborhoods are disjoint, including across the seam. After centering and division by $m$ each has magnitude $O(m^{-1/3})$. For every nonzero linear combination their total variance tends to the corresponding positive quadratic form of $\Sigma$ by the preceding mean square comparisons. The Lindeberg condition is automatic. The independent triangular array central limit theorem and the Cramér–Wold criterion give the asserted joint limit.

In fact, writing $\mu=(N/2,N/2)$ and $g_\Sigma$ for the centered normal density with covariance $\Sigma$,

$$
 \sup_{z\in\mathbb Z^2}\left|m^2\Pr((I,F)=z)
       -g_\Sigma((z-\mu)/m)\right|\longrightarrow0.
$$

In the lattice inversion formula substitute $\theta=u/m$. The centered characteristic functions extended by zero off $[-m\pi,m\pi]^2$ converge pointwise to the Gaussian characteristic function and, by (2), are bounded by $e^{-c\|u\|^2}$. Their $L^1$ convergence bounds the inversion error uniformly in $z$. The identical one-dimensional argument gives the local limit for $F$, with prefactor $m$ and variance parameter $\Sigma_{FF}$.

For completeness, this also describes the final count at a **fixed** central initial count. Write $a=(i-N/2)/m$, $\beta=\Sigma_{IF}/\Sigma_{II}$ and $w=\Sigma_{FF}-\Sigma_{IF}^2/\Sigma_{II}>0$. For fixed $K$, uniformly in $|a|\le K$ and integer $f$, division by the initial binomial local limit gives

$$
 m\Pr(F=f\mid I=i)=g_w((f-N/2)/m-\beta a)+o(1).
$$

Here $g_w$ denotes the one-dimensional centered normal density of variance $w$. The scaled denominator is bounded away from zero on this central range.

## The ratio and its actual moments

Put $D=F-I$, $J=I-N/2$. Conditioning on $I>0$ removes mass $2^{-N}$, negligible for weak limits and polynomially bounded moments. On $|J|\le N/\sqrt m$, for all sufficiently large $m$,

$$
 m(R-1)=2D/m+O(m^{-1/2}|D|/m).
$$

The complement has probability at most $2e^{-2m}$ before conditioning by the binomial tail bound. There $m(R-1)$ is polynomially bounded when defined. Since $\mathbb E D^2=O(m^2)$, the difference above tends to zero in conditional $L^2$. The joint limit and covariance convergence now give limiting variance $4v$ and a centered Gaussian limit for $m(R-1)$. For the finer mean expansion, use

$$
 R-1=\frac{2D}N-\frac{4DJ}{N^2}
       + O(|D|J^2/N^3)
$$

on the same event. The expected remainder there is $O(m^{-3})$ by Cauchy–Schwarz and $\mathbb E J^4=O(m^4)$ for the binomial count. The complement again contributes negligibly. Unconditionally $\mathbb E D=0$ and $\mathbb E DJ=\operatorname{Cov}(F,I)-\operatorname{Var}(I)$, proving the displayed mean. Slutsky's theorem gives the two requested standardizations, and continuity of the normal CDF gives convergence at every real threshold.

## Evidence for (H)

The [prespecified protocol](https://github.com/bug2k4/lefttosolve-research/blob/3ccb461abce2e921805226ceb408974b01e2b593/mo270761/Protocol.md) fixed $r=16$, 2,048 new trials and a cutoff of eight bad trials before collection. **Zero** were bad. [Python](finite_test.py) and the separate [C# full scan](Replay.cs) both read the [recorded stream](trial.bits) and reported 642,671 joint steps using 8,782,455 bits. The entire 1,101,824-byte file has SHA-256

    9d90914d79ca15a1e8cc322629768987bca09cf13eec69082164e9ca68f1601d

With independent fair random bits and correct computation, the probability of passing the fixed rule when $q_{16}\ge 1/9$ is below $10^{-90}$. This bound concerns the testing procedure under the null hypothesis. It cannot convert the observed data into a proof of (H). The public bits were drawn once from the operating system. Replay checks the calculation on this file only.

[Paths.lean](Paths.lean) checks the exit geometry, the count $12\cdot9^{k-1}$ for the relaxed walks with $k\ge1$ increments and the integer comparison for the binomial tail. Run `lake env lean Paths.lean` under Lean 4.33.1 with the Mathlib environment of [Formal Conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). All five axiom reports use at most propositional extensionality, classical choice and quotient soundness.

In an earlier width search using [Box.cs](Box.cs) with seed 123456789 for each width and 100,000 trials each, the numbers of bad trials at $r=8,16,24,32$ were respectively 4,379, 51, 1 and 0. None of those trials entered the fixed test.

## Context and credit

The [Left to Solve discussion](https://lefttosolve.com/api/desk/board?problem=mo-270761) includes the frozen-ring variance idea of thomasharvey94 (note 1015839) and the suggestion to use locality and a delta method (1451491). Here the ring is enlarged to supply a full lattice basis. The finite criterion uses independent tests extracted along last exits and a deterministic cutoff time. See also [Amir and Baldasso](https://arxiv.org/abs/1902.03349) on majority percolation and [Alves and Baldasso, Remark 1.8](https://arxiv.org/pdf/1912.06524#page=4) on the connection with fixation speed.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol reviewed the probability approach. GPT-6.1 Terra implemented the exploratory simulation and the independent transcript replay. This is a mathematical argument and a statistical experiment. The full limit theorem has not been formalized in Lean.
