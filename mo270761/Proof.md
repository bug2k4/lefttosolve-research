# Normal limits for torus majority dynamics and exponential fixation on the square lattice

[Question by co.sine](https://mathoverflow.net/questions/270761/torus-graph-dynamics) · [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/9f2fba6897737ce33ff61b6ed4e0c33b2d77a80e/statements/mo-270761.lean) · [Part I, finite criterion and limit theorems](TorusLimits.md)

## Result

**Theorem.** Start with independent fair bits on the square torus of side $m\ge3$. At each step choose a uniform site independently and give it the majority color of its four axial neighbors, leaving it unchanged on a tie. Let $I,F$ be the initial and final counts of ones. Both $F$ and $F/I$ (the latter conditional on $I>0$), standardized by their own means and standard deviations, converge in law to the standard normal as $m\to\infty$.

The respective standard deviations are asymptotic to $c_1m$ and $c_2/m$ for finite, strictly positive constants. Part I identifies both constants by absolutely convergent covariance sums and gives a joint local central limit theorem. In continuous time with independent rate-one clocks on $\mathbb Z^2$, the probability of a flip at the origin after time $t$ is at most $C e^{-ct}$ for some $C,c>0$.

This note proves the hypothesis (H) of Part I. The two parts together give a proposed **unconditional mathematical proof**. No sampling or computational assumption enters it. The limit theorems have not been formally verified in Lean.

### The remaining target from Part I

In a square $V$ of side $2r$, where $r$ is even, use the same iid bits and the same independent rate-one Poisson clocks in two evolutions. Fix every site outside $V$ permanently at zero in one evolution and at one in the other. We prove that the probability $q_r$ that the two terminal configurations differ anywhere in the central square of side $r$ goes to zero. This supplies $9q_r<1$ at **some** even scale. It does not evaluate $q_{16}$ from the separate experiment.

The argument has two ingredients. After all sites have rung, a sequence of late flips has to run along a monochromatic path that can still be erased. On the other hand, a long path in an early snapshot is very unlikely to avoid connection to a permanent square. To bound that probability we expose the initial bits in stages. At each stage, failure to find a permanent square makes many of the queried blocks pivotal for one increasing event.

## 1. Why a triggered flip locks a square

Work in either fixed-boundary evolution. We may assume all ring times are distinct. At a flip of $v$ from color $a$ to $b$, consider the uninterrupted spell of $a$ at $v$ immediately preceding this flip. Suppose some neighbor $w$ now of color $b$ switched to $b$ during that spell. Take its last such switch. Since $v$ was $a$, the other three neighbors of $w$ all had to be $b$ at that instant.

At the flip of $v$ choose a supporting $b$ neighbor $u$ perpendicular to the edge $vw$. Such a neighbor exists since at least three neighbors support the flip. Let $z$ complete the unit square $v,w,z,u$. At the switch of $w$, $z$ was $b$. It is still $b$ just before $v$ flips. Indeed, otherwise at its last switch to $a$ it had neighbor $w$ of color $b$, forcing $u$ to be $a$. From then until the flip of $v$, both $v$ and $z$ are $a$, preventing $u$ from becoming $b$. This is a contradiction. Fixed exterior sites cause no exception, as they never switch.

Immediately after $v$ flips all four corners have color $b$. Each has two neighbors in the square, so the four colors are permanent.

[Lock.lean](Lock.lean) checks this local argument. With the new color represented by true, it proves that the implication from $u$ being true to $z$ being true persists through every sequence of updates of those two sites while $v,w$ stay false and true respectively. It also checks the two votes at the ends of the interval and the protection by two matching neighbors. Run `lake env lean Lock.lean` in the same Lean 4.33.1 environment as [Part I](TorusLimits.md).

It follows that **every flip except possibly one on the first ring of its site is permanent**. For a flip without the preceding certificate, at least three supporting neighbors have been $b$ throughout the old spell. This spell could not have begun by a flip into $a$, which would have required at least three $a$ neighbors then. Thus the spell began at time zero and $v$ was unstable throughout, so this is its first ring. In particular no site flips more than twice.

## 2. Late flips force an unanchored path

Write $T=10\log r$, $H=r/100$ and $\Delta=20\log r$, considering only sufficiently large $r$. With probability tending to one every site has rung by $T$, and no interval in $[T,H]$ of length greater than $\Delta$ is free of rings at any given site. For the latter, require a ring at each site in each full grid interval of length $\Delta/2$ starting from $T$. A union bound over $O(r^3)$ site-interval pairs suffices.

Suppose some site flips after $H$. Trace that flip backwards to the beginning of its final uninterrupted unstable interval before the flip, truncating the interval at $T$. If this beginning is later than $T$, a neighboring flip made the site unstable. It was in the same direction, since only a change toward the new majority can create it. Repeat from that neighboring flip. All flips after $T$ are permanent by Section 1. Thus the chain has distinct vertices, all of the same color at $T$, and it ends backwards at $T$. Consecutive intervals abut, and there is no ring of the corresponding site in the interior of its interval. Intersecting them with $[T,H]$ shows there are at least $(H-T)/\Delta>\sqrt r$ vertices. This uses no clock bound after $H$.

For a fixed color consider the graph induced by the vertices of that color at $T$ which later flip. Each component is a tree, because a monochromatic cycle is permanent. It has at most one edge to a site of that same color at $T$ that never flips thereafter. Two such edges, together with the tree path joining them, would give a monochromatic path between permanently fixed endpoints, or a cycle if the endpoints coincide. Every internal site would be protected by its two neighbors on the path. This includes the case of two distinct fixed neighbors of a single tree vertex.

Partition $V$ into disjoint two-by-two blocks. For each color call an initially monochromatic block of that color an **anchor**. All its sites are permanent. Put $L=\lceil r^{1/5}\rceil$ and use the square $U(x,d)=V\cap\{y:\|y-x\|_\infty\le d\}$. In the tree containing the long chain, choose a chain vertex $x$ farther than $2L$ from the possible unique tree endpoint of the attachment edge. This is possible since $(4L+1)^2=o(\sqrt r)$. The chain cannot fit inside $U(x,L)$ either. Following it from $x$ until its first exit in a direction that exits gives a monochromatic path to distance $L$.

The component of $x$ in its color at $T$, **restricted to $U(x,L)$**, cannot leave the tree, as the only possible attachment was excluded. Consequently it reaches distance $L$ and has no vertex belonging to an anchor. We will bound the probability of this event uniformly over deterministic $x$ and both colors, which avoids conditioning on the choice of chain.

## 3. An adaptive query estimate

Here is the elementary probability inequality used in the proof. Consider independent random blocks of bits, favoring a specified color in the coordinate order. Let $f$ be an increasing zero-one function of the blocks. Some blocks can already be fixed, with the remaining ones independent and each having probability $p$ of being entirely the favored color. An algorithm adaptively reveals previously unseen whole blocks, choosing each next query and whether to stop using only what it already knows. It makes at most $M$ new queries. It need not determine $f$.

Let $K$ count the newly queried blocks such that $f=0$ but setting that block to the all-favored value, with everything else unchanged, makes $f=1$. Then

$$
 p\,\mathbb E K\ \le\ \sqrt{M p(1-p)}. \tag{1}
$$

To prove this, write $Q_j$ for the indicator that fresh block $j$ is queried, and $X_j$ for its all-favored indicator. Let $S=\sum_j Q_j(X_j-p)$. This is a sum of at most $M$ centered martingale differences in query order, padding with zeros after stopping. Hence $\mathbb E S^2\le Mp(1-p)$. On holding all inputs except block $j$ fixed, $Q_j$ is fixed too, since the decision ever to read this block cannot depend on its unseen contents. With $f_j^+$ the function after forcing this block to the maximum,

$$
 \mathbb E[f Q_j(X_j-p)\mid\text{other blocks}]
 =p Q_j\mathbb E[f_j^+-f\mid\text{other blocks}].
$$

Monotonicity makes the difference exactly the indicator in the definition of $K$ before multiplying by $Q_j$. Summing gives $p\mathbb E K=\mathbb E[fS]$. Cauchy–Schwarz proves (1). The argument is valid conditionally on any already revealed deterministic region of blocks.

**Formal check for the fair case.** [Queries.lean](Queries.lean) proves this bound for a deterministic search on independent uniform 16-letter blocks. Each new address must depend only on previously read values, with no repeats. The proofs use the scaled score $16S$ and finite sums. In fact, since $\mathbb E S=0$, using $2f-1$ gives $2p\mathbb E K\le\sqrt{Mp(1-p)}$. The theorem `BlockSearch.Search.stage_bound` checks the resulting estimate

$$
 4 k^2\Pr(A)^2\le15M
$$

for any event $A$ on which at least $k$ queried blocks are upward pivotal. Use the same Lean command as for `Lock.lean`, substituting `Queries.lean`.

The file also checks conditioning and iteration. In `Search.ExposedStage` the surviving inputs at a stage are put in bijection with pairs of a past label and an unrestricted string of fresh letters. For a fixed region revealed at the preceding stage, the labels are the possible assignments on that region for which all preceding events hold. Each label may have its own search and increasing target. `Search.conditional_stage` and `Search.iterate_stages` prove that the surviving fraction after $B$ stages is at most $\delta^B$ if $k>0$, $\delta\ge0$ and $15M\le(2k\delta)^2$ at each stage. The verification that the geometric search below realizes this finite model, including its query budget and pivotal count, is on paper.

## 4. Exploring a snapshot in concentric squares

Condition on clocks through $T$. Except for a clock event of probability $o(1)$, **all** the colors at $T$ depend only on initial bits within distance $D=\lceil 300\log r\rceil$ of their sites and the fixed clocks and boundary. Indeed the probability of a time-ordered path of $D$ rings ending at any site by $T$ is bounded by

$$
 4r^2\,4^D T^D/D!\le 4r^2(4eT/D)^D=o(1).
$$

As in Part I, repeated sites cause no difficulty by Poisson factorial moments. Outside this exceptional clock event, the snapshot is exactly computable by local queries. With either color favored, the indicator of that color at a site is increasing in the corresponding initial indicators, by the majority-of-five update. The initial blocks remain independent after conditioning on clocks.

Fix $x$, a color, and one boundary condition. Take $B=40$ and $d_i=\lfloor iL/B\rfloor$ for $0\le i\le B$. Let $C_i$ be the component of $x$ in the specified snapshot color using paths inside $U(x,d_i)$, empty if the root is the other color. Let $f_i$ be the event that some vertex of $C_i$ belongs to an anchor of this color. This is increasing. The entire two-by-two block need not lie in the restricted box.

Write $E_i$ for the event that $C_i$ reaches distance $d_i$ and $f_i=0$. Reaching distance $L$ without an anchor implies every $E_i$ for $1\le i\le B$, by taking path prefixes. At the end of stage $i$, fully expose all initial blocks touching $U(x,d_i+D)$. These bits determine $E_i$. Start by exposing the analogous region at $i=0$.

Consider stage $i$ conditionally on **any** realization of the previous full exposure. All other blocks are still independent, with $p=1/16$. Explore $C_i$ by breadth-first search, testing a vertex's color by reading blocks meeting its radius-$D$ neighborhood as necessary. Also ensure its own block is read when a vertex is discovered. Stop this search at exhaustion or on discovering

$$
 k=\lfloor L/(4B)\rfloor
$$

vertices at distance strictly greater than $d_{i-1}+D+2$ from $x$. Call these exterior discoveries. Their blocks were wholly unqueried at stage start. On $E_i$ there are at least $k$ of them for large $r$, since a path to $d_i$ visits each intermediate radius and $D=o(L)$.

The number of fresh queries **up to this stop** is at most

$$
 M\le C L(D+1)^3.
$$

In fact tests inside radius $d_{i-1}$ cost no fresh blocks. Between that radius and the exterior cutoff, plus one extra layer, there are $O(L(D+1))$ possible sites. Tests farther out can only be requested by the at most $k$ exterior discoveries already made, with at most four neighbors per discovery. Each test costs $O((D+1)^2)$ blocks. This estimate includes searches of failed neighbors. The later full exposure is separate from the stopped search.

On $E_i$, at least $k/4$ distinct fresh queried blocks are pivotal in (1) for $f_i$. Indeed each contains a discovered vertex, and setting the block to the favored color preserves the entire path to it by monotonicity and creates an anchor there. Equation (1) therefore gives, uniformly in the past,

$$
 \Pr(E_i\mid\text{previous full exposure, clocks})
 \le \frac{4\sqrt{M p(1-p)}}{pk}
 \le C_B (D+1)^{3/2}/\sqrt L .
$$

The estimate uses the actual $f_i$ even if the stopped search has not determined it. Fully exposing the stage afterwards makes this and all earlier events measurable for the next conditional bound. Iterating and taking a union bound over at most $4r^2$ roots, two colors and two evolutions gives a bound of order

$$
 r^2\left(C_B (D+1)^{3/2}/\sqrt L\right)^{40}
 =O(r^{-2}(\log r)^{60})=o(1).
$$

By Section 2, with probability tending to one both evolutions have finished flipping by $H$.

## 5. Conclusion

A discrepancy in the central square by time $H$ requires a chronological path from outside $V$ of at least $h=r/2$ rings. Its probability is bounded by $4r^2(4eH/h)^h=o(1)$. Thus with probability tending to one the central bits agree at $H$ and there are no subsequent flips. We have proved $q_r\to0$, completing (H). The finite criterion, covariance argument, independent blocks and ratio calculation in [Part I](TorusLimits.md) now give the theorem.

**Extension.** For any fixed iid density strictly between zero and one the same proof works with the all-favored probabilities equal to the respective fourth powers of the two color densities. In particular the exponential last-flip tail in Part I holds at every such density. The endpoints are constant. The centering formulas in the stated Gaussian result use the fair case.

## Context and scope

[Amir and Baldasso, page 4](https://arxiv.org/pdf/1902.03349#page=4) discuss the conjectured exponential speed of fixation. See also [Alves and Baldasso, Remark 1.8](https://arxiv.org/pdf/1912.06524#page=4). The proof above uses neither subcriticality of a snapshot nor an assumption about the critical density. The restricted connection to an initially frozen block is central to the query estimate.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol independently reviewed the flip argument and the adaptive exposure estimate. A separate GPT-6.3 Astra review covered both parts. [Part I](TorusLimits.md) credits the prior project discussion and records a separate statistical experiment and limited Lean checks. Independent scrutiny of the mathematical proof is welcome.
