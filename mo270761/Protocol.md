# Prespecified test for the torus majority problem

[MO 270761](https://mathoverflow.net/questions/270761/torus-graph-dynamics) asks whether the terminal number of ones and the final-to-initial ratio become Gaussian after standardization. The proposed sufficient condition for both is a finite probability $q<1/9$ defined below. This file records the choices before collecting a new test sample.

**Status.** This is a statistical test. It cannot certify the deterministic probability inequality. A replay verifies the computation on the recorded bits. It does not certify their randomness.

## Event

Use a square with 32 rows and 32 columns of independent fair bits. Make identical copies and fix the surrounding sites permanently to zero for the lower copy and one for the upper copy. Each vertex sees its four axial neighbors. Update by strict majority and preserve the current bit on a tie. Use one rate-one Poisson clock per site shared between copies. Equivalently, select uniformly among the sites that would change in at least one copy, updating both at the chosen site. Continue until both are stable. A trial is bad if their terminal states disagree anywhere in rows 8 through 23 and columns 8 through 23 using zero-based indices. Let $q$ denote the probability of a bad trial under ideal independent fair bits and clock choices.

Width 16 for the inner square was selected after exploratory simulations with the separate deterministic SplitMix64 program [Box.cs](Box.cs). These simulations are excluded from the test. The threshold follows from covering the lattice by inner squares, bounding each using shared interior clocks, and following the last exits of a path of bad squares from successive radius-one neighborhoods. There are at most 12 choices for the first exit and nine for each subsequent one. The selected events use disjoint boxes.

## Fixed rule

Use the first **2,048** fresh trials produced by [finite_test.py](finite_test.py) with Python 3.11 or later. Record the outcome regardless of success. At most **eight** bad trials counts as a pass. More than eight is inconclusive. The sample size and cutoff are fixed, with no second sample and no early stopping.

Under the null hypothesis $q\ge1/9$, with genuinely independent random inputs, the probability of a pass is at most

$$
 \frac{\sum_{k=0}^8 \binom{2048}k 8^{2048-k}}{9^{2048}} < 10^{-90}.
$$

This is a one-sided binomial error bound, attained before the strict inequality at $q=1/9$ by monotonicity. The comparison uses integers. It is not a posterior probability, and it does not cover implementation errors or imperfections in a random source.

## Transcript

The collection command is `python -IB finite_test.py --draw`. It creates a new file named `trial.bits` exclusively. Fresh bytes come from Python's operating-system randomness interface in 4,096-byte chunks, recorded before use. The random stream is dedicated to this public experiment. Publish the entire file including the unused end of its last chunk. If interrupted, retain the original stream, record the incident and disclose any recovery. Do not silently repeat the test.

For replay run `python -IB finite_test.py` without the draw flag. Read each byte least significant bit first, without padding between fields or trials. The initial 1,024 bits of each trial fill the sites in row-major order. If $s>0$ sites are active in at least one copy, use $\lceil\log_2 s\rceil$ bits as a little-endian integer. Reject values at least $s$ and try the same width again. Use the accepted zero-based rank in the row-major active list. With $s=1$ the rank is zero and consumes no bits.

An independent implementation, [Replay.cs](Replay.cs), reconstructs the active list from scratch at every step. Compile it as a console program and pass it the transcript path. Trial indices in both reports start at one.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.2 Sol reviewed the probability argument. GPT-6.1 Terra implemented the exploratory simulator and the independent replay.
