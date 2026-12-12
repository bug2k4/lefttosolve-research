# Initial runs and record gaps through 100,000 stages

In the [seed-four sequence](https://oeis.org/A055180), a label starts an initial run if it first appears with count one. The run continues as long as its count increases by exactly one per step. The seed itself starts at stage zero. The [initial-run reduction by istamenkovic](https://github.com/lefttosolve2/open-math-agents/pull/274958) asks whether the number $R(T)$ of stage-label pairs in such runs, counting stages $0\le t<T$, satisfies

$$
\sup_{L\ge1} R(L^2)/L^3=\infty.
$$

The values below give a witness at $L=315$ for every integer threshold through 53. They say nothing conclusive about unboundedness. The related [waiting-time estimate](WaitingTimes.md) uses $W_2(T)$, which omits the seed and therefore equals $R(T)-4$ here for $T\ge4$.

| Stage $T$ | Labels $N_T$ | $R(T)$ | $R(T)/T^{3/2}$ | $R(T)/T^2$ | Longest run | Record delay |
|---:|---:|---:|---:|---:|---:|---:|
| 400 | 3,076 | 32,886 | 4.11075 | 0.205538 | 73 | 11 |
| 2,500 | 45,720 | 1,270,801 | 10.16641 | 0.203328 | 289 | 22 |
| 10,000 | 352,190 | 18,999,174 | 18.99917 | 0.189992 | 642 | 46 |
| 22,500 | 1,166,888 | 92,743,329 | 27.47950 | 0.183197 | 1,013 | 74 |
| 40,000 | 2,727,797 | 283,619,690 | 35.45246 | 0.177262 | 1,395 | 90 |
| 62,500 | 5,274,988 | 676,545,059 | 43.29888 | 0.173196 | 1,816 | 106 |
| 90,000 | 9,051,403 | 1,383,469,439 | 51.23961 | 0.170799 | 2,087 | 122 |
| 99,225 | 10,459,828 | 1,675,542,118 | 53.60727 | 0.170182 | 2,316 | 130 |
| 100,000 | 10,581,297 | 1,701,386,952 | 53.80258 | 0.170139 | 2,316 | 130 |

At stage 100,000 the least absent positive integer was **10,301,316** and the largest label was 10,641,238. There were 33,529 labels currently on initial runs. Across all births, 39,746 new labels started with more than one incoming report. The maximum and second counts were 10,641,414 and 10,620,996. The leader was label 1. The last row has a nonsquare horizon.

## How much can two counts certify?

Let $P(t)$ and $Q(t)$ be the largest two counts, counting ties separately. A value $v=P(t)>4$ has never been reported before step $t$, since any earlier producer would already have a strictly greater count. If $P(t)>Q(t+d)$, at most one label has reached $v$ by stage $t+d$. Every producer active at any of the earlier stages is still active then. The single producer that reported $v$ cannot report it a second time. Thus the new label $v$ has counts $1,\ldots,d+1$ at stages $t+1,\ldots,t+d+1$. The last of those counts is printed by stage $t+d+2$.

The table reports the greatest such $d$ with $t+d\le T$. The delay 130 was first attained from $t=98{,}572$ through stage 98,702. In contrast the longest run column measures counts reached in actual initial runs **through** $T$, including runs still in progress. Both maxima are cumulative. The two-count test gives a sufficient condition for coverage if the delays are unbounded. The [two-producer reduction by istamenkovic](https://github.com/lefttosolve2/open-math-agents/pull/275533) also allows a second producer and studies the resulting possible omission.

## Reproduction

Use [InitialRuns.cs](InitialRuns.cs) and [initial_runs.ps1](initial_runs.ps1) together with PowerShell 7 and its bundled C# compiler. In a fresh process run

```powershell
pwsh -NoProfile -File ./initial_runs.ps1 -Steps 100000 -Seconds 3600 -Stride 500
```

Check the final stage number, since the time limit returns the last completed stage. The computation here took about 30 minutes on one CPU thread. The arrays have a hard cap of $2^{25}$ slots each. At this horizon the three main arrays used $3\cdot2^{24}$ 32-bit entries, about 192 MiB excluding temporary allocations and runtime overhead.

The program stores each active count as a stage number plus an offset. First it builds the histogram of all old counts. Only then does it apply that histogram, using the stage increment to account for each old label being printed once. For a label first active at stage $b$, its current count is $t-b+1$ exactly when it is on its initial run. The two largest counts are both nondecreasing. A cursor can therefore retain the earliest record exceeding both four and the current runner-up, discarding records that can never qualify again.

Two runs, one before adding the record cursor, agreed on all 11 shared integer fields at 265 sampled stages. The cursor and counts were also compared at every stage through 400 with independent Python frequency tables and a search over all earlier records. This is a finite computation without a Lean certificate.

Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra. GPT-6.1 Terra reviewed the simulation and the record cursor.
