// Count initial runs in Kimberling method B, seed 4. No dependencies outside .NET.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;

public static class InitialRuns
{
    // At stage t, a present x has count t + shift[x]. The shift is cumulative
    // reports minus birth stage, except for seed 4, whose initial count is one.
    // Store first[x] as birth stage + 1 so that absent entries remain zero.
    public static IEnumerable<string> Measure(int steps, int seconds, int stride)
    {
        if (steps < 1 || steps > 100000 || seconds < 1 || stride < 1)
            throw new ArgumentOutOfRangeException();
        const int cap = 1 << 25;
        int[] first = new int[1024], shift = new int[1024], incoming = new int[1024];
        int size = 1, high = 4, singleton = 1, nextMissing = 1;
        int best = 1, runnerUp = 0, leader = 4, longest = 1;
        int[] records = new int[steps + 1];
        int lastPassed = 0, maxDelay = 0, origin = 0;
        records[0] = 1;
        long mass = 0, skippedFirst = 0;
        first[4] = shift[4] = 1;
        Stopwatch watch = Stopwatch.StartNew();
        yield return "T,N,max_label,first_missing,initial_at_T,R_before_T,longest_through_T,maximum_count,second_count,leader,multiple_births,delay,record_stage,seconds";
        for (int t = 0; t < steps; ++t)
        {
            mass += singleton;
            int stage = t + 1;
            int bound = Math.Max(high, best);
            if (bound >= first.Length)
            {
                if (bound >= cap) throw new InvalidOperationException("label capacity reached");
                int length = Math.Min(cap, Math.Max(bound + 1, 2 * first.Length));
                Array.Resize(ref first, length);
                Array.Resize(ref shift, length);
                Array.Resize(ref incoming, length);
            }
            // Read all counts before applying any update.
            for (int x = 1; x <= high; ++x)
                if (first[x] != 0)
                    ++incoming[t + shift[x]];
            high = bound;
            best = runnerUp = 0;
            singleton = 0;
            for (int x = 1; x <= high; ++x)
            {
                int hits = incoming[x];
                if (hits != 0)
                {
                    if (first[x] == 0)
                    {
                        first[x] = stage + 1;
                        shift[x] = -stage;
                        ++size;
                        if (hits > 1) ++skippedFirst;
                    }
                    shift[x] += hits;
                    incoming[x] = 0;
                }
                if (first[x] == 0) continue;
                int value = stage + shift[x];
                if (value == stage - first[x] + 2)
                {
                    ++singleton;
                    if (value > longest) longest = value;
                }
                if (value > best)
                {
                    runnerUp = best;
                    best = value;
                    leader = x;
                }
                else if (value > runnerUp) runnerUp = value;
            }
            while (nextMissing <= high && first[nextMissing] != 0) ++nextMissing;
            records[stage] = best;
            while (records[lastPassed] <= Math.Max(4, runnerUp) && lastPassed < stage)
                ++lastPassed;
            if (best > 4 && best > runnerUp && stage - lastPassed > maxDelay)
            {
                maxDelay = stage - lastPassed;
                origin = lastPassed;
            }
            int root = (int)Math.Sqrt(stage);
            bool expired = watch.Elapsed.TotalSeconds >= seconds;
            if (stage == steps || expired || stage % stride == 0 ||
                (root * root == stage && (root <= 10 || root % 5 == 0)))
            {
                yield return string.Join(",", stage, size, high, nextMissing, singleton,
                    mass, longest, best, runnerUp, leader, skippedFirst, maxDelay, origin,
                    watch.Elapsed.TotalSeconds.ToString("F3", CultureInfo.InvariantCulture));
            }
            if (expired) yield break;
        }
    }
}
