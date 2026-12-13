using System;
using System.Diagnostics;

// Coupled strict-majority dynamics, with constant boundary conditions 0 and 1.
class Box {
    sealed class Rng {
        ulong state;
        public Rng(ulong seed) { state = seed; }
        public ulong Next() {
            unchecked {
                ulong z = (state += 0x9E3779B97F4A7C15UL);
                z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
                z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
                return z ^ (z >> 31);
            }
        }
        public int Below(int n) {
            ulong bound = (ulong)n;
            ulong threshold = unchecked(0UL - bound) % bound;
            ulong x;
            do { x = Next(); } while (x < threshold);
            return (int)(x % bound);
        }
    }
    sealed class Trial {
        readonly int side, n;
        readonly byte[] lo, hi;
        readonly int[] list, index;
        readonly Rng rng;
        readonly bool verify;
        int count;
        long flips;
        public Trial(int r, Rng random, bool check) {
            side = checked(2*r); n = checked(side*side); rng = random; verify = check;
            lo = new byte[n]; hi = new byte[n]; list = new int[n]; index = new int[n];
            ulong bits = 0;
            for (int i=0; i<n; i++) {
                if ((i & 63) == 0) bits = rng.Next();
                lo[i] = hi[i] = (byte)((bits >> (i & 63)) & 1);
                index[i] = -1;
            }
            for (int i=0; i<n; i++) Refresh(i);
        }
        bool Changes(byte[] a, int i, int boundary) {
            int x = i % side, y = i / side;
            int sum = (x > 0 ? a[i-1] : boundary) + (x+1 < side ? a[i+1] : boundary)
                    + (y > 0 ? a[i-side] : boundary) + (y+1 < side ? a[i+side] : boundary);
            return a[i] == 0 ? sum > 2 : sum < 2;
        }
        void Refresh(int i) {
            bool active = Changes(lo,i,0) || Changes(hi,i,1);
            int p = index[i];
            if (active && p < 0) { index[i]=count; list[count++]=i; }
            else if (!active && p >= 0) {
                int last = list[--count]; list[p] = last; index[last] = p; index[i] = -1;
            }
        }
        void Check() {
            int actual=0;
            for (int i=0; i<n; i++) {
                if (lo[i] > hi[i]) throw new Exception("Monotonicity failed");
                bool active = Changes(lo,i,0) || Changes(hi,i,1);
                if (active) actual++;
                if (active != (index[i] >= 0)) throw new Exception("Active set mismatch");
                if (index[i] >= 0 && list[index[i]] != i) throw new Exception("Reverse index mismatch");
            }
            if (actual != count) throw new Exception("Active count mismatch");
        }
        public bool Run(int r) {
            if (verify) Check();
            while (count != 0) {
                int i = list[rng.Below(count)];
                bool a = Changes(lo,i,0), b = Changes(hi,i,1);
                if (!a && !b) throw new Exception("Selected stable site");
                if (a) { lo[i] ^= 1; flips++; }
                if (b) { hi[i] ^= 1; flips++; }
                if (lo[i] > hi[i]) throw new Exception("Monotonicity failed");
                // Each flip decreases its copy's disagreement energy by at least 2.
                // Each copy initially has at most 2*side*(side-1)+4*side edges.
                if (flips > 2L * side * (side-1) + 4L * side) throw new Exception("Energy bound exceeded");
                int x=i%side, y=i/side;
                Refresh(i);
                if (x>0) Refresh(i-1); if (x+1<side) Refresh(i+1);
                if (y>0) Refresh(i-side); if (y+1<side) Refresh(i+side);
                if (verify) Check();
            }
            int margin=r/2;
            for (int y=margin; y<margin+r; y++) for (int x=margin; x<margin+r; x++)
                if (lo[y*side+x] != hi[y*side+x]) return true;
            return false;
        }
    }
    static int Main(string[] args) {
        try {
            if (args.Length < 3 || args.Length > 4) {
                Console.Error.WriteLine("Usage: Box.exe even-r trials seed [verify]"); return 2;
            }
            int r=int.Parse(args[0]), trials=int.Parse(args[1]); ulong seed=ulong.Parse(args[2]);
            bool verify=args.Length == 4 && args[3] == "verify";
            if (r <= 0 || (r & 1) != 0 || trials <= 0 || (args.Length == 4 && !verify)) throw new ArgumentException("Invalid arguments");
            Rng rng=new Rng(seed); int bad=0; Stopwatch sw=Stopwatch.StartNew();
            for (int i=0; i<trials; i++) if (new Trial(r,rng,verify).Run(r)) bad++;
            sw.Stop();
            Console.WriteLine("r={0} trials={1} seed={2} bad={3} probability={4:F6} seconds={5:F3} trials_per_second={6:F3} verify={7}", r,trials,seed,bad,(double)bad/trials,sw.Elapsed.TotalSeconds,trials/sw.Elapsed.TotalSeconds,verify);
            return 0;
        } catch (Exception ex) { Console.Error.WriteLine(ex); return 1; }
    }
}
