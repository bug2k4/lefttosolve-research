using System;
using System.IO;
using System.Security.Cryptography;

// Independent, full-rescan replay of a little-endian bit transcript.
class Replay {
    const int Side = 32, N = Side * Side, Margin = 8, Width = 16;
    sealed class Bits {
        readonly byte[] data;
        public long Used;
        public Bits(byte[] bytes) { data = bytes; }
        public int Read(int count) {
            int value = 0;
            for (int k = 0; k < count; k++) {
                if (Used >= (long)data.Length * 8) throw new EndOfStreamException("Transcript exhausted at bit " + Used);
                value |= ((data[(int)(Used >> 3)] >> (int)(Used & 7)) & 1) << k;
                Used++;
            }
            return value;
        }
        public int Rank(int count) {
            if (count < 1 || count > N) throw new Exception("Invalid active count");
            int bits = 0;
            while ((1 << bits) < count) bits++;
            int x;
            do { x = Read(bits); } while (x >= count);
            return x;
        }
    }
    static bool Changes(byte[] a, int i, int outside) {
        int row = i / Side, col = i % Side;
        int sum = (row == 0 ? outside : a[i-Side]) + (row == Side-1 ? outside : a[i+Side])
                + (col == 0 ? outside : a[i-1]) + (col == Side-1 ? outside : a[i+1]);
        return a[i] == 0 ? sum > 2 : sum < 2;
    }
    static bool Trial(Bits bits, ref long totalSteps) {
        byte[] lower = new byte[N], upper = new byte[N];
        int[] active = new int[N];
        for (int i = 0; i < N; i++) lower[i] = upper[i] = (byte)bits.Read(1);
        int flips = 0;
        while (true) {
            int count = 0;
            for (int i = 0; i < N; i++) {
                if (lower[i] > upper[i]) throw new Exception("Monotonicity failure");
                if (Changes(lower,i,0) || Changes(upper,i,1)) active[count++] = i;
            }
            if (count == 0) break;
            int site = active[bits.Rank(count)];
            bool a = Changes(lower,site,0), b = Changes(upper,site,1);
            if (!a && !b) throw new Exception("Inactive selection");
            if (a) { lower[site] ^= 1; flips++; }
            if (b) { upper[site] ^= 1; flips++; }
            if (lower[site] > upper[site]) throw new Exception("Monotonicity failure after update");
            // Total flips across both copies cannot exceed the maximum edge energy
            // of one copy: 2*side*(side-1) interior plus 4*side boundary edges.
            if (flips > 2 * Side * (Side - 1) + 4 * Side) throw new Exception("Energy bound exceeded");
            checked { totalSteps++; }
        }
        for (int row = Margin; row < Margin + Width; row++)
            for (int col = Margin; col < Margin + Width; col++)
                if (lower[row*Side+col] != upper[row*Side+col]) return true;
        return false;
    }
    static int Main(string[] args) {
        try {
            if (args.Length < 1 || args.Length > 2) { Console.Error.WriteLine("Usage: box-replay.exe path [trials]"); return 2; }
            int trials = args.Length == 2 ? int.Parse(args[1]) : 2048;
            if (trials <= 0) throw new ArgumentException("Trial count must be positive");
            byte[] data = File.ReadAllBytes(args[0]);
            string hash;
            using (SHA256 sha = SHA256.Create()) hash = BitConverter.ToString(sha.ComputeHash(data)).Replace("-", "").ToLowerInvariant();
            Bits bits = new Bits(data); long steps = 0; int bad = 0;
            Console.Write("bad_indices=");
            for (int trial = 1; trial <= trials; trial++) {
                if (Trial(bits, ref steps)) { if (bad++ > 0) Console.Write(","); Console.Write(trial); }
            }
            Console.WriteLine();
            Console.WriteLine("trials={0} bad={1} joint_steps={2} bits_consumed={3} sha256={4}", trials, bad, steps, bits.Used, hash);
            return 0;
        } catch (Exception e) { Console.Error.WriteLine(e); return 1; }
    }
}
