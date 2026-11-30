// Verify a binary bilinear certificate by reconstructing all B coordinates of each (A,C) slice.
using System;
using System.Collections.Generic;
using System.IO;
using System.Threading.Tasks;

public static class CheckSquare {
    private static ushort[] Support(BinaryReader reader, int count) {
        ushort[] result = new ushort[reader.ReadUInt16()];
        var seen = new HashSet<ushort>();
        for (int k = 0; k < result.Length; ++k) {
            ushort x = reader.ReadUInt16();
            if (x >= count || !seen.Add(x)) throw new InvalidDataException("invalid support");
            result[k] = x;
        }
        if (result.Length == 0) throw new InvalidDataException("empty factor");
        return result;
    }

    private struct Segment {
        public int Word;
        public ulong Bits;
    }

    public static long Verify(string path, int n, int rank) {
        int count = checked(n * n), stride = (count + 63) / 64;
        if (count > 65536) throw new ArgumentOutOfRangeException("n");
        var byA = new List<int>[count];
        for (int i = 0; i < count; ++i) byA[i] = new List<int>();
        var middle = new Segment[rank][];
        var outputs = new ushort[rank][];
        using (var input = new BinaryReader(File.OpenRead(path))) {
            if (input.ReadInt32() != n || input.ReadInt32() != rank) throw new InvalidDataException("header");
            for (int t = 0; t < rank; ++t) {
                foreach (ushort a in Support(input, count)) byA[a].Add(t);
                var words = new ulong[stride];
                foreach (ushort b in Support(input, count)) words[b >> 6] |= 1UL << (b & 63);
                var nonzero = new List<Segment>();
                for (int i = 0; i < stride; ++i)
                    if (words[i] != 0) nonzero.Add(new Segment { Word = i, Bits = words[i] });
                middle[t] = nonzero.ToArray();
                outputs[t] = Support(input, count);
            }
            if (input.BaseStream.Position != input.BaseStream.Length) throw new InvalidDataException("trailing bytes");
        }
        Parallel.For(0, count, new ParallelOptions { MaxDegreeOfParallelism = 4 }, a => {
            var actual = new ulong[count * stride];
            foreach (int t in byA[a])
                foreach (ushort c in outputs[t])
                    foreach (Segment word in middle[t]) actual[c * stride + word.Word] ^= word.Bits;
            for (int k = 0; k < n; ++k) {
                int b = (a % n) * n + k, c = (a / n) * n + k;
                actual[c * stride + (b >> 6)] ^= 1UL << (b & 63);
            }
            foreach (ulong word in actual)
                if (word != 0) throw new InvalidDataException("nonzero residual at A coordinate " + a);
        });
        return (long)count * count * count;
    }
}
