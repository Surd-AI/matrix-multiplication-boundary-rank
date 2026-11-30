using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Numerics;
using System.Threading.Tasks;

public static class CheckLeaf {
    private static bool Edge(int flags,bool row,bool col) {
        return (!row && !col) || (flags & (row && col ? 4 : row ? 1 : 2)) != 0;
    }
    private static bool Accept(int tag,int n,int i,int j,int k) {
        bool x=i==n-1,y=j==n-1,z=k==n-1;
        return Edge(tag,x,y) && Edge(tag>>3,y,z) && Edge(tag>>6,x,z);
    }
    private static ushort[] Read(BinaryReader rd,bool[] allowed,int[][] transform) {
        int count=rd.ReadUInt16();
        if(count==0) throw new InvalidDataException("zero factor");
        var bits=new ulong[(allowed.Length+63)/64];
        int prev=-1;
        for(int i=0;i<count;i++) {
            int v=rd.ReadUInt16();
            if(v<=prev || v>=allowed.Length || !allowed[v]) throw new InvalidDataException("factor outside mask or not sorted");
            foreach(int a in transform[v])bits[a>>6]^=1ul<<(a&63);
            prev=v;
        }
        var arr=new List<ushort>();
        for(int i=0;i<bits.Length;i++)for(ulong x=bits[i];x!=0;x&=x-1)
            arr.Add((ushort)(64*i+BitOperations.TrailingZeroCount(x)));
        return arr.ToArray();
    }
    private struct Word { public int index; public ulong value; }
    public static long Verify(string path,int n,int rank,int tag) {
        int size=n*n,stride=(size+63)/64;
        var allowable=new[]{new bool[size],new bool[size],new bool[size]};
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) for(int k=0;k<n;k++)
            if(Accept(tag,n,i,j,k)) { allowable[0][n*i+j]=true; allowable[1][n*j+k]=true; allowable[2][n*i+k]=true; }
        var byA=new List<int>[size];
        // On each edge axis use the same invertible bidiagonal basis change T.
        // It preserves the interior/boundary partition and makes long repeated lines sparse.
        // The transformed equality tensor on a wire has coefficient (T*T^T)[a,b].
        var T=new int[n][];
        for(int i=0;i<n;i++)T[i]=i==0 || i==(n-1)/2 || i==n-1?new[]{i}:new[]{i-1,i};
        var G=new bool[n,n];
        foreach(int[] v in T)foreach(int a in v)foreach(int b in v)G[a,b]=!G[a,b];
        var neighbors=new List<int>[n];
        for(int i=0;i<n;i++){neighbors[i]=new List<int>();for(int j=0;j<n;j++)if(G[i,j])neighbors[i].Add(j);}
        var transform=new int[size][];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++) {
            var ids=new List<int>(4);
            foreach(int a in T[i])foreach(int b in T[j])ids.Add(a*n+b);
            transform[i*n+j]=ids.ToArray();
        }
        for(int i=0;i<size;i++) byA[i]=new List<int>();
        var B=new Word[rank][];
        var C=new ushort[rank][];
        using(var stream=File.OpenRead(path))
        using(var gz=new GZipStream(stream,CompressionMode.Decompress))
        using(var buf=new BufferedStream(gz,131072))
        using(var rd=new BinaryReader(buf)) {
            for(int t=0;t<rank;t++) {
                foreach(ushort a in Read(rd,allowable[0],transform)) byA[a].Add(t);
                var words=new ulong[stride];
                foreach(ushort b in Read(rd,allowable[1],transform)) words[b>>6]|=1ul<<(b&63);
                var compact=new List<Word>();
                for(int i=0;i<stride;i++) if(words[i]!=0)compact.Add(new Word{index=i,value=words[i]});
                B[t]=compact.ToArray();
                C[t]=Read(rd,allowable[2],transform);
            }
            if(rd.BaseStream.ReadByte()!=-1)throw new InvalidDataException("trailing bytes");
        }
        Parallel.For(0,size,new ParallelOptions{MaxDegreeOfParallelism=4},a=>{
            var coeff=new ulong[size*stride];
            foreach(int t in byA[a])foreach(ushort c in C[t])foreach(Word w in B[t])coeff[c*stride+w.index]^=w.value;
            int i=a/n,j=a%n;
            foreach(int h in neighbors[i])foreach(int l in neighbors[j])
                for(int k=0;k<n;k++)if(Accept(tag,n,i,j,k))foreach(int s in neighbors[k]){
                    int b=l*n+s,c=h*n+k;coeff[c*stride+(b>>6)]^=1ul<<(b&63);
                }
            foreach(ulong w in coeff)if(w!=0)throw new InvalidDataException("nonzero Brent residual at input "+a);
        });
        return (long)size*size*size;
    }
}
