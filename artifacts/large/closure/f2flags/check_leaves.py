"""Archive and verify the finite-field rectangular leaves for odd square costs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import gzip
import json
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PERMINOV = 'https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/f70078cd9d1674cbc9c27e71011d4d6dff771d40/schemes/results/'
CATALOG = 'https://raw.githubusercontent.com/solven-eu/matmulcatalog/4a63ff16e773b190b96f4ea067d9ffb7867e4b49/src/main/resources/schemes/known/section5/'
URLS = [CATALOG+'4x4x5-r60-flips_mod2-e7a8ee8.json',
        PERMINOV+'naive_addition_reduced_ZT/4x5x5_m76_c528_ZT.json',
        PERMINOV+'naive_addition_reduced_ZT/5x5x5_m93_c843_ZT.json',
        PERMINOV+'ZT/13x13x14_m1511_ZT.json', PERMINOV+'ZT/13x14x14_m1614_ZT.json',
        PERMINOV+'ZT/14x14x15_m1798_ZT.json', PERMINOV+'Z/14x15x15_m1892_Z.json']


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def verify(shape, rows):
    a,b,c = shape
    table = [[0]*(b*c) for _ in range(a*b)]
    for left,right,out in rows:
        assert left.bit_length()<=a*b and right.bit_length()<=b*c and out.bit_length()<=a*c
        js = list(set_bits(right))
        for i in set_bits(left):
            for j in js:
                table[i][j] ^= out
    for ua, row in enumerate(table):
        for vb,actual in enumerate(row):
            expect = 1 << ((ua//b)*c+vb%c) if ua%b==vb//c else 0
            assert actual == expect, (shape,ua,vb)
    return len(rows)


def source(url):
    path = HERE/'leaves'/(url.rsplit('/',1)[1]+'.gz')
    path.parent.mkdir(exist_ok=True)
    if path.exists():
        raw = gzip.decompress(path.read_bytes())
    else:
        with urlopen(url,timeout=80) as conn:
            raw = conn.read()
        path.write_bytes(gzip.compress(raw,mtime=0))
    data = json.loads(raw)
    shape = data['n']
    a,b,c = shape
    def pack(vec):
        assert all(type(x) is int for x in vec)
        return sum((x%2) << i for i,x in enumerate(vec))
    rows = []
    for u,v,w in zip(data['u'],data['v'],data['w'], strict=True):
        assert tuple(map(len,(u,v,w)))==(a*b,b*c,c*a)
        mask = pack(w)
        out = sum(1 << ((i%a)*c+i//a) for i in set_bits(mask))
        rows.append((pack(u),pack(v),out))
    assert verify(shape,rows)==data['m']
    return dict(shape=shape,rank=len(rows),signed_integer_coefficients_reduced_mod_2=True,
                checked_coefficients=(a*b*c)**2,url=url,sha256=sha256(raw).hexdigest(),
                file=path.relative_to(HERE).as_posix())


def local(shape,path,rows):
    a,b,c=shape
    return dict(shape=shape, rank=verify(shape,rows), checked_coefficients=(a*b*c)**2,
                file=path.relative_to(ROOT).as_posix(), sha256=sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':
    with ThreadPoolExecutor(5) as executor:
        results = list(executor.map(source,URLS))
    path=ROOT/'small/walk7/245.txt'
    rows=[tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    results.append(local([7]*3,path,rows))
    for n,rank in [(13,1402),(15,2008)]:
        path=ROOT/f'search/crop/recursive15/{n}x{n}x{n}-r{rank}.json.gz'
        rows=[tuple(map(int,t)) for t in json.loads(gzip.decompress(path.read_bytes()))]
        results.append(local([n]*3,path,rows))
    (HERE/'leaf_audit.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    print([(r['shape'],r['rank']) for r in results])
