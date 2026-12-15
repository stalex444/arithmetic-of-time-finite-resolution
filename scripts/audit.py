"""Check packaging, calculate the example exactly and diagnose three witnesses.
Run with Python 3.9+ from anywhere. No third-party libraries or Lean installation needed.
The Lean build and comparator independently check the formal results.
"""
from pathlib import Path
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from hashlib import sha256
import re, json

root = Path(__file__).resolve().parents[1]
def read(name):
    return (root/name).read_text(encoding='utf-8')
challenge = read('Challenge.lean')
assert challenge.startswith(read('Resolution/Defs.lean'))
cfg = json.loads(read('comparator.json'))
expected = [s.removeprefix('Resolution.') for s in cfg['theorem_names']]
assert re.findall(r'^theorem (\w+)', challenge, re.M) == expected
assert challenge.count('  sorry') == len(expected)
for name in expected:
    raw = challenge.split('theorem '+name,1)[1].split(' := by',1)[0]
    proof = {'threshold':'Resolution/Reading.lean','eventually_false':'Resolution/Eventual.lean','cubic_exact_gap':'Resolution/Clock.lean'}.get(name,'Solution.lean')
    assert ('theorem '+name+raw+' := by') in read(proof)
for path in root.rglob('*.lean'):
    if '.lake' in path.parts or path.name=='Challenge.lean':
        continue
    code = path.read_text(encoding='utf-8')
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',code), str(path)
    for module in re.findall(r'^(?:public )?import ((?:Resolution|CoincidenceCount|Solution)\b[.\w]*)', code, re.M):
        assert (root/(module.replace('.','/')+'.lean')).is_file(), module
print('Definitions, five statements, local imports and source scan passed.')
bound=7*81*F(885,1000)**100
assert bound<F(2805,1000000)
print('100 digits, m=81. Exact rational bound as a percentage:',format(float(100*bound),'.12f'))
getcontext().prec = 76
for row,k,poly in [(4,5,lambda x:x**3-x**2-1),(5,13,lambda x:x**3-x-1),(6,81,lambda x:x**4-x**3-1)]:
    a,b=D(1),D(2)
    for _ in range(230):
        x=(a+b)/2
        if poly(x)>0: b=x
        else: a=x
    code=read('Resolution/S%d.lean'%row)
    words = re.findall(r'let [uv] : Word (\d+) := !\[([01,]+)\]', code)
    assert len(words)==2
    def val(word):
        n,raw=word
        bits=raw.split(',')
        assert len(bits)==int(n)
        return sum(int(d)*x**(i+1) for i,d in enumerate(bits))
    u,v=map(val,words)
    assert 0 < (k-1)*(u-v) < 1 <= k*(u-v)
    if row==5:
        assert abs((u-v)*x**9-1)<D('1e-60')
        print("rho^9 and the length-17 normalized gap",format(x**9,'.13f'),format(x**-26,'.15f'))
    print('Row' ,row,'length',words[0][0],'scaled gap',format(u-v,'.15f'),'K',k)
if (root/'SHA256SUMS').exists():
    lines=read('SHA256SUMS').splitlines()
    for line in lines:
        digest,filename=line.split('  ',1)
        assert sha256((root/filename).read_bytes()).hexdigest()==digest, filename
    print('Verified',len(lines),'SHA-256 digests.')
