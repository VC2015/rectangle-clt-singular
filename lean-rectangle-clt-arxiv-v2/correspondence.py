"""Check source fingerprints and coverage. Mathematical interpretation is recorded in the statement map."""
import re,csv,hashlib,argparse
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--logs',type=Path,default=root)
parser.add_argument('--public-tex',type=Path,nargs=2,metavar=('MAIN','SUPPLEMENT'))
parser.add_argument('--v10-tex',type=Path,metavar='V10.tex')
args=parser.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
def statements(path,digest):
    assert sha(path.read_bytes())==digest,path
    s=path.read_text()
    d={}
    for m in re.finditer(r'\\begin\{(theorem|proposition|lemma|corollary)\}(.*?)\\end\{\1\}',s,re.S):
        k=(re.findall(r'\\label\{(.*?)\}',m[2]) or [m[2][:30]])[0]
        d[k]=(s.count('\n',0,m.start())+1,sha(re.sub(r'\s+','',m[2]).encode()))
    return d
tex=root/'paper/main.tex'
v11=statements(tex,'a6e5aa3c1fdf4d6799635419fa9224df748bbec64e113ab965a448127bc7c56e')
assert sha(tex.with_suffix('.pdf').read_bytes())=='c7eda6b2313f27ad91820a9cfc48d8a011ae6575a265ccc210e85875fd79724a'
assert len(v11)==len(re.findall(r'\\begin\{(?:theorem|proposition|lemma|corollary)\}',tex.read_text()))==33
baseline={r[0]:(int(r[1]),r[2]) for r in list(csv.reader((root/'V10-statement-digests.csv').open()))[1:]}
assert list(baseline)==list(v11)
assert all(v11[k][1]==baseline[k][1] for k in v11)
if args.v10_tex:
    assert statements(args.v10_tex,'5f23122aa3ce4d4577d0f6e14e2a2a1ee9009fb3f5815be731f2df0a2fb19dc9')==baseline
    print('Verified V10 source hash, lines and digests.')
print('All 33 normalized V11 statement bodies agree with V10.')
if args.public_tex:
    first,second=args.public_tex
    old={**statements(first,'e96aaf12ca782c94d70587f128b58a20d3ace8b31a8c324a3272b2b1d71677a2'),
         **statements(second,'5abda8831ac33ed91c2c8e3f628d8ef6ecb7437e7573a52efa7b112efb93a0bb')}
    print('Verified both public TeX source hashes and statement digests.')
rows=list(csv.reader((root/'Statement-map.csv').open()))[1:]
assert [r[1] for r in rows]==list(v11)
logs=[(args.logs/(n+'-audit.txt')).read_text() for n in ['previous','current','support']]
v1,cur,support=logs
route=(args.logs/'route-audit.txt').read_text()
logs.append(route)
expected_routes='appendix_H1 outer_supremum theorem_one theorem_one_factor_exists theorem_two corollary_one corollary_two corollary_three_bounded corollary_three_orlicz corollary_three_polynomial'.split()
assert re.findall(r'Verified V11 proof dependencies of SharpV9\.(\w+)\.',route)==expected_routes
hrows=list(csv.reader((root/'H-map.csv').open()))[1:]
assert len(hrows)==33
assert [r[1] for r in hrows if r[1]]==['H.'+str(i) for i in range(1,13)]
text=tex.read_text()
assert [r[4] for r in hrows if r[1]]==re.findall(r'\\label\{(eq:j\w+)\}',text)
deps=list(dict.fromkeys(k for r in hrows for k in r[6].split(', ')))
assert len(deps)==163
reject='regularization_integral integrated_drift face_score_fourth tilted_fourth sqrt_double_bound unified_error third_from_log_concavity'.split()
def names_in(s):return re.findall(r'SharpV9\.([\w.]+)',s)
def toarray(x):return x.split(':= #[',1)[1].split(']',1)[0]
code=(root/'CheckRoute.lean').read_text()
assert names_in(toarray(code.split('let targets')[1]))==expected_routes
assert names_in(toarray(code.split('let expected')[1]))==deps
assert names_in(toarray(code.split('let excluded')[1]))==reject
assert names_in(route.split('Superseded proof')[0])==deps
assert names_in(route.split('Superseded proof')[1].split('Verified V11')[0])==reject
for r in hrows:
    anchor=('\\label{'+r[4]+'}') if r[1] else r[4]
    assert text.count(anchor)==1
    ln=int(r[3])
    assert anchor in text.splitlines()[ln-1] and r[9]==sha(text.splitlines()[ln-1].encode()),r[4]
    ns,locs=r[6].split(', '),r[7].split(', ')
    assert len(ns)==len(locs)>0
    for k,loc in zip(ns,locs):
        m,i=loc.split('#L')
        line=(root/'SharpV9'/m).read_text().splitlines()[int(i)-1]
        assert line.split()[:2]==['theorem',k],loc
        assert re.search('^SharpV9\\.'+re.escape(k)+r'(?=[. {(:])',cur,re.M),k
    print(r[1] or 'Step '+r[0],r[5],'line',ln,'page',r[2])
print('All 12 numbered displays and 21 further proof passages in Appendix H have source anchors.')
print('Each of ten results uses all 163 listed declarations and excludes seven superseded declarations.')
for t in logs:
    assert not re.search(r'error:|sorryAx|Unexpected axiom|declaration uses .*sorry',t)
assert v1.count('checked against')==182
assert '825 V11 theorems checked.' in cur and '12 additional public declarations checked.' in support
targets=set(re.findall(r'@@(SharpV9\.[\w.]+)',(root/'AuditV11.lean').read_text().replace(chr(96)*2,'@@')))
assert len(targets)==825
names=(root/'modules.txt').read_text().splitlines()
assert len(set(names))==len(names)==178
assert {x.stem for x in (root/'SharpV9').glob('*.lean')}==set(names)
allth=set()
for i,n in enumerate(names):
    text=(root/'SharpV9'/(n+'.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|unsafe)\b|^\s*axiom\s',text,re.M),n
    assert all(j in names[:i] for j in re.findall(r'^import SharpV9\.(\w+)',text,re.M))
    ns=re.search(r'^namespace (\S+)',text,re.M)[1]
    allth.update(ns+'.'+v for v in re.findall(r'^theorem (\S+)',text,re.M))
assert targets==allth
assert all("SharpV9."+n in targets for n in deps)
for r in rows:
    tag=r[1]
    assert v11[tag]==(int(r[2]),r[12])
    assert r[6]==('New' if not r[13] else 'Same' if r[12]==r[13] else 'Changed')
    if args.public_tex:assert old.get(tag,(0,''))[1]==r[13],tag
    for name in r[7].split(', '):
        if name:assert 'RectangleCLTArxivV1.'+name+' checked against' in v1,name
    for name in r[8].split(', '):
        if name:assert 'SharpV9.'+name in targets,name
    for name in r[11].split(', '):
        assert name and re.search('^'+re.escape(name)+r'(?=[. {(:])',cur+'\n'+support,re.M),name
        assert name in targets or name+' checked against' in v1 or name in support,name
    print(r[0],tag,'line',r[2],r[9],r[11])
counts=Counter(r[6] for r in rows)
assert counts==Counter(Same=22,Changed=10,New=1)
print('33 named results mapped. Relative to public v1, 22 statement bodies are unchanged, 10 changed and one is new.')
print('All mapped endpoints have audited declarations and recorded types.')

import zipfile
with zipfile.ZipFile(root/'paper/Rectangle_CLT_arxiv-v2.zip') as z:
    assert z.namelist() == ['main.tex'] and z.read('main.tex') == tex.read_bytes()
hashes = (root/'build-report.txt').read_text()
for f in (root/'SharpV9').glob('*.lean'):
    assert sha(f.read_bytes()) + '  SharpV9/' + f.name in hashes
print('All 178 Lean modules match the recorded build. The submission ZIP contains only the matching main.tex.')
