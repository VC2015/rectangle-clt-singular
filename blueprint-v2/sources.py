"""Read the statement ledger and check its pinned sources before rendering."""
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import sys, csv, re, hashlib, subprocess, json, os, tempfile
from html import escape
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'blueprint'))
from statement_math import Reference, MathBatch, statement_body
from build import dep_graph, slug, prose, ahref
TAG='arxiv-v2'
REV='9f41a96c1ec3720e2c9aa3b561b1a1ac98a300f5'
BASE='d54a236fd0d1579dd3770a46e05e1a120d1e26c8'
V='lean-rectangle-clt-arxiv-v2'
OLD='lean-rectangle-clt-arxiv-v1'
D=ROOT/V
TEX=D/'paper/main.tex'
PDF='Rectangle_CLT_arxiv-v2.pdf'
HOME='https://vc2015.github.io/rectangle-clt-singular/'
GH='https://github.com/VC2015/rectangle-clt-singular'
OUT=ROOT/'docs/blueprint-v2'
text=TEX.read_text()
def git(*args):
 return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def rows(fname):return list(csv.reader((D/fname).open()))[1:]
R=rows('Statement-map.csv')
H=rows('H-map.csv')
N=json.loads((HERE/'commentary.json').read_text())
assert list(N)==[a[0] for a in R]
if git('tag','--list',TAG):
 assert git('rev-parse','refs/tags/'+TAG+'^{}')==REV
assert git('rev-parse',REV+'^')==BASE
assert not git('diff','--name-only',REV,'--',V,OLD,'docs/'+PDF)
assert (D/'paper/main.pdf').read_bytes()==(ROOT/'docs'/PDF).read_bytes()
assert (D/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.19.0'
assert (D/'lean-toolchain').read_bytes()==(ROOT/OLD/'lean-toolchain').read_bytes()
locks={a['name']:a.get('rev') for a in json.loads((ROOT/OLD/'lake-manifest.json').read_text())['packages']}
assert locks['generic_chaining']=='b0db8f333413b3d0fc9e1e20825dc7bd4d7019fc'
assert locks['mathlib']=='c44e0c8ee63ca166450922a373c7409c5d26b00b'
subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],cwd=D,check=True)
subprocess.run([sys.executable,'correspondence.py'],cwd=D,check=True,stdout=subprocess.DEVNULL)
def auxmap(aux):
 aux=aux.replace("{{{M}}","{{M}")
 refs={k:[n,int(p)] for k,n,p in re.findall(r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}\{(\d+)\}',aux)}
 return dict(tex=sha(TEX),pdf=sha(D/'paper/main.pdf'),labels=refs)
def read_refs():
 f=HERE/'references.json'
 if '--refresh' in sys.argv:
  with tempfile.TemporaryDirectory() as tmp:
   work=Path(tmp)
   (work/'main.tex').write_bytes(TEX.read_bytes())
   for _ in range(3):
    subprocess.run(['pdflatex','-halt-on-error','-no-shell-escape','-interaction=nonstopmode','main.tex'],cwd=work,check=True,stdout=subprocess.DEVNULL)
   obj=auxmap((work/'main.aux').read_text())
   f.write_text(json.dumps(obj,indent=1)+'\n')
 obj=json.loads(f.read_text())
 assert obj['tex']==sha(TEX) and obj['pdf']==sha(D/'paper/main.pdf')
 return {k:Reference(n,PDF,p,'December revision') for k,(n,p) in obj['labels'].items()}
def span(match):
 return [text.count('\n',0,n)+1 for n in match.span()]
def statements():
 refs=read_refs()
 macros=re.findall(r'^\\newcommand\{\\[a-zA-Z]+\}(?:\[\d+\])?\{[^\n]*\}$',text.split(r'\begin{document}')[0],re.M)
 batch=MathBatch('\n'.join(macros))
 matches=list(re.finditer(r'\\begin\{(theorem|lemma|corollary|proposition)\}(?:\[([^\]]+)\])?\s*\\label\{([^}]+)\}.*?\\end\{\1\}',text,re.S))
 assert len(matches)==len(R)==33
 bodies,titles,spans={},{},{}
 for r,m in zip(R,matches):
  name=r[0]
  sp=span(m)
  assert r[1]==m[3] and int(r[2])==sp[0],name
  ref=refs[r[1]]
  assert ref.number==name.split()[1] and ref.page==int(r[3]),(name,ref)
  title=m[2] or 'An entropy bound for increments of the seeded path'
  tex=m[0] if m[2] else m[0].replace(r'\begin{proposition}',r'\begin{proposition}['+title+']',1)
  titles[name]=title
  spans[name]=sp
  bodies[name]=statement_body(tex,r[1],refs,batch)
 math=batch.render()
 for k,b in bodies.items():
  b=re.sub(r'@@MATH(\d+)@@',lambda m: math[int(m[1])],b)
  assert not re.search(r'@@MATH|\?\?|<merror|\\',b),k
  bodies[k]=b.replace('../'+PDF,HOME+PDF)
 print('Rendered',len(bodies),'statements with',len(math),'formulas')
 return bodies,titles,spans
if __name__=='__main__':statements()

def routes():
 names=['Lemma 2','Lemma A.1','Lemma B.1','Proposition 1','Lemma B.2','Proposition 1','Lemma B.3','Lemma B.4','Lemma B.5','Lemma C.1','Lemma 1','Lemma C.2','Corollary 2','Corollary 3','Lemma E.1','Lemma E.3','Lemma E.4','Lemma E.2','Lemma E.5','Lemma F.1','Theorem 3','Lemma F.2','Lemma F.3','Lemma G.1','Lemma G.2','Proposition H.1']
 spans=defaultdict(list)
 for n,m in zip(names,re.finditer(r'\\begin\{proof\}.*?\\end\{proof\}',text,re.S),strict=True):
  spans[n].append(span(m))
 spans['Theorem 1']=[[837,1666]]
 spans['Proposition 1'].insert(1,[3570,3746])
 spans['Theorem 2']=[[6420,6737],[6739,7346]]
 spans['Corollary 1']=[[233,235]]
 for i in (4,5,7):spans['Theorem '+str(i)]=[[8053,8222]]
 for i in (6,8):spans['Theorem '+str(i)]=[[8224,8403]]
 assert set(spans)==set(N)
 return spans

def declarations():
 idx={}
 needed={n for r in R for n in r[11].split(', ')}|{'SharpV9.'+n for r in H for n in r[6].split(', ')}
 for path,namespace,rev in ((D/'SharpV9','SharpV9',REV),(ROOT/OLD/'RectangleCLTArxivV1','RectangleCLTArxivV1',BASE)):
  for f in sorted(path.rglob('*.lean')):
   code=f.read_text()
   for m in re.finditer(r'^(?:@\[.*?\] )?(?:noncomputable )?(?:theorem|lemma|def|abbrev) ([\w.]+)',code,re.M):
    name=namespace+'.'+m[1]
    if name not in needed:continue
    assert name not in idx,name
    assert re.search('^namespace '+namespace+r'\b',code[:m.start()],re.M),name
    line=code.count('\n',0,m.start())+1
    idx[name]=f'{GH}/blob/{rev}/{f.relative_to(ROOT)}#L{line}'
 assert set(idx)==needed, needed-set(idx)
 for r in H:
  for n,loc in zip(r[6].split(', '),r[7].split(', '),strict=True):
   assert idx['SharpV9.'+n].endswith('/'+loc)
 assert len(set(n for r in H for n in r[6].split(', ')))==163
 print('Anchored',len(idx),'distinct audited declarations')
 return idx
