"""Rebuild a self-contained guide from the manuscript, map, and saved Lean output."""
from pathlib import Path
import csv,re,html
root=Path(__file__).resolve().parent
tex=(root/'paper/main.tex').read_text()
rows=list(csv.reader((root/'H-map.csv').open()))[1:]
audit=(root/'current-audit.txt').read_text()
route=(root/'route-audit.txt').read_text()
def esc(s):return html.escape(str(s))
def signature(n):
 a=re.search(r'^SharpV9\.'+re.escape(n)+r'(?=[. {(:])',audit,re.M)
 assert a,n
 b=re.search(r"^(?:SharpV9\.|RectangleCLTArxivV1\.|'SharpV9\.|')",audit[a.start()+1:],re.M)
 q=audit[a.start():a.start()+1+b.start()] if b else audit[a.start():]
 return q.strip()
paragraphs=tex.split(r'\label{app:entropy}')[1].strip().split('\n\n')
assert len(paragraphs)==64
passages={
 'In the normalized path': [6, 7, 8],
 'This gives the heat equation': [9],
 'To prove existence, assign': [10],
 'eq:jraw': [11],
 'It therefore suffices to prove': [12, 13],
 'eq:jcurv': [14, 15, 16, 22],
 'eq:jvar': [16, 17],
 'we can complete the square': [17],
 'We give a direct proof for completeness.': [18, 19, 20, 21],
 'eq:jforms': [23, 24, 25],
 'eq:jstable': [26],
 'Fix a single pair': [27, 28],
 'Now define the perturbed test function': [29],
 'eq:jheat': [29],
 'We next compare the Hessians': [30, 31],
 'eq:jfirst': [32, 33, 34, 35, 36, 37, 38],
 'eq:jsecond': [32, 33, 39, 40],
 'First sum over the finitely many mask patterns.': [34, 35, 36],
 'the argument of $f_i$ lies within': [37, 38],
 'eq:jden': [41, 42, 43, 44],
 'eq:jendpoint': [45],
 'We next bound the integrated regularization error': [46],
 "Jensen's inequality under this measure gives": [47],
 'Write $v=\\alpha u_j+v_\\perp$': [48],
 'It remains to average the square root': [49, 50, 51],
 'Substituting in the fourth-moment estimate': [52],
 'eq:jdrift': [53, 54],
 'eq:jgeo': [54, 55, 56, 57, 58, 59],
 'To see this, condition on $\\omega_0$': [55, 56],
 'Denote the radius in': [57, 58, 59],
 'To bound all pair sums by a single random variable': [60],
 'The diagonal pairs give': [61],
 'Choose $A$ large enough that $144': [62],
}
def passage(r):
 text='\n\n'.join(paragraphs[p] for p in passages[r[4]])
 assert r[4] in text
 return text
def context(r):
 if not r[1]:return ''
 return '<details><summary>Read the surrounding argument</summary><pre>'+esc(passage(r))+'</pre></details>'
def extract(r):
 key=r[4]
 if r[1]:
    i=tex.index('\\label{'+key+'}')
    e='align' if key in ['eq:jfirst','eq:jsecond'] else 'equation'
    le=tex.rindex('\\begin{'+e+'}',0,i)
    end='\\end{'+e+'}'
    return tex[le:tex.index(end,i)+len(end)]
 return passage(r)
def block(n,where=''):
 return '<details class="decl"><summary><code>'+esc(n)+'</code><small>'+esc(where)+'</small></summary><pre>'+esc(signature(n))+'</pre></details>'
out=[r'''<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Sharp CLT V11 • Appendix H and Lean</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#faf9f5;color:#172735;font:17px/1.53 Georgia,serif}
main,header{max-width:1080px;margin:auto;padding:0 28px}header{padding-top:36px}h1{font:normal clamp(30px,5vw,48px)/1.13 Georgia;margin:.35em 0}
header p{max-width:810px}small,label,nav,summary,button,input,#count{font:14px/1.45 system-ui,sans-serif}small{color:#436164}header>small{letter-spacing:.11em;text-transform:uppercase;color:#0c665a}
nav{display:flex;flex-wrap:wrap;gap:8px;margin:14px 0 17px}
a{color:#116457;text-decoration:none}a,button{border:1px solid #bdcfca;border-radius:5px;padding:5px 9px}
a:hover,button:hover{background:#edf4f2}button{cursor:pointer;background:white;color:#116457}
input{padding:10px;border-radius:5px;border:1px solid #8ba5a3;width:min(480px,100%)}
section{margin:0 0 13px;padding:14px 18px;border:1px solid #d9dfda;border-radius:6px;background:white;scroll-margin:15px}
section:target{border-left:4px solid #126859}
section>p{margin:.45em 0 .7em}h2{font-size:22px;line-height:1.25;margin:5px 0}summary{cursor:pointer;padding:9px 0;overflow-wrap:anywhere;color:#114f48}
summary small{display:block;margin-left:18px}details{border-top:1px solid #e2e7e4}
details[open]>summary{font-weight:600}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#f3f6f5;padding:11px;font:13px/1.55 ui-monospace,monospace}
code{font:14px ui-monospace,monospace;color:#164c64}.grid{display:grid;grid-template-columns:1fr 1fr;gap:24px}.grid>*{min-width:0}#count{margin:12px 0;color:#486268}
footer{padding:25px 0 40px} @media(max-width:720px){.grid{display:block}main,header{padding-left:13px;padding-right:13px}section{padding:12px}summary{padding:11px 0}}
@media print{button,input,label,nav{display:none}section{break-inside:avoid}body{background:white;font-size:11pt}}
</style>
<header id="top"><small>Sharp CLT &nbsp; / &nbsp; arxiv-v2 &nbsp; / &nbsp; Appendix H &nbsp; / &nbsp; Lean 4.19.0</small>
<h1>How Appendix H enters Theorem 1</h1>
<p>Each passage below pairs the manuscript with the formal statements used in its proof. Open a passage to compare the TeX with the types printed by Lean. The references use the supplied PDF and the source directory <code>SharpV9</code>.</p>
<p>Lean traced all 163 listed declarations through each of ten results. This checks proof dependencies. Matching the mathematics to the prose requires separate review.</p>
<nav>''']
for r in rows:
 if r[1]:out.append('<a href="#'+r[1]+'">'+r[1]+'</a>')
out.append('''<a href="#results">Final results</a></nav>
<label for="find">Find a display, step, lemma or file</label><br>
<input id="find" type="search" placeholder="H.4, Step 6, coupled_bounds…" autocomplete="off">
<button id="clear">Clear</button> <button id="collapse">Close all</button>
<div id="count" aria-live="polite">33 passages</div></header><main>''')
for idx,r in enumerate(rows):
 st,eq,pg,line,key,title,names,files,note,_=r
 nm=names.split(', ')
 badge=('Step '+st if st!='End' else 'Conclusion')+(' &nbsp; · &nbsp; '+eq if eq else '')
 out.append('<section class="passage" id="'+(eq or 'p'+str(idx))+'"><small>'+badge+' &nbsp; · &nbsp; PDF p. '+pg+' &nbsp; · &nbsp; TeX line '+line+'</small><h2>'+esc(title)+'</h2><p>'+esc(note)+'</p>')
 out.append('<details><summary>Compare the paper with Lean &nbsp; · &nbsp; '+str(len(nm))+' declarations</summary><div class="grid"><div><small>Manuscript</small><pre>'+esc(extract(r))+'</pre>'+context(r)+'</div><div><small>Lean theorem types</small>')
 for n,pos in zip(nm,files.split(', ')):out.append(block(n,pos.replace('#L',' · line ')))
 out.append('</div></div></details></section>')
results=re.findall(r'Verified V11 proof dependencies of SharpV9\.(\w+)\.',route)
assert len(results)==10
out.append('<section id="results"><h2>Final results</h2><p>Each declaration below has a transitive axiom check. The only axioms recorded are <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.</p>')
for n in results:out.append(block(n))
out.append(r'''<details><summary>Full dependency audit</summary><pre>'''+esc(route)+r'''</pre></details></section>
<footer><a href="#top">Return to the index</a></footer></main>
<script>
const get=x=>document.getElementById(x), search=get('find'), sections=[...document.querySelectorAll('.passage')];
function update(){
 let q=search.value.toLowerCase().trim(), k=0;
 for(let s of sections){let t=s.textContent.toLowerCase().replace(/\s+/g,' ');
 s.hidden=q!=='' && !(/^h\.\d+$/i.test(q)?s.id.toLowerCase()===q:t.includes(q)); if(!s.hidden)k++}
 get('count').textContent=k+' of '+sections.length+' passages';
}
search.addEventListener('input',update);
get('clear').onclick=()=>{search.value='';update();search.focus()};
get('collapse').onclick=()=>document.querySelectorAll('details[open]').forEach(d=>d.open=false);
document.querySelectorAll('a').forEach(a=>a.addEventListener('click',()=>{search.value='';update()}));
</script></html>''')
(root/'Appendix-H.html').write_text('\n'.join(out))
