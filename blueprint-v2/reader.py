"""Typeset the revision from the local tag, leaving the November reader intact."""
from sources import *
from itertools import groupby
bodies,titles,spans=statements()
proofs=routes()
index=declarations()
labels=list(N)
T='Lean for Sharp High-Dimensional Gaussian Approximations over Rectangles without Covariance Restrictions'
path=f'{GH}/blob/{REV}/{V}/'
def anchor(link,caption,cls=''):return ahref(link,escape(caption),cls)
def local(name,caption=''):return anchor('#'+slug(name),caption or name)
def pdf(p,caption=''):return anchor(HOME+PDF+f'#page={p}',caption or f'PDF p. {p}')
def source(span,caption=''):
 a,b=span
 assert 0<a<=b<=len(text.splitlines())
 return anchor(path+f'paper/main.tex#L{a}-L{b}',caption or f'Lines {a}–{b}','proof-link')
def lean(n,short=False):
 shown=n.split('.')[-1] if short else n
 return ahref(index[n],'<code>'+escape(shown)+'</code>','lean')
def group(s):
 if re.search(' [A-C]\\.',s):return 'Smoothing and comparison'
 if re.search(' [EF]\\.',s):return 'Moment bounds and examples'
 if re.search(' [GH]\\.',s):return 'The two increment estimates'
 return 'Sections 1–4'
def panel(title,inner,kind='',key='',opened=True):
 key=' id="'+key+'"' if key else ''
 return f'<details{key} class="panel {kind}"'+(' open' if opened else '')+'><summary>'+title+'</summary><div class="inside">'+inner+'</div></details>'
def section(key,label):return f'<section class="page" id="{key}" data-title="{label}">'
def row_links(r):
 names=r[11].split(', ')
 return '<br>'.join(lean(n,True) for n in names[:2])+(f'<br><a class="more" href="#code-{slug(r[0])}">All {len(names)} declarations</a>' if len(names)>2 else '')
def status(r):
 kinds={n.split('.')[0] for n in r[11].split(', ')}
 label='Combined proof' if len(kinds)>1 else 'Reused proof' if 'SharpV9' not in kinds else 'New proof'
 if r[0]=='Lemma E.1':label='Explicit A ≥ 0'
 return '<span class="state">'+label+'</span>'
nav=''.join(anchor('#'+key,name,'primary') for key,name in [('overview','Overview'),('theorem-index','Theorem-to-Lean index'),('dependencies','Proof dependencies'),('proof-passages','Appendix H in seven steps'),('release','Verification record')])
nav+='<div class="groups">'
for k,items in groupby(labels,key=group):
 nav+=f'<details><summary>{k}</summary>'+''.join(local(n,n+' · '+titles[n]) for n in items)+'</details>'
nav+='</div><div class="side-foot">'+anchor(HOME+PDF,'December paper · PDF')+anchor(HOME+'blueprint/','November Blueprint')+anchor(HOME,'Paper homepage')+'</div>'
intro=section('overview','Overview')+f'''<div class="front"><p class="eyebrow">Blue Blueprint &nbsp; / &nbsp; 12 December 2026</p>
<h1>{T}</h1>
<p class="byline">Paper by Victor Chernozhukov, Denis Chetverikov, Kengo Kato and Yuta Koike</p>
<p class="sub">How accurately can we approximate the probability of a rectangle when the covariance matrix is singular? {local('Theorem 1')} answers this question in terms of the expected Gaussian maximum. It resolves Conjecture 1 of the first version.</p>
<div class="tools">{anchor('#theorem-1','Read Theorem 1','action')}{anchor('#proof-passages','Follow Appendix H')}{anchor(HOME+PDF,'Paper · PDF')}{anchor(HOME+'blueprint-v2/rectangle-clt-blueprint-v2.pdf','Blueprint · PDF')}</div></div>
<p class="start">To see where the extra logarithm disappears, start with {local('Proposition H.1')}. It bounds the change in probability over two intervals. When a gap remains, {local('Lemma G.2')} controls it.</p>
<h2 id="theorem-index">Theorem-to-Lean index</h2><p>Each of the 33 results has a formal proof. The labels distinguish new proofs, proofs from the November library, and arguments that combine the two. Select a result for its hypotheses, proof and code.</p>
<div class="searchbar js-only"><label for="filter">Find a result</label><input type="search" id="filter" placeholder="Result, subject or Lean name"><output id="matches" aria-live="polite">33 of 33</output></div>
<div class="table-scroll"><table class="index"><thead><tr><th>Result</th><th>Subject</th><th>Lean declaration</th><th class="i-status">Proof</th></tr></thead><tbody>'''
for r in R:
 n=r[0]
 query=' '.join([n,titles[n],r[11],r[10],'Conjecture 1' if n=='Theorem 1' else '', ' '.join(x[5]+' '+x[6] for x in H) if n=='Proposition H.1' else '']).lower()
 intro+=f'<tr data-search="{escape(query,quote=True)}"><td>{local(n)}</td><td>{escape(titles[n])}</td><td>{row_links(r)}</td><td class="i-status">{status(r)}</td></tr>'
sections=[intro+'</tbody></table></div></section>']
extras={
'Theorem 1':r'Here \(W=\sum_i\xi_i\) is a sum of independent centered random vectors with \(\|\xi_i\|_\infty\le\delta\) almost surely. Its covariance \(\Sigma\) has unit diagonal. For \(Z\sim N(0,\Sigma)\), define \(g_\Sigma=\mathbb E\|Z\|_\infty\) and \(L=\log(ep)\). The distance is the largest absolute difference in probabilities over axis-aligned rectangles.',
'Theorem 2':r'Condition (8) requires \(\max_i\mathbb E\|X_i\|_\infty^q\le B^q\). Condition (9) adds \(\max_j n^{-1}\sum_i\mathbb E X_{ij}^4\le B^2\). Here \(L=\log(ep)\), and the Gaussian has the covariance of the normalized sum.',
'Proposition H.1':r'The function \(P_a(t)\) is the expected smoothed rectangle indicator along the seeded path, for the signed thresholds \(a\). Here \(m=2p\), \(L=\log(ep)\) and \(\kappa=\min\{\sqrt L,1+\max\{\mathbb E\|W\|_\infty,g_\Sigma\}\}\).',
'Lemma E.1':r'The printed assumptions now include \(A\ge0\), the qualification made explicit in the original Lean proof.'}
for i,r in enumerate(R):
 n=r[0]; note=N[n]; key=slug(n)
 c=f'<section class="page result" id="{key}" data-title="{n}"><p class="eyebrow">{group(n)}</p><h1>{n}</h1><p class="sub">{escape(titles[n])}</p><p>{prose(note["lead"])}</p>'
 if n in extras:c+='<p class="context">'+prose(extras[n])+'</p>'
 c+=f'<div class="links">{status(r)} {pdf(r[3])} {source(spans[n],"Manuscript statement")} {anchor("#proof-"+key,"Proof outline","proof-link")}</div><div class="statement">{bodies[n]}</div>'
 steps='<ol>'
 for j,(step,loc) in enumerate(zip(note['steps'],note['lines'],strict=True),1):
  steps+='<li>'+prose(step)+' '+source(loc)
  if n=='Proposition H.1':steps+=' · '+anchor('#stage-'+str(j),'Lean passages','lean')
  steps+='</li>'
 steps+='</ol><p class="links">Proof in the paper &nbsp; '+ ' · '.join(source(u) for u in proofs[n])+'</p>'
 if n=='Proposition H.1':steps+='<p class="note route">The November supplement uses the same number for a different proposition. This proof concerns the December increment bound.</p>'
 if note['uses']:steps+='<div class="chips">Read alongside '+''.join(local(k) for k in note['uses'])+'</div>'
 c+=panel('Proof outline',steps,'proof','proof-'+key)
 code='<p>'+escape(r[10].replace('V11','this version').replace('The v1','The November').replace('the v1','the November'))+'</p><ul class="code-list">'+''.join('<li>'+lean(m)+'</li>' for m in r[11].split(', '))+'</ul>'
 if n=='Lemma C.2':
  dep='https://github.com/VC2015/generic-chaining/blob/'+locks['generic_chaining']+'/GenericChaining/'
  code+='<p>Chaining results used here</p>'+''.join(anchor(dep+f,'GenericChaining.'+v,'lean')+' ' for f,v in [('Dirksen.lean#L24','dirksen_expectation'),('GaussianChaining.lean#L28','gamma2_le_gaussianWidth')])
 c+=panel('Formal statements and proof sources',code,'code','code-'+key)
 c+='<div class="prevnext">'+(local(labels[i-1],'← '+labels[i-1]) if i else anchor('#theorem-index','← Index'))+anchor('#theorem-index','All results')+(local(labels[i+1],labels[i+1]+' →') if i<32 else anchor('#proof-passages','Appendix H →'))+'</div></section>'
 sections.append(c)
graphs=[n for n in labels if N[n]['uses']]
g=section('dependencies','Proof dependencies')+'<h1>Proof dependencies</h1><p>Each arrow suggests a reading order. Select a node to open the corresponding result. The dependency audit for Appendix H is recorded separately in the '+anchor('#release','verification record')+'.</p><div class="graph-form"><label for="graph-choice">Choose a result &nbsp;</label><select id="graph-choice">'+''.join(f'<option value="g-{slug(n)}">{n}</option>' for n in graphs)+'</select></div>'
for n in graphs:
 g+=f'<div class="graph-card" id="g-{slug(n)}"><h3>{n} · {titles[n]}</h3><div class="graph-viz">'+dep_graph(n,N,titles)+'</div><p class="links">'+''.join(local(k) for k in N[n]['uses']+[n])+'</p></div>'
sections.append(g+'</section>')
h=section('proof-passages','Appendix H')+'<h1>Appendix H in seven steps</h1><p class="sub">How can we bound an increment without integrating a singular derivative estimate? '+local('Proposition H.1')+' uses two signs of an entropy perturbation. The following 33 passages trace the argument from conditioning to removal of the perturbation.</p>'
h+='<div class="chips">'+''.join(anchor('#h-'+str(j),f'H.{j}') for j in range(1,13))+'</div>'
topics=['Condition on the seed','Introduce a common shift','Bound the curvature','Perturb the test function','Combine the two differential inequalities','Control the endpoint and regularization errors','Integrate the drift and remove the shift']
for j,topic in enumerate(topics,1):
 h+=f'<h2 id="stage-{j}">{j}. {topic}</h2><p>'+prose(N['Proposition H.1']['steps'][j-1])+'</p>'
 for pos,r in enumerate(H):
  if (7 if r[0]=='End' else int(r[0]))!=j:continue
  key='h-'+r[1].split('.')[1] if r[1] else 'passage-'+str(pos+1)
  first=int(r[3]);lines=text.splitlines()
  a=first-1;b=first
  while a>0 and lines[a-1].strip():a-=1
  while b<len(lines) and lines[b].strip():b+=1
  h+=f'<details id="{key}" class="env"><summary>'+escape((r[1]+' · ' if r[1] else '')+r[5])+'</summary><p>'+escape(r[8])+'</p><div class="links">'+pdf(r[2])+' '+source([a+1,b],'Paper passage')+' '+anchor('#'+key,'Permalink')+'</div><ul class="code-list">'+''.join('<li>'+lean('SharpV9.'+k)+'</li>' for k in r[6].split(', '))+'</ul></details>'
sections.append(h+'</section>')
s=section('release','Verification record')+f'''<h1>Verification record</h1>
<p class="sub">Lean checks formal proofs. The correspondence tables record the separate comparison between the mathematics on the page and the formal declarations.</p>
<h2>Which paper?</h2><p>The tag <code>arxiv-v2</code> identifies the December manuscript and verification sources at {anchor(GH+'/tree/'+REV,REV[:12])}. The manuscript contains all eight appendices. The {anchor(path+'Statement-map.csv','statement table')} compares it with the November paper and supplement. Of the 33 named results, 22 have the same statement up to whitespace, ten have revised statements, and Proposition H.1 is new. Theorem 1 resolves the earlier Conjecture 1.</p>
<h2>Which proofs?</h2><p>The {anchor(path+'build-report.txt','recorded Lean 4.19.0 run')} used the previously built libraries at {anchor(GH+'/tree/'+BASE,BASE[:12])} and compiled all 178 additional modules from source. The three audits cover {anchor(path+'previous-audit.txt','182 registered declarations')}, {anchor(path+'current-audit.txt','825 theorems in the extension')} and {anchor(path+'support-audit.txt','12 supporting declarations')}. Their lists overlap. The allowed axioms were <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.</p>
<p>The {anchor(path+'H-map.csv','Appendix H table')} covers twelve numbered displays and 21 other passages. For each of ten results, the {anchor(path+'route-audit.txt','dependency check')} finds all 163 listed declarations among its transitive dependencies and excludes seven superseded declarations. This establishes which results enter the formal proofs. The table explains how the argument is expressed in Lean.</p>
<h2>How to check the record</h2><p>The reader build compares the tagged source, hashes, statement ledger, declaration lines and saved audit evidence. It does not run Lean. The {anchor(path+'README.md','reproduction guide')} gives instructions for a new run. The {anchor(HOME+'blueprint/','first Blueprint')} describes the November version, including its separate supplement.</p></section>'''
sections.append(s)
css=(ROOT/'blueprint/reader.css').read_text()+(HERE/'extra.css').read_text()
js=(ROOT/'blueprint/reader.js').read_text()
html=f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{T}</title><style>{css}</style></head>
<body><a href="#overview" class="skip">Skip to the text</a>
<header class="mast"><button class="menu" id="menu" aria-controls="contents" aria-expanded="false">Index</button><a class="brand" href="#overview">Blue Blueprint</a><span class="series">Gaussian approximation over rectangles</span><span class="version">arxiv-v2 · Lean 4.19.0</span></header>
<nav id="contents" class="sidebar" aria-label="Contents">{nav}</nav><main><div class="shell">{''.join(sections)}</div></main><script>{js}</script></body></html>'''
assert not re.search(r'@@MATH|<merror|\?\?',html)
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'index.html').write_text(html)
print('Wrote',OUT/'index.html')
