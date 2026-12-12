"""Print a compact edition of the result index, statements, proof outlines and record."""
import os
from pathlib import Path
from playwright.sync_api import sync_playwright
from shutil import which
path=Path(__file__).resolve().parents[1]/'docs'/'blueprint-v2'
with sync_playwright() as pw:
 browser=pw.chromium.launch(executable_path=os.getenv("CHROMIUM_PATH") or which("chromium"),args=['--no-sandbox'])
 page=browser.new_page(viewport={'width':705,'height':990})
 page.goto((path/'index.html').as_uri())
 page.emulate_media(media='print')
 page.evaluate("""() => {
   document.documentElement.classList.remove("js");
   document.querySelectorAll("section.page").forEach(el=>el.hidden=false);
   document.querySelectorAll("details").forEach(el=>el.open=true);
   document.querySelectorAll(".code,.proof").forEach(el=>{
     const box=document.createElement("div");box.className=el.className;box.id=el.id;
     const h=document.createElement("h3");h.innerHTML=el.querySelector("summary").innerHTML;
     box.append(h,el.querySelector(".inside"));el.replaceWith(box);
   });
   document.querySelectorAll('a[href^="#stage-"]').forEach(a=>a.href="https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/"+a.hash);
   document.querySelectorAll(".more").forEach(a=>a.remove());
   document.querySelectorAll('.statement-display').forEach(el=>{
     let factor=1;
     while(el.scrollWidth>el.clientWidth+1 && factor>.33) {
       factor-=.03;el.querySelector("math").style.fontSize=(9*factor)+"pt";
     }
   });
   document.querySelectorAll('.code ul').forEach(ul=>{
     const p=document.createElement("p");p.className="code-list";
     [...ul.querySelectorAll('a')].forEach((a,i)=>{if(i)p.append(" · ");p.append(a)});
     ul.replaceWith(p);
   });
 }""")
 page.add_style_tag(content="""@media print{
 @page{size:A4;margin:16mm 16mm 18mm} html,body{font:10pt/1.35 'Liberation Serif',serif}
 .page.result h1,.sub,.links,h3,.inside p,.panel ol{margin-top:4pt;margin-bottom:4pt}
 .panel .inside{padding:0}.statement{font-size:10pt;line-height:1.34;margin:7pt 0;padding-top:0;padding-bottom:0}
 .statement-display{margin:2pt 0;padding:0}.statement-display math{margin-top:1pt;margin-bottom:1pt}
 .code-list,.code-list a{font-size:8pt;line-height:1.32}.code-list code{font-size:7pt}.inside li{padding:1pt 0}.inside h3,h3{font-size:11pt}.result .context{font-size:9.5pt}
 .page.result .links,.eyebrow{font-size:8.5pt}.page .sub{font-size:11pt}.page.result .sub{font-weight:bold}
 .front h1{font-size:23pt}.index{width:100%;table-layout:fixed}.index th:first-child{width:16%}.index th:nth-child(2){width:31%}.index th:nth-child(3){width:36%}.index th:nth-child(4){width:17%}.index .state{font-size:7.5pt}.index td,.index th{white-space:normal!important;width:auto;min-width:0!important}.index a{word-break:break-word}
 .inside p,.code-list,.code-list code,.code-list a{overflow-wrap:anywhere}
 }""")
 print(page.evaluate("""()=>[...document.querySelectorAll('.statement-display,.result p,.panel li')].filter(e=>e.scrollWidth>e.clientWidth+3).map(e=>[e.closest('section').id,e.scrollWidth,e.clientWidth])"""))
 page.pdf(path=path/'rectangle-clt-blueprint-v2.pdf',prefer_css_page_size=True,print_background=True,display_header_footer=True,header_template='<span></span>',footer_template='<div style="font:8px Arial;color:#475774;width:100%;display:flex;justify-content:space-between;margin:0 16mm"><span>RECTANGLE CLT &nbsp; / &nbsp; BLUE BLUEPRINT &nbsp; · &nbsp; DECEMBER 2026</span><span class="pageNumber"></span></div>',outline=True,tagged=True)
 browser.close()
