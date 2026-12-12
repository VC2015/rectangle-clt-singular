"""Exercise the rendered reader offline, including every result and passage."""
import os
from pathlib import Path
from playwright.sync_api import sync_playwright
from shutil import which
import argparse
root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('reader',type=Path,nargs='?',default=root/'docs/blueprint-v2/index.html')
parser.add_argument('--screenshots',type=Path)
args=parser.parse_args()
url=args.reader.resolve().as_uri()
with sync_playwright() as app:
 browser=app.chromium.launch(executable_path=os.getenv("CHROMIUM_PATH") or which("chromium"),args=['--no-sandbox'])
 for w,h in [(1320,920),(390,844)]:
  page=browser.new_page(viewport={'width':w,'height':h})
  errors=[]
  page.on('pageerror',lambda e:errors.append(str(e)))
  page.set_default_timeout(4000)
  page.goto(url)
  def shot(n):
   if args.screenshots:page.screenshot(path=args.screenshots/(n+str(w)+'.png'))
  def go(id):
   page.evaluate('(target)=>location.hash=target',id)
   page.wait_for_function('id=>document.getElementById(id).closest(".page").hidden===false',arg=id)
   assert page.evaluate('document.documentElement.scrollWidth<=innerWidth'),id
  shot('index')
  assert page.locator('.result').count()==33
  assert page.locator('.env').count()==33
  assert not page.locator('merror').count()
  for k in page.locator('.result').evaluate_all('items=>items.map(i=>i.id)'):
   go(k)
   assert page.locator('#'+k+' .statement math').count()>0,k
   assert page.locator('#'+k+' .code a.lean').count()>0,k
   if k in ['theorem-1','theorem-2','proposition-h-1','lemma-g-2']:shot(k)
  go('overview')
  for term in ['Theorem 1','Lemma E.1','coupled_bounds','theorem_one_factor_exists']:
   page.locator('#filter').fill(term)
   assert page.locator('table.index tbody tr:visible').count()>=1,term
  assert page.locator('table.index tbody tr:visible').count()==1
  page.locator('table.index tbody tr:visible a').first.click()
  page.locator('#theorem-1:visible').wait_for()
  ui=page.locator('#theorem-1 details.proof')
  ui.locator('summary').focus()
  page.keyboard.press('Enter')
  assert not ui.evaluate('e=>e.open')
  page.keyboard.press('Enter')
  assert ui.evaluate('e=>e.open')
  if w<800:page.locator('#menu').click()
  page.locator('#contents a[href="#dependencies"]').click()
  page.locator('.graph-card:visible svg a').first.click()
  page.locator('.page.result:visible').wait_for()
  go('proof-passages')
  for id in page.locator('.env').evaluate_all('items=>items.map(i=>i.id)'):
   go(id)
   page.wait_for_function('id=>document.getElementById(id).open',arg=id)
  page.goto(url+'#h-12')
  assert page.locator('#h-12').evaluate('e=>e.open')
  go('release')
  assert not errors,errors
  print(w,'OK')
  page.close()
 browser.close()
