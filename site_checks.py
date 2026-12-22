"""Daily reader-facing checks. Inputs are public. Never sign in or send an ad impression."""
import asyncio, datetime as dt, hashlib, io, json, os, re, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlsplit, quote, urljoin, parse_qs
from xml.etree import ElementTree as ET
from lxml import html
from PIL import Image
from playwright.async_api import async_playwright
from build import BLOG, PAGES, feed, get, prior, extract

DOCS={}
SLA=(3500,8000)
MEASURE=r'''async host=>{
  const q=(s,e=host)=>Array.from(e.querySelectorAll(s));
  const bad=new Set(),flag=k=>bad.add(k),read=s=>s.textContent.trim();
  const raw=q('.bkc-gloss').filter(x=>!x.closest('.bkc-bound')).length;
  if(host.dataset.bkcPairs!=='4')flag('reader-version');
  const scope=new Set(q('[data-bkc-nav-plain]'));
  for(const h of q('strong,summary,h2,h3')){
    const copy=h.cloneNode(true);q('rt',copy).forEach(x=>x.remove());
    if(!/^(?:🔗|🌿|📌|📚)?\s*(Related Posts|Recommended Reading|Sources)(?:\s*\/.*)?$/i.test(read(copy))&&!/(함께\s*보면\s*좋은\s*글|참고\s*출처)$/.test(read(copy)))continue;
    if(!h.closest('[data-bkc-nav-plain]'))flag('reader-nav');
    if(h.matches('h2,h3')){
      scope.add(h);
      for(let el=h.nextElementSibling;el&&!el.matches('h1,h2,h3,hr');el=el.nextElementSibling)scope.add(el)
    }else if(h.parentElement!==host&&!h.parentElement.querySelector('h1,h2,h3'))scope.add(h.parentElement);
  }
  if([...scope].some(x=>x.querySelector('rt,rp')))flag('reader-nav');
  const walk=document.createTreeWalker(host,NodeFilter.SHOW_TEXT);
  let t,uncovered=0;
  while(t=walk.nextNode()){
    if(!/[가-힣ㄱ-ㆎ]/.test(t.data)||t.parentElement.closest('ruby,[data-bkc-nav-plain],script,style,iframe,audio,video,svg,template,noscript,[hidden],[aria-hidden=true]'))continue;
    uncovered++;
  }
  if(uncovered)flag('reader-bare');
  if(raw)flag('reader-unbound');
  const rs=q('ruby.bkc-say'),gs=q('.bkc-bound'),boxes=[];
  if(!gs.length&&rs.some(x=>/[가-힣]{2}/.test(read(x))))flag('reader-meaning');
  const range=(t,a=0,n=t.length)=>{let z=new Range();z.setStart(t,a);z.setEnd(t,n);return z.getBoundingClientRect()};
  let delta=0,gap=0,seen=0,punct=0,punctGap=0;
  function nextMark(u){
    for(let x=u;x&&x!==host;x=x.parentElement){
      if(x.nextSibling){
        let t=x.nextSibling;
        return t.nodeType===3&&/^[?!.…,:;？！。，、”’»)\]]/u.test(t.data)?t:null;
      }
      if(!x.parentElement?.matches('span,b,strong,em,i'))return null;
    }
    return null;
  }
  for(const r of rs){
    const b=r.querySelector('.bkc-base'),p=r.querySelector('rt');
    if(!b||!p||!/[a-z]/i.test(read(p))||p.firstChild?.nodeType!==3||b.firstChild?.nodeType!==3){flag('reader-sound');continue}
    const k=range(b.firstChild),a=range(p.firstChild,p.firstChild.data.search(/\S/));
    if(!k.width||!a.width||getComputedStyle(p).visibility!=='visible'||getComputedStyle(p).opacity==='0'){flag('reader-hidden');continue}
    seen++;
    const first=b.nextSibling;
    const end=first?.nodeType===3&&/^[?!.]$/.test(first.data)?first:
      r.querySelector('.bkc-punct')?.firstChild || (!r.closest('.bkc-bound')&&nextMark(r.closest('.bkc-unit')));
    if(end){
      const pm=range(end,0,1),dist=Math.abs(pm.left-k.right);
      if(!pm.width||dist>1.5||Math.abs(pm.bottom-k.bottom)>5)flag('reader-punctuation');
      punctGap=Math.max(punctGap,dist);punct++;
    }
    delta=Math.max(delta,Math.abs(a.left-k.left));
    let panel=r.parentElement;
    while(panel && panel!==host && !/^(auto|scroll)$/.test(getComputedStyle(panel).overflowX))panel=panel.parentElement;
    const limit=panel&&panel!==host?panel.getBoundingClientRect().left+panel.scrollWidth:innerWidth;
    if(delta>1||a.top>=k.top||a.left< -1||a.right>limit+2)flag('reader-align');

  }
  for(const row of gs){
    const g=row.querySelector('.bkc-meaning-start'),b=row.querySelector('.bkc-base');
    if(!g||!b||!/^\(\S/.test(g.textContent)||!g.firstChild){flag('reader-gloss');continue}
    const copy=row.cloneNode(true);q('rt',copy).forEach(t=>t.remove());
    if(!read(copy).endsWith(')')||(!/[a-z0-9]/i.test(read(copy).split('(').slice(1).join('')) && !(read(copy)==='한(恨)'&&/sorrow|resentment/i.test(row.closest('p,div')?.textContent||''))))flag('reader-gloss');
    const p=range(g.firstChild,0,1),last=g.previousSibling;
    const k=last?.nodeType===3&&/^[?!.]$/.test(last.data)?range(last):range(b.firstChild);
    if(!k.width||!p.width||Math.abs(p.bottom-k.bottom)>5||Math.abs(k.right-p.left)>1.5)flag('reader-gap');
    gap=Math.max(gap,Math.abs(k.right-p.left));
  }
  for(const el of q('.bkc-phrase,.bkc-example')){
    if(el.closest('[data-bkc-nav-plain]')||el.matches('.bkc-example')&&el.querySelector('.bkc-phrase'))continue;
    const ko=q('.bkc-base',el).map(read).join(' ');
    if(!ko||!/[가-힣]{2}/.test(ko)||el.querySelector('.bkc-meaning-start'))continue;
    const block=el.closest('p,td,th,li,figcaption,.bkc-example')||el;
    const prior=q('.bkc-phrase',block).some(x=>x.compareDocumentPosition(el)&4&&q('.bkc-base',x).map(read).join(' ')===ko&&x.querySelector('.bkc-meaning-start'));
    if(!prior||block.matches('td,th,figcaption,.bkc-example'))flag('reader-meaning');
  }
  for(const el of q('rt,.bkc-base,.bkc-punct,.bkc-meaning-start,.bkc-gloss'))for(const r of el.getClientRects())if(r.width)boxes.push({r,el});
  boxes.sort((a,b)=>a.r.top-b.r.top);
  for(let i=0;i<boxes.length;i++)for(let j=i+1;j<boxes.length;j++){
    const a=boxes[i],b=boxes[j];if(b.r.top>=a.r.bottom-1.5)break;
    if(a.el===b.el||a.el.closest('ruby')&&a.el.closest('ruby')===b.el.closest('ruby'))continue;
    if(Math.min(a.r.right,b.r.right)-Math.max(a.r.left,b.r.left)>1.5&&Math.min(a.r.bottom,b.r.bottom)-b.r.top>1.5)flag('reader-overlap');
  }
  return {bad:[...bad],n:rs.length,seen,punct,punctGap:Math.round(punctGap*100)/100,g:gs.length,nav:scope.size,uncovered,dx:Math.round(delta*100)/100,gap:Math.round(gap*100)/100};
}'''
OPEN="""async node=>{node.querySelectorAll('details').forEach(d=>d.open=true);
await document.fonts.ready;await new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)))}"""
def remember(pid,raw,body,record):
    # Already checked for canonical URL in site_checks. Reuse this response at three widths.
    DOCS[pid]=raw
    letters=''.join(re.findall('[가-힣ㄱ-ㆎ]',body.text_content()))
    record['reader']={'ko':hashlib.sha256(letters.encode()).hexdigest()[:24],
        'ruby':len(body.xpath('.//ruby[@class="bkc-say"]')),
        'gloss':len(body.xpath('.//span[@class="bkc-gloss"]'))}
def original_issues(pid,old,item):
    now=item['reader']
    prev=old.get('posts',{}).get(pid,{}).get('reader',{})
    if prev.get('ko')==now['ko'] and now['gloss']<prev.get('gloss',0):return True
    return False
async def render_guard(browser,w,posts,prior,problem,totals):
    ctx=await browser.new_context(viewport={'width':w,'height':900},is_mobile=w<500,has_touch=w<500,service_workers='block')
    # Replay this run's exact published document. No third-party scripts or downloads.
    await ctx.route('**/*',lambda r:r.abort())
    pg=await ctx.new_page()
    pg.set_default_timeout(5000)
    stats=totals[str(w)]={'posts':0,'ruby':0,'gloss':0,'nav':0,'dx':0,'gap':0,'punct':0,'punctGap':0,'punctRepair':False,'repair':False}
    try:
        for pid,raw in list(DOCS.items()):
            try:
                data=raw.decode()
                doc=re.sub(r'<script\b(?![^>]*\bid=["\x27]bkc-reader-pairs["\x27])[^>]*>[\s\S]*?</script>|<link\b[^>]*>|<iframe\b[^>]*>[\s\S]*?</iframe>','',data,flags=re.I)
                # A fresh document removes the old observers and avoids cross-post state.
                await pg.set_content(doc,wait_until='domcontentloaded')
                body=pg.locator('#post-body-'+pid)
                await body.evaluate(OPEN)
                x=await body.evaluate(MEASURE)
                if x['bad']:
                    await body.evaluate(OPEN)
                    x=await body.evaluate(MEASURE)
                if w==1440 and original_issues(pid,prior,posts[pid]):problem('reader-meaning',0,pid,'fewer glosses for same Korean')
                if x['g']!=posts[pid]['reader']['gloss']:problem('reader-unbound',w,pid)
                for k in x['bad']:
                    problem(k,0 if k in {'reader-bare','reader-sound','reader-gloss','reader-meaning'} else w,pid)
                stats['posts']+=1
                for k,n in [('ruby','seen'),('gloss','g'),('nav','nav'),('punct','punct')]:stats[k]+=x[n]
                for k in ('dx','gap','punctGap'):stats[k]=max(stats[k],x[k])
                if not stats['punctRepair'] and x['punct'] and not x['bad']:
                    injected=await body.evaluate("""el=>{
                      const m=el.querySelector('ruby .bkc-punct');
                      if(!m)return false;
                      m.style.setProperty('margin-inline-start','14px','important');
                      return m.getBoundingClientRect().left-m.previousElementSibling.getBoundingClientRect().right>10;
                    }""")
                    if injected:
                        await body.evaluate(OPEN)
                        repaired=await body.evaluate(MEASURE)
                        stats['punctRepair']=not repaired['bad'] and repaired['punct']==x['punct']
                        if not stats['punctRepair']:problem('reader-punctuation',w,pid,'recheck')
                if not stats['repair'] and x['g'] and x['nav'] and not x['bad']:
                    # Fault injection is confined to the throwaway page.
                    injected=await body.evaluate("""el=>{
                      const u=el.querySelector('.bkc-bound ruby.bkc-say'),s=el.querySelector('[data-bkc-nav-plain]');
                      if(!u||!s)return false;
                      const b=u.querySelector('.bkc-base'),g=u.querySelector('.bkc-meaning-start');
                      b.style.setProperty('transform','translateX(17px)','important');
                      g.style.setProperty('margin-inline-start','13px','important');
                      s.append(document.createElement('rt'));
                      return !!s.querySelector('rt') && b.getBoundingClientRect().left-u.getBoundingClientRect().left>10;
                    }""")
                    if injected:
                        await body.evaluate(OPEN)
                        repaired=await body.evaluate(MEASURE)
                        stats['repair']=not repaired['bad']
                        if not stats['repair']:problem('reader-recheck',w,pid)
            except Exception as exc:
                problem('reader-test',w,pid,type(exc).__name__)
                print('Reader audit',w,pid,type(exc).__name__,flush=True)
        if stats['posts']!=len(posts) or not stats['repair'] or not stats['punctRepair']:problem('reader-coverage',w)
    finally:await ctx.close()

CLOCK="""window.bkcTime={};new MutationObserver(()=>{
 const el=document.querySelector('#Blog1 .bkc-literal-search');if(!el)return;
 if(el.dataset.status==='loading'&&/No posts matched/.test(el.innerText))bkcTime.early=true;
 const a=el.querySelector('a.bkc-result-title');
 if(a&&a.getBoundingClientRect().width&&!bkcTime.first)bkcTime.first=Math.round(performance.now());
 if(el.dataset.status==='complete'&&!bkcTime.finish)bkcTime.finish=Math.round(performance.now());
}).observe(document,{childList:true,subtree:true,attributes:true,attributeFilter:['data-status']});"""
async def cold(browser,blog,w,post,kind,term):
    ctx=await browser.new_context(viewport={'width':w,'height':900},is_mobile=w<500,has_touch=w<500,service_workers='block')
    async def route(r):
        u=urlsplit(r.request.url)
        if is_access_check(u):
            pending_access()
            return await r.abort()
        if u.hostname in ('www.beyondkclass.com','visionnomadj.github.io') or (u.hostname=='www.blogger.com' and u.path.startswith('/static/')) or r.request.resource_type in ('stylesheet','font') or (r.request.resource_type=='image' and u.hostname in ('blogger.googleusercontent.com','i.ytimg.com','img.youtube.com')):
            return await r.continue_()
        return await r.abort()
    try:
        await ctx.route('**/*',route)
        await ctx.add_init_script(CLOCK)
        pg=await ctx.new_page()
        response=await pg.goto(blog+'/search?q='+quote(term,safe=''),wait_until='commit',timeout=18000)
        if not response or response.status!=200 or urlsplit(response.url).hostname!=urlsplit(blog).hostname or urlsplit(response.url).path!='/search':
            raise ConnectionError('Search page unavailable')
        await pg.wait_for_function('window.bkcTime?.finish',timeout=35000)
        z=await pg.evaluate("""kind=>{
            const el=document.querySelector('#Blog1 .bkc-literal-search');
            const card=el.querySelector('article.bkc-literal-result');
            const link=card?.querySelector('.bkc-result-title');
            return {...bkcTime,url:link?.href,mark:card?.querySelector((kind==='title'?'.bkc-result-title':'.bkc-search-excerpt')+' mark')?.textContent,source:el.dataset.source,
            fetched:performance.getEntriesByType('resource').filter(r=>r.initiatorType==='fetch'&&/[/]20[0-9]{2}[/].*html/.test(r.name)).length};
        }""",kind)
        z['ok']=z.pop('url',None)==post['url'] and bool(z.pop('mark',None)) and not z.get('early') and 'first' in z
        z.pop('mark',None)
        if z['ok'] and response and response.status==200 and response.url==pg.url:
            # Retain each successful live search document for the large-batch client test.
            headers={k:v for k,v in response.headers.items() if k.lower() not in {'content-length','content-encoding','transfer-encoding','set-cookie','connection'}}
            templates[(w,kind)]=(200,headers,await response.body())
        return z
    finally:await ctx.close()

async def cold_tests(browser,blog,widths,post,phrase,problem,report):
    speeds=report['coldSearch']={}
    for w in widths:
        by=speeds[str(w)]={}
        for kind in ('title','body'):
            samples=by[kind]=[]
            # Space independent visitor sessions apart. Only time actual page loads.
            await asyncio.sleep(4)
            for n in range(3):
                try:
                    term=post['title'] if kind=='title' else phrase(post['id'])
                    row=await cold(browser,blog,w,post,kind,term)
                except Exception as exc:
                    row={'ok':False,'error':type(exc).__name__}
                    print('Cold test',w,kind,n+1,row['error'],flush=True)
                samples.append(row)
                if report.get('accessPending'):raise AccessPending()
                if row.get('ok') and row['first']<=SLA[0] and row['finish']<=SLA[1]:break
                if n==2 or n==1 and row.get('ok'):break
                await asyncio.sleep(3 if row.get('ok') else [15,30][n])
            if not (row.get('ok') and row['first']<=SLA[0] and row['finish']<=SLA[1]):
                problem('search-delay' if row.get('ok') else 'cold-search',w,post['id'],kind)
    print('Cold searches',speeds,flush=True)

async def audit(browser,blog,widths,current,posts,old,phrase,problem,report):
    latest=max(current.values(),key=lambda x:(x['date'],x['id']))
    await cold_tests(browser,blog,widths,latest,phrase,problem,report)
    if report.get('accessPending'):raise AccessPending()
    by=report['readingChecks']={}
    await asyncio.gather(*(render_guard(browser,w,posts,old,problem,by) for w in widths))
    report['checks']['readers']=min(r['posts'] for r in by.values())
    report['checks']['cold']=sum(len(v) for v in report['coldSearch'].values())
    print('Reading checks',by,flush=True)

started=time.monotonic()
widths=(1440,393,360)
today=lambda:dt.datetime.now(dt.timezone(dt.timedelta(hours=9))).isoformat(timespec='seconds')
run=os.environ.get('GITHUB_RUN_ID','0')
report=dict(schema=2,visual=2,at=today(),run=run,count=0,issues=[],posts={},devices={},checks={})
issues=report['issues']
posts=report['posts']
groups=['Korean Lessons','Korean Culture','K-Content','K-Pop']
old={}
articles={}
current={}
search={}
def problem(code,w=0,pid='',detail=''):
    row=[code,w,pid,str(detail)[:80]]
    if row not in issues:issues.append(row)
def check(ok,code,w=0,pid='',detail=''):
    if not ok:problem(code,w,pid,detail)
def signature(s):return hashlib.sha256(s.encode()).hexdigest()[:20]
def norm(t):return ' '.join(t.split())
def sitemap(u):
    assert re.fullmatch(re.escape(BLOG)+r'/sitemap.xml(?:\?page=\d+)?',u)
    x=ET.fromstring(get(u))
    loc=[e.text for e in x.findall('.//{*}loc')]
    if x.tag.endswith('sitemapindex'):return set().union(*(sitemap(k) for k in loc))
    return set(loc)
class AccessPending(Exception):
    """The checking network has been asked to verify itself."""
def is_access_check(dest):
    return dest.hostname in ('www.google.com','google.com') and dest.path.startswith('/sorry')
def pending_access():
    report['accessPending']=True
    report['checks']['articles']=len(articles)
    report['originalsPending']=[pid for pid in current if pid not in articles]
    problem('incomplete',0,'','network verification')
class PublicReader:
    """Keep one HTTPS connection, honor Retry-After and never follow redirects.
    Each original still has to supply its own 200 and matching post body.
    """
    def __init__(self):
        import http.client
        self.conn=http.client.HTTPSConnection(urlsplit(BLOG).hostname,timeout=14)
        self.pause=0
        self.errors=0
        self.last=0
        self.challenge=False
    def read(self,url,*,static=False):
        import gzip,email.utils
        if self.challenge:raise AccessPending()
        target=urlsplit(url)
        assert target.scheme=='https' and target.netloc==urlsplit(BLOG).netloc and (not target.query or static and target.path=='/search' and target.query in {'q=19','q=bkcNoHit298136'})
        wait=max(self.last+(4.5 if not static else 3.5),self.pause)-time.monotonic()
        if wait>0:
            if time.monotonic()+wait-started>(850 if static else 760):raise TimeoutError('originals budget exhausted')
            time.sleep(wait)
        self.last=time.monotonic()
        code='transport'
        retry=0
        try:
            self.conn.request('GET',target.path+('?'+target.query if target.query else ''),headers={'Accept-Encoding':'gzip','User-Agent':'BeyondKClass-PublicCheck/1.0'})
            res=self.conn.getresponse()
            code=res.status
            header=res.getheader('Retry-After','')
            if header:
                try:retry=int(header) if header.isdigit() else max(0,email.utils.parsedate_to_datetime(header).timestamp()-time.time())
                except (ValueError,TypeError,OverflowError):pass
            raw=res.read()
            if code!=200:
                # Never follow the redirect or record query strings, IPs or cookies.
                if 300<=code<400:
                    dest=urlsplit(urljoin(url,res.getheader('Location','') or ''))
                    kind='same-site' if dest.hostname==target.hostname else 'external'
                    if is_access_check(dest):kind='temporary-access-check'
                    report.setdefault('originalRedirects',[]).append(kind)
                    print('Original redirect',kind,flush=True)
                    if kind=='temporary-access-check':
                        # Never visit the challenge or change identity.
                        if 'accessRecheckSeconds' not in report and time.monotonic()-started<635:
                            # A single delayed availability check of the unchanged original,
                            # respecting the server's requested interval. No parallel requests.
                            self.conn.close()
                            wait_seconds=max(75,retry)
                            if wait_seconds<=115:
                                self.pause=time.monotonic()+wait_seconds
                                report['accessRecheckSeconds']=wait_seconds
                                return self.read(url,static=static)
                        self.challenge=True
                        pending_access()
                        raise AccessPending()
                raise ValueError('HTTP '+str(code))
            if res.getheader('Content-Encoding')=='gzip':raw=gzip.decompress(raw)
            if static and target.path in ('/robots.txt','/ads.txt'):
                if not raw.strip() or b'<html' in raw[:500].lower():raise ValueError('invalid document')
            elif b'<!doctype html' not in raw[:500].lower() or len(raw)<8000:raise ValueError('short document')
            self.errors=0
            return raw
        except AccessPending:
            self.conn.close()
            raise
        except Exception:
            self.conn.close()
            self.errors+=1
            delay=max(retry,min(70,12*2**min(self.errors-1,3)))
            self.pause=time.monotonic()+delay
            key=str(code)
            stats=report.setdefault('staticResponses' if static else 'articleResponses',{})
            stats[key]=stats.get(key,0)+1
            print('Deferred',target.path if static else 'article',code,'cooldown',round(delay),flush=True)
            raise
def public_tests():
    global old,current,search
    try:old=json.loads(get('https://raw.githubusercontent.com/visionnomadj/beyond-k-class-search/site-reports/result.json'))
    except Exception:pass
    data=feed()
    assert data
    current={p['id']:p for p in data}
    report['count']=len(data)
    for pid,p in current.items():
        posts[pid]=dict(path=urlsplit(p['url']).path,stamp=signature(json.dumps(p,sort_keys=True)),covers={})
    for pid in set(old.get('posts',{}))-set(current):problem('removed',0,pid)
    try:
        site=sitemap(BLOG+'/sitemap.xml')
        check(site=={p['url'] for p in data},'sitemap')
        report['checks']['sitemap']=len(site)
    except Exception:problem('sitemap-fetch')
    try:
        m=json.loads(get(PAGES+'manifest.json'))
        for part in m['parts']:
            for post in prior(part):search[post['id']]=post
        report['checks']['index']=len(search)
        check(len(search)==len(data)==m['count'] and set(search)==set(current),'index-count')
    except Exception:problem('index-fetch')
    failures={}
    reader=PublicReader()
    # Check site policy and public entry points before the long archive scan,
    # so a temporary failure cannot prevent checks of all later pages.
    documents={}
    checks=['/robots.txt','/ads.txt','/','/search/label/K-Pop','/p/privacy-policy.html','/p/start-here.html','/search?q=19','/search?q=bkcNoHit298136']
    def verify_file(path):
        document=reader.read(BLOG+path,static=True)
        if path=='/robots.txt':
            check('Sitemap:' in document.decode(),'robots')
        elif path=='/ads.txt':
            check('google.com, pub-2290085119198225, DIRECT, f08c47fec0942fa0' in document.decode().strip().splitlines(),'ads-txt')
        else:
            r=html.fromstring(document.decode())
            if path in ['/','/search/label/K-Pop','/p/start-here.html']:
                nav_cache[BLOG+path]=(200,{'content-type':'text/html; charset=utf-8'},document)
            policy=r.xpath('//meta[@http-equiv="Content-Security-Policy"]/@content')
            check(any('script-src-elem' in v and 'googlesyndication' not in v for v in policy)==path.startswith('/search?'),'policy')
            if path=='/':check(len(r.xpath('//meta[@name="description"]/@content')[0])>40,'description')
            if 'privacy' in path:check(all(v in r.text_content() for v in ['Google Analytics','GitHub Pages']),'privacy')
        documents[path]=True
    for pause in (0,20,45):
        if len(documents)==len(checks) or time.monotonic()-started>830:break
        time.sleep(pause)
        for path in checks:
            if path in documents:continue
            try:verify_file(path)
            except AccessPending:raise
            except Exception as e:print('Static retry',path,type(e).__name__,flush=True)
    reader.conn.close()
    for path in checks:
        if path not in documents:problem('ads-fetch' if path=='/ads.txt' else 'static-page',0,'',path)
    # The non-www domain may serve the same ads.txt or redirect to the verified canonical URL.
    import http.client
    apex_ok=False
    for pause in (0,15,35):
        time.sleep(pause)
        conn=http.client.HTTPSConnection('beyondkclass.com',timeout=15)
        try:
            conn.request('GET','/ads.txt',headers={'User-Agent':'BeyondKClass-PublicCheck/1.0'})
            response=conn.getresponse()
            raw=response.read()
            if response.status==200:
                apex_ok='google.com, pub-2290085119198225, DIRECT, f08c47fec0942fa0' in raw.decode().strip().splitlines()
            elif response.status in (301,302,307,308):
                apex_ok=response.getheader('Location')==BLOG+'/ads.txt' and '/ads.txt' in documents
            if apex_ok:break
            print('Apex ads status',response.status,flush=True)
        except Exception as e:print('Apex ads',type(e).__name__,flush=True)
        finally:conn.close()
    if not apex_ok:problem('ads-fetch',0,'','apex')
    report['checks']['static']=len(checks)==len(documents) and apex_ok
    report['checks']['documents']=sorted(documents)
    print('Document checks',len(documents),len(checks),apex_ok,flush=True)
    time.sleep(16)

    reader=PublicReader()
    def read(p):
        pid=p['id']
        try:
            raw=reader.read(p["url"])
            d=html.fromstring(raw.decode())
            body=d.get_element_by_id('post-body-'+pid)
            check(d.xpath('//link[@rel="canonical"]/@href')==[p['url']],'canonical',0,pid)
            check(not d.xpath('//meta[@http-equiv="Content-Security-Policy" and contains(@content,"script-src-elem")]'),'post-policy',0,pid)
            ids=set(body.xpath('.//*[@id]/@id'))
            for a in body.xpath('.//a[@href]'):
                ref=a.get('href').strip()
                h=urlsplit(urljoin(p['url'],ref))
                if ref.startswith('#') and len(ref)>1:check(ref[1:] in ids,'anchor',0,pid)
                if h.hostname in ('www.beyondkclass.com','beyondkclass.com') and re.match(r'^/\d{4}/\d\d/.*\.html$',h.path):
                    check(BLOG+h.path in urls,'internal-link',0,pid)
            imgs=body.xpath('.//img[@src and not(@role="presentation")]')
            check(not any(not (x.get('alt') or '').strip() for x in imgs),'alt',0,pid)
            remember(pid,raw,body,posts[pid])
            nav_cache[p['url']]=(200,{'content-type':'text/html; charset=utf-8'},raw)
            text=extract(body)
            articles[pid]=text
            item=search.get(pid,{})
            check(all(item.get(k)==p[k] for k in ['url','title','updated']) and item.get('body')==text,'index-body',0,pid)
            posts[pid]['text']=signature(text)
            return
        except AccessPending:raise
        except Exception as err:
            failures[pid]=[type(err).__name__,len(raw) if 'raw' in locals() else 0]
        return
    urls={p['url'] for p in data}
    # One public article at a time. Back off on errors instead of multiplying retries.
    # Space out the full original checks, newest first. A single upstream outage
    # must never be recorded as defects on every unvisited post.
    visited=set()
    budget=False
    def check_one(item):
        nonlocal budget
        if time.monotonic()-started>755 or time.monotonic()+max(0,reader.pause-time.monotonic())-started>755:
            budget=True
            return False
        visited.add(item['id'])
        read(item)
        return True
    for n,item in enumerate(reversed(data)):
        if n and n%24==0:time.sleep(18)
        if not check_one(item):break
        if (n+1)%20==0:print('Article progress',n+1,len(articles),flush=True)
    retry=[p for p in data if p['id'] not in articles]
    if retry and not budget:
        print('Read retries',len(retry),list(failures.values())[:4],flush=True)
        time.sleep(25)
        for item in retry:
            if not check_one(item):break
        tail=[p for p in retry if p['id'] not in articles]
        if 0<len(tail)<=8 and time.monotonic()-started<650:
            time.sleep(35)
            for item in tail:
                if not check_one(item):break
    print('Validated original documents',len(articles),'of',len(data),flush=True)
    reader.conn.close()
    missed=[p['id'] for p in data if p['id'] not in articles]
    if missed:
        report['originalsPending']=missed
        report['unvisited']=len(current)-len(visited)
        if budget:
            problem('incomplete',0,'','originals budget')
        else:
            for pid in missed:problem('article-fetch',0,pid,failures.get(pid,['unknown'])[0])
    report['checks']['articles']=len(articles)
    time.sleep(20)

CARD='a.bkc-card-cover:visible,a.bkc-featured-cover-frame:visible'
JS="""a=>{
 const i=a.querySelector('img'), b=a.parentElement.querySelector('.bkc-card-topic'), r=a.getBoundingClientRect(), ir=i.getBoundingClientRect(),s=getComputedStyle(i);
 const x=r.x+r.width/2,y=r.y+r.height/2;
 return {src:i.currentSrc,dim:[r.width,r.height],fit:s.objectFit,pos:s.objectPosition,sz:[i.naturalWidth,i.naturalHeight],badge:!!b&&b.getBoundingClientRect().bottom<=r.top+1,hit:document.elementFromPoint(x,y)?.closest('a')===a,over:a.matches(':hover'),scale:ir.width/r.width,url:a.href};
}"""
def thumb(data):
    im=Image.open(io.BytesIO(data)).convert('L').resize((9,8))
    return '%016x'%sum((im.getpixel((j%8,j//8))>im.getpixel((j%8+1,j//8)))<<j for j in range(64))
async def single_measure(pg,link,w,pid,scope):
    await link.evaluate("a=>a.scrollIntoView({block:'center',behavior:'instant'})")
    await pg.mouse.move(1,1)
    await link.locator('img').evaluate("""async i=>{
        const until=Date.now()+7000;
        while(Date.now()<until) {
            if(i.complete&&i.naturalWidth) {
                const src=i.currentSrc;
                try { await i.decode(); if(i.currentSrc===src) return; } catch(_){}
            }
            await new Promise(resolve=>setTimeout(resolve,100));
        }
        throw Error('cover did not settle')
    }""",timeout=8000)
    async def stable():
        # Two consecutive settled frames after the current CSS transition.
        await link.evaluate("""async a=>{
          const i=a.querySelector('img'), until=performance.now()+2700;
          let last='',matches=0;
          while(performance.now()<until){
            await new Promise(requestAnimationFrame);
            const b=i.getBoundingClientRect(),f=a.getBoundingClientRect();
            const key=[b.x,b.y,b.width,b.height,f.x,f.y,f.width,f.height,a.matches(':hover'),i.currentSrc].join('/');
            if(key===last && i.complete && i.naturalWidth && !i.getAnimations().some(x=>x.pending||x.playState==='running')){
              if(++matches>=2)return;
            }else matches=0;
            last=key;
          }
          throw Error('cover animation did not settle');
        }""",timeout=4200)
        return await link.evaluate(JS)
    await pg.wait_for_function("document.fonts.status==='loaded'",timeout=12000)
    for trial in range(2):
        await pg.mouse.move(1,1)
        await link.evaluate("a=>a.scrollIntoView({block:'center',behavior:'instant'})")
        a=await stable()
        await link.hover(timeout=4500)
        b=await stable()
        await pg.mouse.move(1,1)
        c=await stable()
        good=(not a['over'] and b['over'] and b['scale']>a['scale'] and not c['over']
              and abs(c['scale']-a['scale'])<.001 and a['dim']==b['dim']==c['dim']
              and a['src']==b['src']==c['src'])
        if good:break
        trace=[[v['over'],round(v['scale'],5),v['dim'],v['hit']] for v in (a,b,c)]
        report.setdefault('hoverDiagnostics',[]).append([w,pid,scope,trial,trace])
        print('Hover samples',w,pid,scope,trial,trace,flush=True)
        if trial==0:
            await pg.bring_to_front()
            await pg.wait_for_timeout(250)
    check(a['url']==current[pid]['url'] and a['hit'] and a['badge'] and min(a['sz']+a['dim'])>0 and a['src'].startswith('https://'),'frame',w,pid,scope)
    check(good,'hover',w,pid,scope)
    check(a['fit'] in ('contain','cover','scale-down') or abs(a['dim'][0]/a['dim'][1]-a['sz'][0]/a['sz'][1])<.03,'aspect',w,pid,scope)
    sample=[signature(a['src']),a['fit'],a['pos'],round(b['scale'],3),*a['sz']]
    if scope=='home':
        prior_img=old.get('posts',{}).get(pid,{}).get('covers',{}).get(str(w))
        sample.append(thumb(await link.screenshot(timeout=4500)))
        posts[pid]['covers'][str(w)]=sample
        if old.get('visual')==2 and prior_img and prior_img!=sample:
            delta=(int(prior_img[-1],16)^int(sample[-1],16)).bit_count()
            if prior_img[0]!=sample[0]:
                report.setdefault('imageUrlChanges',[]).append([w,pid,delta])
            if prior_img[1:-1]!=sample[1:-1] or delta>(1 if prior_img[0]!=sample[0] else 8):
                problem('visual-change',w,pid,scope)
    else:
        main=posts[pid]['covers'].get(str(w))
        sample.append(thumb(await link.screenshot(timeout=4500)))
        report['devices'][str(w)]['details'][pid][scope+'Sample']=sample
        if main:check(main[0]==sample[0] or (int(main[-1],16)^int(sample[-1],16)).bit_count()<=8,'thumbnail-source',w,pid,scope)

async def measure(pg,link,w,pid,scope):
    try:
        await single_measure(pg,link,w,pid,scope)
    except Exception:
        report.setdefault('retries',[]).append([w,pid,scope])
        await pg.reload(wait_until='domcontentloaded',timeout=125000)
        if scope in ('home','topic'):
            await pg.locator('.blog-posts[data-bkc-page]').wait_for(state='attached',timeout=15000)
        else:
            await pg.locator('.bkc-literal-search[data-status="complete"]').wait_for(timeout=75000)
        await single_measure(pg,link,w,pid,scope)

async def goto(pg,u):
    # Allow the bounded backoff in shared_feed to finish before the next navigation.
    r=await pg.goto(u,wait_until='domcontentloaded',timeout=125000)
    if not r or r.status>=400:raise RuntimeError('HTTP')
async def opened(pg,l,p):
    await l.click(timeout=18000)
    await pg.wait_for_selector('#post-body-'+p['id'],state='attached',timeout=20000)
    title=await pg.title()
    canonical=await pg.locator('link[rel=canonical]').first.get_attribute('href')
    return pg.url.split('?')[0]==canonical==p['url'] and norm(title)==norm(p['title'])
def phrase(pid):
    text=articles[pid]
    for length in (7,5,4):
        choices=list(re.finditer(r"(?<![a-zA-Z])[a-zA-Z]+(?: [a-zA-Z]+){%d}(?![a-zA-Z])"%(length-1),text))
        for m in sorted(choices,key=lambda m:abs(m.start()-len(text)*.53)):
            s=m[0].lower()
            if .31*len(text)<m.start()<.83*len(text) and s not in text[:m.start()].lower() and s not in current[pid]['title'].lower() and not any(s in b.lower() for k,b in articles.items() if k!=pid):return m[0]
    raise ValueError('No distinct phrase')
async def listing(pg,page):
    await pg.locator(f'.blog-posts[data-bkc-page="{page}"]').wait_for(state='attached',timeout=20000)
    return pg.locator(CARD)
async def home(pg,w,d):
    byurl={v['url']:k for k,v in current.items()}
    found=set()
    for n in range(1,1+(len(current)+9)//10):
        if report.get('accessPending'):return
        try:
            if n==1:await goto(pg,BLOG+'/')
            else:await pg.locator('a[aria-label="Next page"]').first.click(timeout=75000)
            cards=await listing(pg,n)
            count=await cards.count()
            check(count==min(10,len(current)-10*(n-1)),'page-count',w,'',n)
            for index in range(count):
                link=cards.nth(index)
                pid=byurl.get(await link.evaluate('a=>a.href'))
                if not pid or pid in found:
                    problem('unexpected-link',w,'',n)
                    continue
                found.add(pid)
                try:await measure(pg,link,w,pid,'home')
                except Exception as e:problem('home',w,pid,type(e).__name__)
            check(await pg.evaluate('document.documentElement.scrollWidth<=innerWidth+1'),'overflow',w,'',n)
        except Exception as e:
            problem('listing',w,'',str(n)+' '+type(e).__name__)
            break
    d['seen']=len(found)
    d['covers']=sum(str(w) in p['covers'] for p in posts.values())
    check(d['covers']==len(current) and len(found)==len(current),'coverage',w)

async def directory(pg,w,d):
    await goto(pg,BLOG+'/p/start-here.html')
    await pg.locator('#article-directory ul[aria-label]').first.wait_for(state='attached',timeout=15000)
    actual=await pg.locator('#article-directory details').evaluate_all("""xs=>xs.map(b=>[b.querySelector("summary").textContent.trim(),Array.from(b.querySelectorAll("li a"),a=>[a.href,a.textContent.trim()])])""")
    directory_urls=set()
    for name,links in actual:
        want=[x for x in current.values() if name in x['labels']]
        if name=='Korean Lessons':want.sort(key=lambda p:int(re.search(r'Lesson (\d+)',p['title'])[1]))
        else:want.sort(key=lambda p:p['date'],reverse=True)
        check([[p['url'],p['title']] for p in want]==links,'directory-list',w,'',name)
        directory_urls.update(k[0] for k in links)
    d['directory']=len(directory_urls)
    check(directory_urls=={p['url'] for p in current.values()},'directory-count',w)
    check(await pg.evaluate('document.documentElement.scrollWidth<=innerWidth+1'),'directory-overflow',w)
async def detail(pg,w,pid,d):
    p=current[pid]
    result=d['details'][pid]={}
    context=pg.context
    for kind in ('start','topic','title','body'):
        # Do not let an error document, aborted navigation or delayed script
        # interrupt the next independent test. Retain the visitor's real cache.
        for attempt in range(2):
            pg=await context.new_page()
            pg.set_default_timeout(11000)
            try:
                if kind=='start':
                    await goto(pg,BLOG+'/p/start-here.html')
                    await pg.locator('#article-directory ul[aria-label]').first.wait_for(state='attached',timeout=15000)
                    section=pg.locator('#article-directory details').filter(has=pg.locator('li a[href="'+p['url']+'"]')).first
                    await section.locator('summary').click()
                    link=section.locator('li a[href="'+p['url']+'"]')
                    # Blogger may still have a transparent layout layer over the directory.
                    # Check actionability with the real pointer, then hit-test the center too.
                    await link.evaluate("a=>a.scrollIntoView({block:'center',behavior:'instant'})")
                    await link.hover(timeout=9000)
                    await link.click(trial=True,timeout=9000)
                    centered=await link.evaluate("""async a=>{
                      await document.fonts.ready;
                      a.scrollIntoView({block:'center',behavior:'instant'});
                      const end=performance.now()+4000;
                      let good=0;
                      while(performance.now()<end){
                        await new Promise(requestAnimationFrame);
                        const r=a.getBoundingClientRect();
                        if(r.width && document.elementFromPoint(r.x+r.width/2,r.y+r.height/2)?.closest('a')===a){
                          if(++good>=3)return true;
                        }else good=0;
                      }
                      return false;
                    }""",timeout=14000)
                    check(centered,'link-center',w,pid)
                else:
                    if kind=='topic':
                        name=next(n for n in groups if n in p['labels'])
                        items=[a for a in reversed(list(current.values())) if name in a['labels']]
                        n=items.index(p)//10+1
                        await goto(pg,BLOG+'/search/label/'+quote(name)+('?bkc-page='+str(n) if n>1 else ''))
                        await listing(pg,n)
                    else:
                        term=p['title'] if kind=='title' else phrase(pid)
                        await goto(pg,BLOG+'/')
                        inp=pg.locator('form[aria-label="Search posts"] input[name=q]')
                        await inp.fill(term)
                        t=time.monotonic()
                        await inp.press('Enter',timeout=125000)
                        await pg.locator('.bkc-literal-search[data-status="complete"]').wait_for(timeout=75000)
                        result[kind+'Ms']=int(1000*(time.monotonic()-t))
                        result[kind+'Hash']=signature(term)
                        result[kind+'Rank']=await pg.locator('a.bkc-result-title').evaluate_all('(xs,u)=>xs.findIndex(a=>a.href===u)+1',p['url'])
                        check(result[kind+'Rank']==1,'rank',w,pid,kind)
                        card=pg.locator('article.bkc-literal-result').filter(has=pg.locator('a.bkc-result-title[href="'+p['url']+'"]')).first
                        marks=card.locator(('a.bkc-result-title' if kind=='title' else '.bkc-search-excerpt')+' mark:visible')
                        check(norm(term).casefold() in norm(' '.join(await marks.all_text_contents())).casefold(),'highlight',w,pid,kind)
                        check(not await pg.evaluate('window.bkcPremature'),'early-empty',w,pid,kind)
                    link=pg.locator('a.bkc-card-cover[href="'+p['url']+'"]:visible').first
                    await measure(pg,link,w,pid,kind)
                    popular=pg.locator('#PopularPosts2 a[href="'+p['url']+'"] img').first
                    result['popular']=bool(await popular.count())
                    if result['popular']:
                        toggle=pg.locator('button[aria-controls="bkc-site-guide"]').first
                        mobile=not await toggle.is_visible()
                        if mobile:
                            await pg.wait_for_load_state('load',timeout=20000)
                            await pg.evaluate("window.scrollTo({top:0,behavior:'instant'})")
                            await pg.wait_for_function("scrollY<2",timeout=4500)
                            await pg.locator('.hamburger-menu:visible').first.click(timeout=8500)
                        elif await toggle.get_attribute('aria-expanded')=='false':await toggle.click()
                        if mobile:
                            await pg.locator('#bkc-site-guide:not(.sidebar-invisible)').wait_for(state='visible',timeout=10000)
                        await popular.wait_for(state='visible',timeout=12000)
                        await popular.evaluate("i=>i.scrollIntoView({block:'center',behavior:'instant'})")
                        if await popular.is_visible():
                            await popular.hover()
                            check(await popular.evaluate('(i,u)=>i.naturalWidth>0 && i.closest("a").href===u',p['url']),'popular',w,pid)
                        else:problem('popular-hidden',w,pid)
                        if mobile:await pg.locator('#bkc-site-guide .sidebar-back:visible').first.click()
                        elif await toggle.get_attribute('aria-expanded')=='true':await toggle.click()
                        if mobile:await pg.locator('#bkc-site-guide.sidebar-invisible').wait_for(state='attached',timeout=9500)
                        await pg.locator('#bkc-site-guide').evaluate("async e=>{await new Promise(requestAnimationFrame);await Promise.allSettled(e.getAnimations().map(a=>a.finished))}")
                        await link.evaluate("a=>a.scrollIntoView({block:'center',behavior:'instant'})")
                result[kind]=await opened(pg,link,p)
                check(result[kind],'destination',w,pid,kind)
                if result[kind] and kind=='body':
                    root=pg.locator('#post-body-'+pid)
                    await root.evaluate(OPEN)
                    sample=await root.evaluate(MEASURE)
                    result['reader']=not sample['bad']
                    for code in sample['bad']:
                        problem(code,0 if code in {'reader-bare','reader-sound','reader-gloss','reader-meaning'} else w,pid,'live')
                break
            except Exception as e:
                desc=str(e).splitlines()[0].split(':')[0][:40] or type(e).__name__
                print(w,pid,kind,'attempt',attempt+1,desc,flush=True)
                if attempt==0 and ('Timeout' in type(e).__name__ or 'interrupted by another navigation' in str(e)):
                    report.setdefault('navigationRetries',[]).append([w,pid,kind,type(e).__name__])
                    continue
                problem('detail-'+kind,w,pid,type(e).__name__)
                result[kind]=False
                break
            finally:
                await pg.close()
# Reuse only identical successful, public feed responses within this run.
# Each viewport still navigates, renders, searches and follows each link independently.
# Cache only same-run public HTML, never credentials, redirects or failed pages.
templates={}
nav_locks={}
nav_limit=asyncio.Lock()
nav_cache={}
feed_cache={}
feed_lock=asyncio.Lock()
async def shared_feed(route,w):
    req=route.request
    if report.get('accessPending'):return await route.abort()
    if req.method!='GET':return await route.continue_()
    if req.is_navigation_request() and req.resource_type=='document':
        key=req.url
        parsed=urlsplit(key)
        query=parse_qs(parsed.query)
        if set(query)=={'bkc-page'} and (parsed.path=='/' or parsed.path.startswith('/search/label/')):
            # bkc-page is a client-side page number. Keep the URL and reuse only
            # the same path's document when checking further JS pagination.
            base=key.split('?')[0]
            if base in nav_cache:
                key=base
        term=query.get('q',[''])[0]
        # Keep the six first-visit tests, the newest article and daily individual
        # searches on the network. For mass edits, exercise the actual input,
        # URL, JS index, highlighting, thumbnail and navigation on the live shell.
        if len(report['targets'])>=8 and parsed.path=='/search' and term and term!='bkcXYZ9870985q':
            kind='title' if term in post_titles else 'body'
            if term not in latest_terms and (w,kind) in templates:
                status,h,raw=templates[w,kind]
                report['batchClientSearches'][str(w)]+=1
                return await route.fulfill(status=status,headers=h,body=raw)
        async with nav_locks.setdefault(key,asyncio.Lock()):
            if key not in nav_cache:
                for delay in (0,12,32):
                    await asyncio.sleep(delay)
                    async with nav_limit:
                        await asyncio.sleep(2.7)
                    resp=await route.fetch(max_redirects=0,timeout=18000)
                    body=await resp.body()
                    if (resp.status==200 or resp.status==404 and parsed.path=='/bkc-settings-audit-404.html') and b'<!doctype html' in body[:500].lower() and len(body)>8000:
                        headers={k:v for k,v in resp.headers.items() if k.lower() not in {'content-length','content-encoding','transfer-encoding','set-cookie','connection'}}
                        nav_cache[key]=(resp.status,headers,body)
                        break
                    print('Public HTML retry check',resp.status,len(body),urlsplit(key).path[:70],flush=True)
                    if resp.status in (301,302,303,307,308):
                        dest=urlsplit(urljoin(key,resp.headers.get('location','')))
                        where='same-site' if dest.hostname==parsed.hostname else 'external'
                        report.setdefault('redirectChecks',[]).append([w,parsed.path[:70],resp.status,where,delay])
                        if is_access_check(dest):
                            pending_access()
                            return await route.abort()
                        if resp.status in (302,303,307) and delay!=32:continue
                        return await route.abort()
                    if resp.status not in (429,503,502,504) and not (resp.status==200 and len(body)<1000):
                        return await route.fulfill(response=resp)
                else:return await route.fulfill(response=resp)
            status,headers,body=nav_cache[key]
        return await route.fulfill(status=status,headers=headers,body=body)
    if '/feeds/posts/summary?' not in req.url:return await route.continue_()
    async with feed_lock:
        if req.url not in feed_cache:
            for pause in (0,4,9):
                await asyncio.sleep(pause)
                resp=await route.fetch(max_redirects=0,timeout=14000)
                if resp.status not in (429,503):break
            if resp.status!=200:return await route.fulfill(response=resp)
            raw=await resp.body()
            try:assert json.loads(raw)['feed']['openSearch$totalResults']
            except Exception:return await route.fulfill(response=resp)
            feed_cache[req.url]=raw
        await route.fulfill(status=200,content_type='application/json; charset=utf-8',body=feed_cache[req.url])
async def device(browser,w,targets):
    await asyncio.sleep({1440:0,393:2,360:4}[w])
    d=report['devices'][str(w)]=dict(details={})
    ctx=await browser.new_context(viewport={'width':w,'height':960 if w==1440 else 840},locale='en-US',timezone_id='Asia/Seoul',service_workers='block')
    await ctx.route(re.compile(r'https?://[^/]*(?:doubleclick\.net|googlesyndication\.com|google-analytics\.com|googletagmanager\.com)/'),lambda r:r.abort())
    await ctx.route(re.compile(r'https?://(?:www\.)?youtube(?:-nocookie)?\.com/embed/'),lambda r:r.abort())
    await ctx.route(re.compile(r'^https://www[.]beyondkclass[.]com/'),lambda route:shared_feed(route,w))
    ctx.on('requestfailed',lambda req:print('image fetch failed',w,urlsplit(req.url).hostname,req.failure,flush=True) if req.resource_type=='image' and 'visitbusan' in req.url else None)
    await ctx.add_init_script("""window.bkcPremature=false;new MutationObserver(()=>{let s=document.querySelector('.bkc-literal-search[data-status="loading"]');if(s&&/No posts matched/.test(s.innerText))window.bkcPremature=true}).observe(document,{childList:true,subtree:true});""")
    pg=await ctx.new_page()
    pg.set_default_timeout(7000)
    async def extra():
        tab=await ctx.new_page()
        tab.set_default_timeout(7500)
        try:
            await directory(tab,w,d)
        except Exception as e:problem('directory',w,'',type(e).__name__)
        try:
            r=await tab.goto(BLOG+'/bkc-settings-audit-404.html',wait_until='domcontentloaded',timeout=85000)
            check(r.status==404 and await tab.locator('meta[http-equiv="Content-Security-Policy"]').count()>0,'error-policy',w)
            await goto(tab,BLOG+'/search?q=bkcXYZ9870985q')
            await tab.locator('.bkc-literal-search[data-status="complete"]').wait_for(timeout=75000)
            check('No posts matched' in await tab.locator('.bkc-literal-status').inner_text() and not await tab.evaluate("window.bkcPremature"),'empty',w)
        except Exception as e:problem('empty-test',w,'',type(e).__name__)
        async def batch(page,items):
            for pid in items:
                if report.get('accessPending'):return
                await detail(page,w,pid,d)
        if len(targets)<8:
            await batch(tab,targets)
        else:
            second=await ctx.new_page()
            second.set_default_timeout(7500)
            await asyncio.gather(batch(tab,targets[::2]),batch(second,targets[1::2]))
    try:
        await asyncio.gather(home(pg,w,d),extra())
        if report.get('accessPending'):return
        for pid in sorted({x[2] for x in issues if x[1]==w and x[2] in current}-set(targets)):
            if len(d['details'])>=len(targets)+5:
                problem('pending-detail',w,pid)
            else:await detail(pg,w,pid,d)
    finally:await ctx.close()
async def verify_repairs(browser):
    # Use only a disposable browser context with routed responses and a synthetic post.
    # No changes or requests are sent to the blog.
    import gzip
    home=nav_cache.get(BLOG+'/')
    source=html.fromstring((home[2] if home else get(BLOG+'/')).decode()).xpath('//script[@id="bkc-literal-search-script"]/text()')
    assert len(source)==1 and 'bkc-recovery-v1' in source[0]
    dest=BLOG+'/2026/01/check.html'
    stamp='2026-01-01T00:00:00Z'
    title='Weather '+'K'*180
    image='https://i.ytimg.com/vi/aaaaaaaaaaa/hqdefault.jpg'
    body='A middle phrase known only to this test.'
    row=dict(id='11',url=dest,updated=stamp,date=stamp,title=title,body=body,labels=['Korean Culture'],thumbnail=image)
    data=gzip.compress(json.dumps([row]).encode(),mtime=0)
    h=hashlib.sha256(data).hexdigest()
    manifest=dict(format=1,version=h,parts=[h],count=1)
    item={'id':{'$t':'tag:blogger.com,1999:blog-4159019859652747806.post-11'},'link':[{'rel':'alternate','href':dest}],'updated':{'$t':stamp},'published':{'$t':stamp},'title':{'$t':title},'category':[{'term':'Korean Culture'}],'media$thumbnail':{'url':image}}
    feed_data={'feed':{'openSearch$totalResults':{'$t':'1'},'openSearch$startIndex':{'$t':'1'},'entry':[item]}}
    mock='''<!doctype html><meta charset="utf-8"><style>
    body{margin:0}.bkc-card-cover{display:block;width:100%;height:40px}
    .bkc-card-cover img{width:70px;height:30px}h2{white-space:nowrap}
    </style><main id="Blog1"><div class="blog-posts"></div></main><script>'''+source[0]+'''</script>'''
    for w in widths:
        ctx=await browser.new_context(viewport={'width':w,'height':900},service_workers='block')
        count=0
        async def route(r):
            nonlocal count
            u=r.request.url
            if u.startswith(BLOG+'/search?'):return await r.fulfill(content_type='text/html',body=mock)
            if u.startswith(BLOG+'/feeds/'):return await r.fulfill(json=feed_data)
            if u==BLOG+'/sitemap.xml':return await r.fulfill(content_type='application/xml',body='<urlset><url><loc>'+dest+'</loc><lastmod>'+stamp+'</lastmod></url></urlset>')
            if u==PAGES+'manifest.json':return await r.fulfill(json=manifest,headers={'access-control-allow-origin':'*'})
            if u==PAGES+h+'.bin':
                count+=1
                return await r.fulfill(body=data if count>1 else b'damaged',headers={'access-control-allow-origin':'*'})
            if u==image:return await r.fulfill(content_type='image/svg+xml',body='<svg xmlns="http://www.w3.org/2000/svg" width="960" height="540"/>')
            await r.abort()
        try:
            await ctx.route('**/*',route)
            tab=await ctx.new_page()
            tab.set_default_timeout(6500)
            await tab.goto(BLOG+'/search?q=middle',wait_until='domcontentloaded')
            await tab.locator('.bkc-literal-search[data-status="complete"] .bkc-search-excerpt mark').first.wait_for()
            assert count==2 and await tab.locator('.bkc-search-excerpt mark').first.inner_text()=='middle'
            link=tab.locator('a.bkc-card-cover').first
            await link.evaluate("a=>a.href='/lost.html'")
            await tab.wait_for_function("""url=>{const a=document.querySelector('.bkc-card-cover'),i=a?.querySelector('img');return a?.href===url && i?.naturalWidth>0 && Math.abs(a.clientWidth*9/16-a.clientHeight)<2 && i.offsetWidth===a.clientWidth && document.documentElement.scrollWidth<=innerWidth+1}""",arg=dest)
            report.setdefault('recoveryTest',{})[str(w)]='pass'
        finally:await ctx.close()

post_titles=set()
latest_terms=set()
async def run_all():
    public_tests()
    report['batchClientSearches']={str(w):0 for w in widths}
    post_titles.update(x['title'] for x in current.values())
    newest=max(current.values(),key=lambda x:(x['date'],x['id']))
    latest_terms.add(newest['title'])
    if newest['id'] in articles:
        latest_terms.add(phrase(newest['id']))
    previous=old.get('posts',{})
    targets={list(current)[-1],newest['id']}
    # Repeat the known boundary cases even after an incomplete run loses its target list.
    regressions={'4336510475358132196','4720192905585802034','8458896903707349061','5864651319989772759'}
    targets.update(regressions.intersection(current))
    if previous:
        targets.update(k for k,v in posts.items() if previous.get(k,{}).get('stamp')!=v['stamp'] or (previous.get(k,{}).get('text') and previous[k]['text']!=v.get('text')))
        targets.update(x[2] for x in old.get('issues',[]) if x[2] in current and x[0]!='article-fetch')
    else:targets.update(list(current)[-2:])
    if any(x[0]=='incomplete' for x in old.get('issues',[])):
        # An unfinished run must not turn untested articles into successes.
        for pid in old.get('targets',[]):
            if pid not in current:continue
            if not all(old.get('devices',{}).get(str(w),{}).get('details',{}).get(pid,{}).get(k) for w in widths for k in ('start','topic','title','body','reader')):
                targets.add(pid)
    report['targets']=sorted(targets)
    if len(articles)!=len(current):
        # Never run searches without their inputs or publish a partial pass.
        if not any(x[0]=='incomplete' for x in issues):problem('incomplete',0,'','originals')
        return
    print('article checks complete',len(articles),'detailed checks',len(targets),flush=True)
    async with async_playwright() as pw:
        browser=await pw.chromium.launch()
        await audit(browser,BLOG,widths,current,posts,old,phrase,problem,report)
        await asyncio.gather(*(device(browser,w,sorted(targets)) for w in widths))
        try:await verify_repairs(browser)
        except Exception as err:
            import traceback
            traceback.print_exc(limit=3)
            problem('recovery-fixture',0,'',type(err).__name__)
        await browser.close()
    for w in widths:
        for pid,res in report['devices'][str(w)]['details'].items():
            main=posts[pid]['covers'].get(str(w))
            for k in ('title','body','topic'):
                other=res.get(k+'Sample')
                if main and other:check(main[0]==other[0] or (int(main[-1],16)^int(other[-1],16)).bit_count()<=8,'thumbnail-source',w,pid,k)
    if report.get('accessPending'):raise AccessPending()
    for delay in (0,15,30):
        try:
            await asyncio.sleep(delay)
            check(feed()==list(current.values()),'feed-changed')
            break
        except Exception:
            if delay==30:raise
# Shared live and cloud thumbnail checks. A batch captures one screenshot per listing
# page. Pointer events and styles are checked individually for every actual card.
FAST_JS=r"""async (a,settle)=>{
  const i=a.querySelector('img');
  const b=a.parentElement.querySelector('.bkc-card-topic');
  if(settle) {
    i.getBoundingClientRect();
    for(const animation of i.getAnimations()){
      if(animation.transitionProperty==='transform' && animation.playState!=='finished')animation.finish();
    }
  }
  const r=a.getBoundingClientRect(),ir=i.getBoundingClientRect(),s=getComputedStyle(i);
  const x=r.left+r.width/2,y=r.top+r.height/2;
  return {src:i.currentSrc,dim:[r.width,r.height],fit:s.objectFit,pos:s.objectPosition,sz:[i.naturalWidth,i.naturalHeight],
    badge:!!b&&b.getBoundingClientRect().bottom<=r.top+1,hit:document.elementFromPoint(x,y)?.closest('a')===a,
    over:a.matches(':hover'),scale:ir.width/r.width,url:a.href,x,y,box:[r.left+scrollX,r.top+scrollY,r.right+scrollX,r.bottom+scrollY]};
}"""
async def scan_cards(pg,w,n,byurl,found,cloud=False):
    cards=await listing(pg,n)
    items=await cards.element_handles()
    check(len(items)==min(10,len(current)-10*(n-1)),'page-count',w,'',n)
    if not items:raise RuntimeError('missing listing')
    await pg.evaluate("""async sel=>{
      const links=Array.from(document.querySelectorAll('a.bkc-card-cover,a.bkc-featured-cover-frame')).filter(a=>a.offsetWidth);
      for(const a of links)a.querySelector('img').loading='eager';
      await Promise.race([Promise.all(links.map(a=>a.querySelector('img').decode().catch(()=>null))),new Promise(r=>setTimeout(r,9000))]);
      await document.fonts.ready;
    }""",CARD)
    rows=[]
    await pg.mouse.move(1,1)
    for i,a in enumerate(items):
        pid=byurl.get(await a.evaluate('a=>a.href'))
        if not pid or pid in found:
            problem('unexpected-link',w,'',n)
            continue
        found.add(pid)
        try:
            await a.evaluate("""a=>a.scrollIntoView({block:'center',behavior:'instant'})""")
            before=await a.evaluate(FAST_JS,True)
            if not min(before['sz']):
                await a.evaluate("""async a=>{
                  for(let i=0;i<30;i++){const m=a.querySelector('img'); if(m.complete&&m.naturalWidth)return; await new Promise(r=>setTimeout(r,120))}
                }""")
                before=await a.evaluate(FAST_JS,True)
            await pg.mouse.move(before['x'],before['y'])
            # Check real transition timing per page and all suspect cards.
            if i==0:await pg.wait_for_timeout(285)
            during=await a.evaluate(FAST_JS,i!=0)
            await pg.mouse.move(1,1)
            if i==0:await pg.wait_for_timeout(285)
            after=await a.evaluate(FAST_JS,i!=0)
            def valid(b,h,f):
                return (not b['over'] and h['over'] and h['scale']>b['scale'] and not f['over']
                    and abs(f['scale']-b['scale'])<.001 and b['dim']==h['dim']==f['dim']
                    and b['src']==h['src']==f['src'] and b['hit'] and h['hit'] and f['hit'])
            if not valid(before,during,after):
                await pg.wait_for_timeout(400)
                before=await a.evaluate(FAST_JS,False)
                await pg.mouse.move(before['x'],before['y'])
                await pg.wait_for_timeout(410)
                during=await a.evaluate(FAST_JS,False)
                await pg.mouse.move(1,1)
                await pg.wait_for_timeout(410)
                after=await a.evaluate(FAST_JS,False)
                report.setdefault('coverRetries',[]).append([w,pid])
            check(valid(before,during,after),'hover',w,pid,'home')
            check(before['url']==current[pid]['url'] and before['hit'] and before['badge'] and min(before['sz']+before['dim'])>0 and before['src'].startswith('https://'),'frame',w,pid,'home')
            check(before['fit'] in ('contain','cover','scale-down') or abs(before['dim'][0]/before['dim'][1]-before['sz'][0]/before['sz'][1])<.03,'aspect',w,pid,'home')
            rows.append((pid,before,during,a))
        except Exception as err:problem('home',w,pid,type(err).__name__)
    await pg.evaluate("window.scrollTo({top:0,behavior:'instant'})")
    # Full page capture after settling: avoids sticky headers masking scrolled tiles.
    await pg.evaluate("""async()=>{await document.fonts.ready;await new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)))}""")
    shot=Image.open(io.BytesIO(await pg.screenshot(full_page=True,timeout=16000))).convert('RGB')
    for pid,b,h,element in rows:
        final=await element.evaluate(FAST_JS,True)
        clip=[round(v) for v in final['box']]
        if not (final['src']==b['src'] and b['dim']==final['dim'] and 0<=clip[0]<clip[2]<=shot.width and 0<=clip[1]<clip[3]<=shot.height):
            problem('frame',w,pid,'bounds')
            continue
        im=shot.crop(clip)
        if max(hi-lo for lo,hi in im.getextrema())<8:problem('frame',w,pid,'blank')
        l=im.convert('L').resize((9,8))
        fingerprint='%016x'%sum((l.getpixel((j%8,j//8))>l.getpixel((j%8+1,j//8)))<<j for j in range(64))
        sample=[signature(b['src']),b['fit'],b['pos'],round(h['scale'],3),*b['sz'],fingerprint]
        posts[pid]['covers'][str(w)]=sample
        prior_img=old.get('posts',{}).get(pid,{}).get('covers',{}).get(str(w))
        if old.get('visual')==3 and old.get('scope')==report.get('scope') and prior_img and prior_img!=sample:
            delta=(int(prior_img[-1],16)^int(sample[-1],16)).bit_count()
            if prior_img[0]!=sample[0]:
                report.setdefault('imageUrlChanges',[]).append([w,pid,delta])
            if prior_img[1:-1]!=sample[1:-1] or delta>(1 if prior_img[0]!=sample[0] else 8):problem('visual-change',w,pid,'home')
        if os.getenv('BKC_PROOFS') and pid in ('8458896903707349061','5864651319989772759',list(current)[-1]):
            im.save(Path(os.environ['BKC_PROOFS'])/(pid+'-'+str(w)+'.jpg'),quality=89)
    check(await pg.evaluate('document.documentElement.scrollWidth<=innerWidth+1'),'overflow',w,'',n)
    print('Covers',w,n,len(rows),len(issues),flush=True)


# Cloud component: official current feed, current sitemap, public search bundles,
# every live image and every link rendered by the versioned public listing code.
# The PC separately checks actual pages, start page, live search & navigation.
def listing_source():
    import zlib,base64
    return zlib.decompress(base64.b64decode(LISTING)).decode()

async def cloud_checks():
    global current,old
    import html as hx
    report.update(scope='catalog-and-covers',visual=3,liveStatus='requires independent desktop check',template=signature(listing_source()))
    try:old=json.loads(get('https://raw.githubusercontent.com/visionnomadj/beyond-k-class-search/site-reports/result.json'))
    except Exception:pass
    pages={}
    data=feed()
    if not data:raise ValueError('empty feed')
    current={p['id']:p for p in data}
    report['count']=len(data)
    for pid,p in current.items():
        posts[pid]=dict(path=urlsplit(p['url']).path,stamp=signature(json.dumps(p,sort_keys=True)),covers={})
    for pid in set(old.get('posts',{}))-set(current):problem('removed',0,pid)
    site=sitemap(BLOG+'/sitemap.xml')
    check(site=={p['url'] for p in data},'sitemap')
    report['checks']['sitemap']=len(site)
    manifest=json.loads(get(PAGES+'manifest.json'))
    for part in manifest['parts']:
        for post in prior(part):
            pid=post['id']
            if pid in search:raise ValueError('duplicate row')
            search[pid]=post
    report['checks']['index']=len(search)
    check(len(search)==len(data)==manifest['count'] and set(search)==set(current),'index-count')
    for pid,p in current.items():
        x=search.get(pid,{})
        check(all(x.get(k)==p[k] for k in ('id','date','url','updated','title','labels','thumbnail')) and bool((x.get('body') or '').strip()),'index-body',0,pid)
        posts[pid]['text']=signature(x.get('body',''))
    latest=data[-1]
    # Rendering only. The featured slot follows the latest entry; no article
    # document, count or thumbnail may be supplied by the template.
    shell=listing_source().replace('@@URL@@',hx.escape(latest['url'],quote=True)).replace('@@TITLE@@',hx.escape(latest['title']))
    def feed_page(start):
        subset=data[::-1][start-1:start-1+50]
        items=[]
        for post in subset:
            entry={'id':{'$t':'tag:blogger.com,1999:blog-4159019859652747806.post-'+post['id']},'published':{'$t':post['date']},'updated':{'$t':post['updated']},'title':{'$t':post['title']},'category':[{'term':l} for l in post['labels']],'link':[{'rel':'alternate','href':post['url']}]}
            if post.get('thumbnail'):entry['media$thumbnail']={'url':post['thumbnail']}
            items.append(entry)
        return {'feed':{'openSearch$totalResults':{'$t':str(len(data))},'openSearch$startIndex':{'$t':str(start)},'entry':items}}
    images={}
    locks={}
    async def assets(r):
        url=r.request.url
        u=urlsplit(url)
        if u.scheme!='https':return await r.abort()
        if u.netloc==urlsplit(BLOG).netloc and u.path=='/':return await r.fulfill(content_type='text/html; charset=utf-8',body=shell)
        if u.netloc==urlsplit(BLOG).netloc and u.path=='/feeds/posts/summary':
            return await r.fulfill(json=feed_page(int(parse_qs(u.query)['start-index'][0])))
        if url.startswith(PAGES+'manifest.json'):return await r.fulfill(json=manifest)
        if u.netloc==urlsplit(BLOG).netloc and url in permitted and not current[permitted[url]].get('thumbnail'):
            # Only new feed entries without a cover can require one public lookup.
            async with locks.setdefault(url,asyncio.Lock()):
                if url not in pages:
                    rr=await r.fetch(max_redirects=0,timeout=10000)
                    if rr.status!=200:return await r.abort()
                    pages[url]=await rr.body()
                return await r.fulfill(content_type='text/html; charset=utf-8',body=pages[url])
        if r.request.resource_type!='image' or u.hostname not in ('blogger.googleusercontent.com','lh3.googleusercontent.com','img.youtube.com','i.ytimg.com','upload.wikimedia.org','images.unsplash.com','archive.visitbusan.net','visionnomadj.github.io','1.bp.blogspot.com','2.bp.blogspot.com','3.bp.blogspot.com','4.bp.blogspot.com'):
            return await r.abort()
        async with locks.setdefault(url,asyncio.Lock()):
            if url not in images:
                try:
                    v=await r.fetch(max_redirects=0,timeout=13000)
                    if v.status!=200 or not v.headers.get('content-type','').startswith('image/'):
                        return await r.abort()
                    images[url]=(v.headers['content-type'],await v.body())
                except Exception:return await r.abort()
            mime,body=images[url]
            return await r.fulfill(content_type=mime,body=body)
    permitted={x['url']:x['id'] for x in data}
    async with async_playwright() as pw:
        browser=await pw.chromium.launch(**launch_settings())
        async def render(w):
            ctx=await browser.new_context(viewport={'width':w,'height':960},locale='en-US',timezone_id='Asia/Seoul',service_workers='block')
            await ctx.route('**/*',assets)
            page=await ctx.new_page()
            page.set_default_timeout(12000)
            d=report['devices'][str(w)]={}
            found=set()
            for n in range(1,(len(current)+9)//10+1):
                await page.goto(BLOG+'/'+('?bkc-page='+str(n) if n>1 else ''),wait_until='domcontentloaded')
                await scan_cards(page,w,n,permitted,found,True)
            d.update(seen=len(found),covers=sum(str(w) in p['covers'] for p in posts.values()))
            check(found==set(current) and d['covers']==len(data),'coverage',w)
            await ctx.close()
        await asyncio.gather(*(render(w) for w in widths))
        await browser.close()
    report['checks']['covers']=sum(len(p['covers']) for p in posts.values())
    report['checks']['assets']=len(images)
    check(report['checks']['covers']==3*len(current) and all(len(p['covers'])==3 for p in posts.values()),'coverage')
    check(feed()==data,'feed-changed')
    print('Public feed and covers only:',report['checks'],len(issues),flush=True)
def launch_settings():
    return {} if os.environ.get('GITHUB_ACTIONS') else {'channel':'chrome','headless':True}


# Compressed public listing CSS, thumbnail mapping and JS. No user records or login data.
LISTING=(
  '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'
)

if __name__=='__main__' and (os.environ.get('GITHUB_WORKFLOW')=='Public site checks' or '--covers' in __import__('sys').argv):
    try:asyncio.run(asyncio.wait_for(cloud_checks(),timeout=420))
    except Exception as e:
        import traceback
        traceback.print_exc(limit=5)
        problem('incomplete',0,'',type(e).__name__)
    report.update(seconds=round(time.monotonic()-started,1),status='review' if issues else 'pass')
    print(report['status'],report['seconds'],report['issues'][:5])
    Path('result.json').write_text(json.dumps(report,separators=(',',':')),encoding='utf8')
    raise SystemExit(0)
if __name__=='__main__':
    try:asyncio.run(asyncio.wait_for(run_all(),timeout=1050))
    except AccessPending:
        print('Verification required on checking network. Scan incomplete. No changes to articles.',flush=True)
    except Exception as e:
        import traceback
        traceback.print_exc(limit=4)
        problem('incomplete',0,'',type(e).__name__)
    if not issues:
        n=len(current)
        proof=report['checks']
        if not (n and proof.get('static') and proof.get('cold')==6 and all(proof.get(k)==n for k in ('articles','readers','index','sitemap')) and
                all(report.get('recoveryTest',{}).get(str(w))=='pass' and report.get('readingChecks',{}).get(str(w),{}).get('posts')==n and
                    all(report['devices'].get(str(w),{}).get(k)==n for k in ('seen','covers','directory')) and
                    all(report['devices'][str(w)]['details'].get(pid,{}).get(k) is True for pid in report['targets'] for k in ('reader','start','topic','title','body'))
                    for w in widths)):
            problem('incomplete',0,'','coverage')
    if report.get('accessPending'):
        # Keep individual diagnostics. A blocked run is never actionable or successful.
        report['interruptedChecks']=list(issues)
        issues[:]=[['incomplete',0,'','network verification']]
    report.update(seconds=round(time.monotonic()-started,1),status='review' if issues else 'pass')
    print(report['count'],report['seconds'],len(issues),issues[:6])
    Path('result.json').write_text(json.dumps(report,separators=(',',':')),encoding='utf8')
