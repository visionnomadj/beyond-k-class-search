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
