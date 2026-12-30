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

async def exclude_qa_traffic(ctx):
    # Opt out before any real or replayed site navigation. Never touch reader profiles.
    await ctx.add_cookies([{'url':BLOG+'/', 'name':'_ns','value':'2','secure':True,'sameSite':'Lax'}])
    await ctx.add_init_script("""if (location.hostname === 'www.beyondkclass.com') {
        window['ga-disable-G-4XBPJ0BKLM'] = true;
    }""")
    await ctx.route(re.compile(r'^https?://(?:[^/]+\.)?(?:googletagmanager\.com|google-analytics\.com|analytics\.google\.com|googlesyndication\.com|doubleclick\.net)/'),lambda r:r.abort())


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
    await exclude_qa_traffic(ctx)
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
    await exclude_qa_traffic(ctx)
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
            self.conn.request('GET',target.path+('?'+target.query if target.query else ''),headers={'Accept-Encoding':'gzip','User-Agent':'BeyondKClass-PublicCheck/1.0','Cookie':'_ns=2'})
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

def wiki_pair(src):
    u=urlsplit(src)
    if u.scheme!='https' or u.netloc!='upload.wikimedia.org' or u.query or u.fragment:return []
    m=re.fullmatch(r'/wikipedia/commons/(?:thumb/)?(\w/\w\w/([^/]+\.(?:jpg|jpeg|png)))(?:/960px-\2)?',u.path,re.I)
    if not m:return []
    base='https://upload.wikimedia.org/wikipedia/commons/'
    pair=[signature(base+m[1]),signature(base+'thumb/'+m[1]+'/960px-'+m[2])]
    return pair if signature(src) in pair else []

def same_asset(src,a,b):
    pair=wiki_pair(src)
    if len(pair)!=2 or set(pair)!={a[0],b[0]} or a[1:4]!=b[1:4] or min(a[4:6]+b[4:6])<=0:return False
    if not int(a[-1],16) or not int(b[-1],16) or abs(a[4]*b[5]/(b[4]*a[5])-1)>=.003:return False
    delta=(int(a[-1],16)^int(b[-1],16)).bit_count()
    # Only verified original / 960px Wikimedia variants can differ by three gradient bits.
    verified={
        '9dc8707030c1892ebb70':{(940,670),(960,684)},
        'f3db2219cd6029f00352':{(6000,4000),(960,640)}
    }
    if verified.get(pair[0])=={tuple(a[4:6]),tuple(b[4:6])}:return delta<=3
    return min(a[4],b[4])>=960 and delta<=1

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
        if wiki_pair(a['src']):posts[pid]['sizePair']=wiki_pair(a['src'])
        if old.get('visual')==2 and prior_img and prior_img!=sample:
            delta=(int(prior_img[-1],16)^int(sample[-1],16)).bit_count()
            if prior_img[0]!=sample[0]:
                report.setdefault('imageUrlChanges',[]).append([w,pid,delta])
            if not same_asset(a['src'],prior_img,sample) and (prior_img[1:-1]!=sample[1:-1] or delta>(1 if prior_img[0]!=sample[0] else 8)):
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
    # The document title can be an editorial SEO title. Check it against the
    # independent public response. The visible article heading must still match.
    if pg.url.split('?')[0].split('#')[0]!=p['url'] or canonical!=p['url'] or not norm(title):return False
    heading=await pg.locator('#post-body-'+p['id']).evaluate('''body=>{
      const article=body.closest('.post');
      const h=article && article.querySelector(':scope > .post-title.entry-title');
      return h && h.getClientRects().length && getComputedStyle(h).visibility==='visible' ? h.innerText : '';
    }''')
    if norm(heading)!=norm(p['title']):return False
    if norm(title)==norm(p['title']):return True
    data=DOCS.get(p['id'])
    if not data:return False
    source=html.fromstring(data.decode('utf8'))
    return norm(title)==norm(source.findtext('.//title') or '')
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
    await exclude_qa_traffic(ctx)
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
        await exclude_qa_traffic(ctx)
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
    expected=min(10,len(current)-10*(n-1))
    # Never measure a placeholder. A single asset fetch (including its retry)
    # may outlast a 9s decode race. Wait only for pending cards and re-read
    # the nodes after any replacement by the theme. A timeout is still a failure.
    await pg.evaluate("""async expected => {
      const deadline=performance.now()+32000;
      const links=()=>Array.from(document.querySelectorAll('a.bkc-card-cover,a.bkc-featured-cover-frame')).filter(a=>a.offsetWidth);
      let previous=[],good=0;
      while(performance.now()<deadline){
        const now=links().map(a=>a.querySelector('img'));
        for(const m of now)if(m && m.loading!=='eager')m.loading='eager';
        if(now.length===expected && now.every((m,i)=>m && m===previous[i] && m.complete && m.naturalWidth && m.naturalHeight && m.currentSrc)){
          if(++good>=2)break;
        } else good=0;
        previous=now;
        await new Promise(resolve=>setTimeout(resolve,good?32:95));
      }
      await document.fonts.ready;
    }""",expected)
    items=await cards.element_handles()
    check(len(items)==expected,'page-count',w,'',n)
    if not items:raise RuntimeError('missing listing')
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
            if not min(before['sz']) or not before['src']:
                problem('frame',w,pid,'image did not load')
                # Incomplete images have no valid visual fingerprint. Keep the
                # frame and coverage failure instead of inventing a design change.
                continue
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
        if not int(fingerprint,16) and min(b['sz'])>0:
            # Repaint a suspect tile in the viewport. A second empty result is a real warning.
            await element.evaluate("a=>a.scrollIntoView({block:'center',behavior:'instant'})")
            await pg.evaluate("()=>new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)))")
            fresh=await element.evaluate(FAST_JS,True)
            if fresh['src']==b['src'] and fresh['dim']==b['dim']:
                repaint=await element.screenshot(timeout=5000)
                fingerprint=thumb(repaint)
            if not int(fingerprint,16):problem('frame',w,pid,'empty-gradient')
        sample=[signature(b['src']),b['fit'],b['pos'],round(h['scale'],3),*b['sz'],fingerprint]
        posts[pid]['covers'][str(w)]=sample
        if wiki_pair(b['src']):posts[pid]['sizePair']=wiki_pair(b['src'])
        prior_img=old.get('posts',{}).get(pid,{}).get('covers',{}).get(str(w))
        if prior_img and prior_img[-1]=='0000000000000000' and min(prior_img[4:6])>0:
            siblings=[v[-1] for k,v in old['posts'][pid]['covers'].items() if k!=str(w) and v[:-1]==prior_img[:-1] and int(v[-1],16)]
            if len(siblings)==2 and siblings[0]==siblings[1]:
                prior_img=prior_img[:-1]+[siblings[0]]
        if old.get('visual')==3 and old.get('scope')==report.get('scope') and prior_img and prior_img!=sample:
            delta=(int(prior_img[-1],16)^int(sample[-1],16)).bit_count()
            if prior_img[0]!=sample[0]:
                report.setdefault('imageUrlChanges',[]).append([w,pid,delta])
            if not same_asset(b['src'],prior_img,sample) and not same_lesson(pid,prior_img,sample) and (prior_img[1:-1]!=sample[1:-1] or delta>(1 if prior_img[0]!=sample[0] else 8)):problem('visual-change',w,pid,'home')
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

class CoverTransport:
    """One request per URL for all viewport checks. Respect a host's backoff."""
    def __init__(self):
        self.cache={}
        self.locks={}
        self.failed=set()
        self.media_lock=asyncio.Lock()
        self.media_next=0
        self.media_backoff=0

    async def __call__(self,r,u):
        url=r.request.url
        async with self.locks.setdefault(url,asyncio.Lock()):
            if url in self.failed:return await r.abort()
            if url not in self.cache:
                if u.hostname=='upload.wikimedia.org':
                    async with self.media_lock:
                        await self.load(r,u,True)
                else:await self.load(r,u,False)
                if url not in self.cache:
                    self.failed.add(url)
                    return await r.abort()
            mime,body=self.cache[url]
            return await r.fulfill(content_type=mime,body=body)

    async def load(self,r,u,media):
        import email.utils
        started=time.monotonic()
        extra={}
        if media:
            extra['headers']={'User-Agent':'BeyondKClassLinkCheck/1.1 (+https://www.beyondkclass.com/; https://github.com/visionnomadj/beyond-k-class-search) Playwright'}
        for attempt in range(2):
            delay=.8
            if media:
                now=time.monotonic()
                until=max(self.media_next,self.media_backoff)
                if until>started+18:return
                if now<until:await asyncio.sleep(until-now)
                self.media_next=time.monotonic()+1.25
            try:
                res=await r.fetch(max_redirects=0,timeout=13500,**extra)
                if res.status in (403,404,410,429,503):
                    print('Image HTTP',u.hostname,res.status,flush=True)
                    if res.status in (403,404,410):return
                    h=res.headers.get('retry-after','').strip()
                    try:delay=int(h) if h.isdigit() else email.utils.parsedate_to_datetime(h).timestamp()-time.time()
                    except Exception:delay=8
                    delay=max(3,delay+.25)
                    if media:self.media_backoff=time.monotonic()+delay
                    if time.monotonic()+delay>started+18:return
                elif res.status==200 and res.headers.get('content-type','').startswith('image/'):
                    data=await res.body()
                    if data:
                        self.cache[r.request.url]=(res.headers['content-type'],data)
                        return
            except Exception as error:
                print('Image transport',u.hostname,type(error).__name__,flush=True)
            if not attempt:
                report['imageRetries']=report.get('imageRetries',0)+1
                await asyncio.sleep(delay)

# These proxy IDs and their matching original asset URLs were checked against
# the public post, previous known-good cloud run and live desktop run.
# Never infer a picture from an article title or reuse it on a new revision.
LESSON_SOURCES={
    '3158610672161045962':(20,'9fceda6a3e70daef8e76','2c154a71151504881892'),
    '61537795913944440':(18,'ec2daf1730c5a23aaae4','7bee22e9e4766e0b30ab'),
    '9073213889929571395':(17,'4f0e57866d650daf879b','f59e642b297165f36161'),
    '1767663580899905436':(16,'df20104ab10d5e63848b','1434f1860af78ffb73bb'),
    '8848477494550305448':(15,'8a8d8f17538b1a20f191','ab6166539999af82f272'),
    '6807561749768156516':(14,'ec2b07de0bc6e3774a6f','fef4d28367d9f95b464b'),
    '1465791512432407306':(13,'288f2f3e2a94210e52df','944b4bfcf7c3814ab6c3'),
    '2057255155612118684':(12,'822ea968f12f0cb58591','6a31e45be65a2a6c2379'),
    '4865103331151908952':(11,'62114f0f6a4d4cc240b8','3e318c77fccb47261981'),
    '3791158679202400961':(9,'3246c205d4308e1e3312','790b10cbd2eb6d4e8ef6'),
    '1540955040915733399':(8,'d6a81f03a159879b2af4','173f623bacdd1f458d1c'),
    '8547765061295277426':(7,'672dca611ce3f69912d9','adabe8972d87782e6d2b'),
    '1130180051824557880':(6,'c24351fcafcda2d35579','577a89f9d9cca59b8a65'),
    '3374698756850738004':(5,'8da495a108662b98979c','b9a3893f86cf4a6bdbdf'),
    '5771475738272917136':(4,'f3c988ba1ad24f7c61ec','2ee8cd4a32610cbeaad2'),
    '1566446022575053286':(3,'0c6e4ae98a50c3d401ce','336298bcc1bb2d46c9e2'),
    '3063074937930627906':(2,'47133980a9eb6a85a7e3','0d59f0122790c9097360'),
    '3575004845497226398':(1,'cf7c712bb998a6496277','957d5c8a475bc8c77276'),
}

def lesson_url(number):
    return f'https://visionnomadj.github.io/beyond-k-class-audio/lesson-{number:03d}-visual.png'

def same_lesson(pid,a,b):
    if pid not in LESSON_SOURCES or a[1:4]!=b[1:4]:return False
    number,proxy,_=LESSON_SOURCES[pid]
    original=signature(lesson_url(number))
    shapes={proxy:[960,540],original:[1200,675]}
    if a[0]==b[0] or set(shapes)!={a[0],b[0]}:return False
    if any(row[4:6]!=shapes[row[0]] or not int(row[6],16) for row in (a,b)):return False
    # Preserve the existing eight-bit same-image tolerance on verified pairs.
    return (int(a[6],16)^int(b[6],16)).bit_count()<=8

def lesson_fallbacks(data,prior_report):
    # Old proxy references can expire together. The reader's fallback parser
    # needs the actual first image, even when a thumbnail was in the summary.
    pages={}
    pending={}
    provided={}
    report['lessonSources']=provided
    def remember(p,src,via):
        pid=p['id']
        if src!=lesson_url(LESSON_SOURCES[pid][0]):return
        pages[p['url']]=f'<div id="post-body-{pid}"><img src="{src}"></div>'
        provided[pid]={'stamp':posts[pid]['stamp'],'source':src,'via':via}
    for index,p in enumerate(reversed(data)):
        pid=p['id']
        if pid not in LESSON_SOURCES:continue
        number,_,stamp=LESSON_SOURCES[pid]
        prev=prior_report.get('lessonSources',{}).get(pid,{})
        if stamp==posts[pid]['stamp'] or (prev.get('stamp')==posts[pid]['stamp'] and prev.get('source')==lesson_url(number)):
            remember(p,lesson_url(number),'revision')
        else:
            pending.setdefault(index//10*10+1,{})[pid]=p
    for start,wanted in pending.items():
        try:
            page=json.loads(get(f'{BLOG}/feeds/posts/default?alt=json&max-results=10&start-index={start}'))['feed']
            for row in page.get('entry',[]):
                pid=row['id']['$t'].split('.post-')[-1]
                p=wanted.get(pid)
                if not p or row['updated']['$t']!=p['updated']:continue
                if not any(x.get('rel')=='alternate' and x.get('href')==p['url'] for x in row['link']):continue
                doc=html.fragment_fromstring(row.get('content',{}).get('$t',''),create_parent='article')
                first=doc.xpath('.//img[@src]|.//iframe[@src]')
                if first and first[0].tag=='img':remember(p,first[0].get('src'),'public-feed')
        except Exception as e:
            print('Lesson source feed',start,type(e).__name__,flush=True)
            # A missing feed entry still requires the actual article below.
            break
    report['checks']['lessonFallbacks']=len(pages)
    return pages


def public_reader_check(data,search):
    lesson_numbers=[]
    checked=0
    for entry in data:
        pid=entry['id']
        title=entry['title']
        course=re.match(r'^Lesson (\d+) ',title)
        if course:
            lesson_numbers.append(int(course[1]))
            if not {'Beginner Korean 20','Korean Lessons'}.issubset(entry['labels']):
                problem('lesson-label',0,pid,'missing course label')
        text=search.get(pid,{}).get('body','')
        if not text:continue
        checked+=1
        if re.search(r'(?:🌿\s*)?(?:Natural nuance|Natural feeling|Natural note|Listening focus)\s*[:·]',text,re.I):
            problem('article-heading',0,pid,'repeated generic heading')
        if re.search(r'(?i)\b(?:an? illustration created for Beyond K Class|image prompt|generated illustration|placeholder image|note to editor)\b',text):
            problem('article-caption',0,pid,'production note')
        if re.search(r'(?i)\bpronunciation in recording order\b|🔊\s*(?:Reading aid|Learner reading)\s*[:·]',text):
            problem('article-romanization',0,pid,'separate reading row')
        for question in re.findall(r'\bQ\d+\.\s*(.{1,700}?)\s*(?:\d\d )?Show answer\b',text):
            stem=re.sub(r'\([^()]*\)','',question)
            def money(s):
                return {(a or b).replace(',','') for a,b in re.findall(r'(?:₩\s*(\d[\d,]*)|(\d[\d,]*)\s*(?:won|KRW)\b)',s,re.I)}
            if re.search(r'\bwhich (?:expression|number|word|phrase|one|price)\b',stem,re.I) and money(stem)&money(' '.join(re.findall(r'\(([^()]*)\)',question))):
                problem('article-quiz',0,pid,'choice gloss reveals the requested price')
    if sorted(lesson_numbers)!=list(range(1,21)):problem('lesson-label',0,'','incomplete lesson series')
    if checked!=len(data):problem('incomplete',0,'','editorial coverage')
    report['checks'].update(lessonLabels=len(lesson_numbers),editorialText=checked)

async def cloud_checks():
    global current,old
    import html as hx
    report.update(scope='catalog-and-covers',visual=3,liveStatus='requires independent desktop check',template=signature(listing_source()))
    try:old=json.loads(get('https://raw.githubusercontent.com/visionnomadj/beyond-k-class-search/site-reports/result.json'))
    except Exception:pass
    data=feed()
    if not data:raise ValueError('empty feed')
    current={p['id']:p for p in data}
    report['count']=len(data)
    for pid,p in current.items():
        posts[pid]=dict(path=urlsplit(p['url']).path,stamp=signature(json.dumps(p,sort_keys=True)),covers={})
    pages=lesson_fallbacks(data,old)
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
    public_reader_check(data,search)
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
    transport=CoverTransport()
    images=transport.cache
    locks={}
    async def assets(r):
        url=r.request.url
        u=urlsplit(url)
        if u.scheme!='https':return await r.abort()
        if u.netloc==urlsplit(BLOG).netloc and u.path=='/':return await r.fulfill(content_type='text/html; charset=utf-8',body=shell)
        if u.netloc==urlsplit(BLOG).netloc and u.path=='/feeds/posts/summary':
            return await r.fulfill(json=feed_page(int(parse_qs(u.query)['start-index'][0])))
        if url.startswith(PAGES+'manifest.json'):return await r.fulfill(json=manifest)
        if u.netloc==urlsplit(BLOG).netloc and url in permitted:
            # The actual fallback also runs when stale thumbnail candidates fail.
            async with locks.setdefault(url,asyncio.Lock()):
                if url not in pages:
                    pages[url]=None
                    try:
                        rr=await r.fetch(max_redirects=0,timeout=5600)
                        report.setdefault('sourceHTTP',{})[permitted[url]]=rr.status
                        if rr.status==200:
                            raw=await rr.body()
                            doc=html.fromstring(raw.decode())
                            if doc.xpath('//link[@rel="canonical"]/@href')==[url] and doc.get_element_by_id('post-body-'+permitted[url],None) is not None:
                                pages[url]=raw
                    except Exception as e:
                        report.setdefault('sourceHTTP',{})[permitted[url]]=type(e).__name__
                if not pages[url]:return await r.abort()
                return await r.fulfill(content_type='text/html; charset=utf-8',body=pages[url])
        if r.request.resource_type!='image' or u.hostname not in ('blogger.googleusercontent.com','lh3.googleusercontent.com','img.youtube.com','i.ytimg.com','upload.wikimedia.org','images.unsplash.com','archive.visitbusan.net','visionnomadj.github.io','1.bp.blogspot.com','2.bp.blogspot.com','3.bp.blogspot.com','4.bp.blogspot.com'):
            return await r.abort()
        await transport(r,u)
    permitted={x['url']:x['id'] for x in data}
    async with async_playwright() as pw:
        browser=await pw.chromium.launch(**launch_settings())
        async def render(w):
            ctx=await browser.new_context(viewport={'width':w,'height':960},locale='en-US',timezone_id='Asia/Seoul',service_workers='block')
            await exclude_qa_traffic(ctx)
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
'3oHwBx0LDv8/W313Dg=='
)

if __name__=='__main__' and (os.environ.get('GITHUB_WORKFLOW')=='Public site checks' or '--covers' in __import__('sys').argv):
    try:asyncio.run(asyncio.wait_for(cloud_checks(),timeout=420))
    except Exception as e:
        import traceback
        traceback.print_exc(limit=5)
        problem('incomplete',0,'',type(e).__name__)
    if os.environ.get('GITHUB_WORKFLOW')=='Public site checks' and any(
            issue[0] in ('home','coverage','frame','incomplete','index-fetch','listing') for issue in issues):
        # Keep the first measurements. Never overwrite a content or visual warning
        # with a second attempt. Retry only incomplete transport / coverage runs.
        first=list(issues)
        missing={row[2] for row in first if row[0] in ('home','frame') and row[2]}
        if all(row[0] in ('home','coverage','frame','incomplete','index-fetch','listing') or
               (row[0]=='visual-change' and row[2] in missing) for row in first):
            first_posts={k:(v.get('stamp'),v.get('path')) for k,v in posts.items()}
            report['firstIssues']=first
            report['firstChecks']=dict(report['checks'])
            for store in (search,posts,report['devices'],report['checks']):store.clear()
            issues.clear()
            time.sleep(12)
            try:
                asyncio.run(asyncio.wait_for(cloud_checks(),timeout=420))
                if first_posts and first_posts!={k:(v.get('stamp'),v.get('path')) for k,v in posts.items()}:
                    problem('feed-changed')
            except Exception as e:problem('incomplete',0,'',type(e).__name__)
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
