"""Daily reader-facing checks. Inputs are public. Never sign in or send an ad impression."""
import asyncio, datetime as dt, hashlib, io, json, os, re, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlsplit, quote, urljoin
from xml.etree import ElementTree as ET
from lxml import html
from PIL import Image
from playwright.async_api import async_playwright
from build import BLOG, PAGES, feed, get, prior, extract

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
    def read(p):
        time.sleep(1.38)
        pid=p['id']
        for pause,suffix in ((0,'?m=0'),(5,''),(15,'?m=1')):
            time.sleep(pause)
            try:
                raw=get(p['url']+suffix)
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
                text=extract(body)
                articles[pid]=text
                item=search.get(pid,{})
                check(all(item.get(k)==p[k] for k in ['url','title','updated']) and item.get('body')==text,'index-body',0,pid)
                posts[pid]['text']=signature(text)
                return
            except Exception as err:
                failures[pid]=[type(err).__name__,len(raw) if 'raw' in locals() else 0]
        return
    urls={p['url'] for p in data}
    with ThreadPoolExecutor(2) as pool:list(pool.map(read,data))
    retry=[p for p in data if p['id'] not in articles]
    if retry:
        print('Read retries',len(retry),list(failures.values())[:4],flush=True)
        time.sleep(6)
        with ThreadPoolExecutor(2) as pool:list(pool.map(read,retry))
    for p in data:
        if p['id'] not in articles:problem('article-fetch',0,p['id'],failures.get(p['id'],['unknown'])[0])
    report['checks']['articles']=len(articles)
    # Keep the browser phase outside the request burst of the article audit.
    time.sleep(45)
    def static_get(url):
        for pause in (0,12,45):
            time.sleep(pause)
            try:
                raw=get(url)
                if len(raw)>0 and (not url.endswith('.html') or len(raw)>8000):return raw
            except Exception as e:print('Static retry',type(e).__name__,url,flush=True)
        raise ValueError('Could not verify public document')
    for host in (BLOG,'https://beyondkclass.com'):
        try:
            ad=static_get(host+'/ads.txt').decode().strip()
            check('google.com, pub-2290085119198225, DIRECT, f08c47fec0942fa0' in ad.splitlines(),'ads-txt')
        except Exception:problem('ads-fetch')
    try:
        check('Sitemap:' in static_get(BLOG+'/robots.txt').decode(),'robots')
        for path in ['/','/search/label/K-Pop','/p/privacy-policy.html','/p/start-here.html','/search?q=19','/search?q=bkcNoHit298136']:
            time.sleep(.65)
            r=html.fromstring(static_get(BLOG+path).decode())
            policy=r.xpath('//meta[@http-equiv="Content-Security-Policy"]/@content')
            check(any('script-src-elem' in s and 'googlesyndication' not in s for s in policy)==path.startswith('/search?'),'policy')
            if path=='/':check(len(r.xpath('//meta[@name="description"]/@content')[0])>40,'description')
            if 'privacy' in path:check(all(v in r.text_content() for v in ['Google Analytics','GitHub Pages']),'privacy')
    except Exception:problem('static-page')
    report['checks']['static']=True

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
    await pg.wait_for_timeout(65)
    a=await link.evaluate(JS)
    await link.hover(timeout=3500)
    await link.evaluate("""async a=>{await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));await Promise.allSettled(a.querySelector("img").getAnimations().map(x=>x.finished))}""")
    b=await link.evaluate(JS)
    await pg.mouse.move(1,1)
    await link.evaluate("""async a=>{await new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(resolve)));await Promise.allSettled(a.querySelector("img").getAnimations().map(x=>x.finished))}""")
    c=await link.evaluate(JS)
    check(a['url']==current[pid]['url'] and a['hit'] and a['badge'] and min(a['sz']+a['dim'])>0 and a['src'].startswith('https://'),'frame',w,pid,scope)
    check(b['over'] and b['scale']>a['scale'] and not c['over'] and abs(c['scale']-a['scale'])<.001 and a['dim']==b['dim']==c['dim'],'hover',w,pid,scope)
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
        await pg.reload(wait_until='domcontentloaded',timeout=85000)
        if scope in ('home','topic'):
            await pg.locator('.blog-posts[data-bkc-page]').wait_for(state='attached',timeout=15000)
        else:
            await pg.locator('.bkc-literal-search[data-status="complete"]').wait_for(timeout=75000)
        await single_measure(pg,link,w,pid,scope)

async def goto(pg,u):
    r=await pg.goto(u,wait_until='domcontentloaded',timeout=22000)
    if not r or r.status>=400:raise RuntimeError('HTTP')
async def opened(pg,l,p):
    await l.click(timeout=75000)
    await pg.wait_for_selector('#post-body-'+p['id'],state='attached',timeout=75000)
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
    await pg.locator(f'.blog-posts[data-bkc-page="{page}"]').wait_for(state='attached',timeout=75000)
    return pg.locator(CARD)
async def home(pg,w,d):
    byurl={v['url']:k for k,v in current.items()}
    found=set()
    for n in range(1,1+(len(current)+9)//10):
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
    for kind in ('start','topic','title','body'):
        try:
            if kind=='start':
                await goto(pg,BLOG+'/p/start-here.html')
                await pg.locator('#article-directory ul[aria-label]').first.wait_for(state='attached',timeout=15000)
                section=pg.locator('#article-directory details').filter(has=pg.locator('li a[href="'+p['url']+'"]')).first
                await section.locator('summary').click()
                link=section.locator('li a[href="'+p['url']+'"]')
                await link.evaluate("a=>a.scrollIntoView({block:'center',behavior:'instant'})")
                check(await link.evaluate("""a=>{let r=a.getBoundingClientRect();return document.elementFromPoint(r.x+r.width/2,r.y+r.height/2)?.closest('a')===a}"""),'link-center',w,pid)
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
                    await inp.press('Enter',timeout=75000)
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
                        await pg.evaluate("window.scrollTo({top:0,behavior:'instant'})")
                        await pg.locator('.hamburger-menu:visible').first.click(timeout=8500)
                    elif await toggle.get_attribute('aria-expanded')=='false':await toggle.click()
                    await popular.wait_for(state='visible',timeout=8500)
                    await popular.evaluate("i=>i.scrollIntoView({block:'center',behavior:'instant'})")
                    if await popular.is_visible():
                        await popular.hover()
                        check(await popular.evaluate('(i,u)=>i.naturalWidth>0 && i.closest("a").href===u',p['url']),'popular',w,pid)
                    else:problem('popular-hidden',w,pid)
                    if mobile:await pg.locator('#bkc-site-guide .sidebar-back:visible').first.click()
                    elif await toggle.get_attribute('aria-expanded')=='true':await toggle.click()
                    await pg.locator('#bkc-site-guide').evaluate("e=>Promise.allSettled(e.getAnimations().map(a=>a.finished))")
            result[kind]=await opened(pg,link,p)
            check(result[kind],'destination',w,pid,kind)
        except Exception as e:
            problem('detail-'+kind,w,pid,type(e).__name__)
            print(w,pid,kind,str(e).splitlines()[0][:120])
            result[kind]=False
# Reuse only identical successful, public feed responses within this run.
# Each viewport still navigates, renders, searches and follows each link independently.
# Cache only same-run public HTML, never credentials, redirects or failed pages.
nav_locks={}
nav_limit=asyncio.Lock()
nav_cache={}
feed_cache={}
feed_lock=asyncio.Lock()
async def shared_feed(route):
    req=route.request
    if req.method!='GET':return await route.continue_()
    if req.is_navigation_request() and req.resource_type=='document':
        key=req.url
        async with nav_locks.setdefault(key,asyncio.Lock()):
            if key not in nav_cache:
                for delay in (0,12,32):
                    await asyncio.sleep(delay)
                    async with nav_limit:
                        await asyncio.sleep(.6)
                        resp=await route.fetch(max_redirects=0,timeout=18000)
                    body=await resp.body()
                    if resp.status in (200,404) and b'<!doctype html' in body[:500].lower() and len(body)>8000:
                        headers={k:v for k,v in resp.headers.items() if k.lower() not in {'content-length','content-encoding','transfer-encoding','set-cookie','connection'}}
                        nav_cache[key]=(resp.status,headers,body)
                        break
                    print('Public HTML retry check',resp.status,len(body),urlsplit(key).path[:70],flush=True)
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
    await ctx.route(re.compile(r'^https://www[.]beyondkclass[.]com/'),shared_feed)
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
        for pid in targets:await detail(tab,w,pid,d)
    try:
        await asyncio.gather(home(pg,w,d),extra())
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

async def run_all():
    public_tests()
    previous=old.get('posts',{})
    targets={list(current)[-1]}
    if previous:
        targets.update(k for k,v in posts.items() if previous.get(k,{}).get('stamp')!=v['stamp'] or (previous.get(k,{}).get('text') and previous[k]['text']!=v.get('text')))
        targets.update(x[2] for x in old.get('issues',[]) if x[2] in current and x[0]!='article-fetch')
    else:targets.update(list(current)[-2:])
    if len(articles)!=len(current):
        problem('incomplete',0,'','originals')
        targets.intersection_update(articles)
    report['targets']=sorted(targets)
    print('article checks complete',len(articles),'detailed checks',len(targets),flush=True)
    async with async_playwright() as pw:
        browser=await pw.chromium.launch()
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
    for delay in (0,15,30):
        try:
            await asyncio.sleep(delay)
            check(feed()==list(current.values()),'feed-changed')
            break
        except Exception:
            if delay==30:raise
if __name__=='__main__':
    try:asyncio.run(asyncio.wait_for(run_all(),timeout=790))
    except Exception as e:
        import traceback
        traceback.print_exc(limit=4)
        problem('incomplete',0,'',type(e).__name__)
    report.update(seconds=round(time.monotonic()-started,1),status='review' if issues else 'pass')
    print(report['count'],report['seconds'],len(issues),issues[:6])
    Path('result.json').write_text(json.dumps(report,separators=(',',':')),encoding='utf8')
