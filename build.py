"""Build immutable search bundles using only published Beyond K Class posts."""
from concurrent.futures import ThreadPoolExecutor
import time, hashlib, gzip, json, os, re, subprocess
from pathlib import Path
from lxml import html

BLOG = 'https://www.beyondkclass.com'
PAGES = 'https://visionnomadj.github.io/beyond-k-class-search/'
OUT = Path('public')
def require(check, reason):
    if not check:
        raise ValueError(reason)

def get(url):
    # This is Blogger's public self-view opt-out. Only send it on our own host.
    preferences = (b'# Netscape HTTP Cookie File\nwww.beyondkclass.com\tFALSE\t/\tTRUE\t0\t_ns\t2\n'
                   if url.startswith(BLOG+'/') else b'')
    return subprocess.run(['curl','--cookie','-','--proto','=https','--location','--max-redirs','4','--proto-redir','=https','-fsS','--compressed','--max-time','20',
                           '--retry','2','--retry-delay','1',url],input=preferences,check=True,capture_output=True).stdout

def encode(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':')).encode()

def digest(b):
    return hashlib.sha256(b).hexdigest()

def feed():
    items = {}
    total = None
    while total is None or len(items)<total:
        start = len(items)+1
        url = f'{BLOG}/feeds/posts/summary?alt=json&max-results=50&start-index={start}'
        page = json.loads(get(url))['feed']
        n = int(page['openSearch$totalResults']['$t'])
        require((total is None or total==n) and int(page['openSearch$startIndex']['$t'])==start,'Feed changed during build')
        total = n
        require(page.get('entry') or n==0,'Incomplete public feed')
        for item in page.get('entry',[]):
            pid = re.fullmatch(r'tag:blogger.com,1999:blog-4159019859652747806.post-(\d+)',item['id']['$t'])[1]
            link = next(link['href'] for link in item['link'] if link['rel']=='alternate')
            require(pid not in items and re.fullmatch(re.escape(BLOG)+r'/\d{4}/\d\d/[^/?#]+\.html',link),'Unexpected post')
            items[pid] = dict(id=pid,url=link,title=item['title']['$t'],updated=item['updated']['$t'],
                date=item['published']['$t'],labels=[x['term'] for x in item.get('category',[])],
                thumbnail=item.get('media$thumbnail',{}).get('url'))
    require(len(items)==total==len({p['url'] for p in items.values()}),'Invalid post list')
    return sorted(items.values(), key=lambda p:(p['date'],p['id']))

def extract(body):
    for e in body.xpath('.//*'):
        if e.tag in 'script style noscript template iframe img video audio svg canvas input button'.split() or e.get('hidden') is not None or e.get('aria-hidden')=='true' or re.search('(display:none|visibility:hidden)',re.sub(r'\s+','',e.get('style','').lower())):
            e.drop_tree()
        elif e.tag in 'br p div section figure figcaption li td th h1 h2 h3 h4 h5 h6 blockquote summary details'.split():
            e.text=' '+(e.text or '')
            e.tail=' '+(e.tail or '')
    text=' '.join(body.text_content().split())
    require(text,'Missing text')
    return text

def read_post(p):
    problems=[]
    for delay,suffix in ((1.38,'?m=0'),(6,''),(18,'?m=1')):
        time.sleep(delay)
        try:
            raw=get(p['url']+suffix)
            root=html.fromstring(raw.decode())
            canonical=root.xpath('//link[@rel="canonical"]/@href')
            require(canonical==[p['url']],f'Canonical mismatch {canonical!r} ({len(raw)} bytes)')
            return extract(root.get_element_by_id('post-body-'+p['id']))
        except Exception as error:
            problems.append(str(error))
    raise ValueError(f"Could not verify {p['url']}: {problems}")

def prior(h,prefix=''):
    require(re.fullmatch('[a-f0-9]{64}',h),'Invalid shard')
    data=get(PAGES+prefix+h+'.bin')
    require(digest(data)==h,'Checksum mismatch')
    return json.loads(gzip.decompress(data))

def build(posts,old,reader=read_post,load=prior):
    OUT.mkdir(exist_ok=True)
    rows={}
    version = digest(encode(posts))
    manifest = dict(format=1,version=version,count=len(posts),parts=[])
    def reuse(h):
        try:
            return load(h)
        except Exception:
            return []
    with ThreadPoolExecutor(2) as pool:
        for bunch in pool.map(reuse,old.get('parts',[])):
            rows.update({row['id']:row for row in bunch})
        def complete(p):
            saved=rows.get(p['id'],{})
            if saved.get('updated')==p['updated'] and saved.get('url')==p['url'] and saved.get('body'):
                return dict(p,body=saved['body'])
            return dict(p,body=reader(p))
        full=list(pool.map(complete,posts))
    for first in range(0,len(full),50):
        data=gzip.compress(encode(full[first:first+50]),compresslevel=6,mtime=0)
        h=digest(data)
        (OUT/(h+'.bin')).write_bytes(data)
        (OUT/('backup-'+h+'.bin')).write_bytes(data)
        manifest['parts'].append(h)
    (OUT/'manifest.json').write_bytes(encode(manifest))
    (OUT/'index.html').write_text('<!doctype html><html lang="en"><meta name="robots" content="noindex"><title>Beyond K Class</title><a href="https://www.beyondkclass.com/">Search Beyond K Class</a></html>',encoding='utf8')
    return manifest

def plan(posts,old,report):
    # Treat the public report as data. Never accept markup, URLs, styles or code.
    known={p['id']:p for p in posts}
    relevant={'search-delay','cold-search','index-count','index-fetch','index-body','rank','highlight','detail-title','detail-body','empty','empty-test','early-empty'}
    covers={'thumbnail-source','frame','home','aspect','hover','coverage','destination','unexpected-link','popular'}
    layout={'overflow','directory-overflow','listing','page-count','directory-list','link-center','directory-count'}
    run=str(report.get('run',''))
    prev=old.get('recovery',{})
    keep={k:v for k,v in prev.get('covers',{}).items() if k in known and v==known[k]['updated']}
    state=dict(run=prev.get('run',''),covers=keep)
    if report.get('schema')!=2 or report.get('status')!='review' or not re.fullmatch('[0-9]{6,20}',run) or (str(state['run']).isdigit() and int(run)<=int(state['run'])):
        return state,False
    if not posts or report.get('count')!=len(posts):return state,False
    if report.get('scope')=='catalog-and-covers':
        if report.get('visual')!=3 or report.get('checks',{}).get('sitemap')!=len(posts):return state,False
        if set(report.get('posts',{}))!=set(known):return state,False
        if any(report['posts'][p['id']].get('stamp')!=digest(json.dumps(p,sort_keys=True).encode())[:20] for p in posts):return state,False
    elif report.get('checks',{}).get('articles')!=len(posts):return state,False
    if any(report.get('posts',{}).get(p['id'],{}).get('path')!=p['url'][len(BLOG):] for p in posts):return state,False
    codes={row[0] for row in report['issues']}
    if codes & {'incomplete','feed-changed','article-fetch','removed','sitemap','sitemap-fetch'} or not codes & (covers|relevant|layout):return state,False
    for code,_,pid,_ in report['issues']:
        if code in {'thumbnail-source','home','frame'} and pid in known:
            keep[pid]=known[pid]['updated']
    state.update(run=run)
    return state,True

def inventory(posts,old):
    # Test both copies. A single broken mirror must also be rebuilt.
    parts=old.get('parts',[])
    def pair(h):
        data=None
        intact=True
        for prefix in ('','backup-'):
            try:
                rows=prior(h,prefix)
                require(isinstance(rows,list) and all(isinstance(x,dict) and isinstance(x.get('body'),str) and x['body'].strip() and x.get('id') for x in rows),'bad rows')
                data=rows
            except Exception:intact=False
        return h,data or [],intact
    with ThreadPoolExecutor(3) as pool:
        pairs=list(pool.map(pair,parts))
    cache={h:rows for h,rows,_ in pairs}
    rows=[x for h,part,_ in pairs for x in part]
    ok=(old.get('count')==len(posts)==len(rows) and all(valid for _,_,valid in pairs) and
        all(all(r.get(k)==v for k,v in p.items()) for r,p in zip(rows,posts)))
    return cache,ok

def public_edits(posts,cache,untrusted):
    """A bulk edit can exceed the host's request limit. Accept only public text
    changes verified for this exact feed, old article and resulting plain text.
    A publication or another edit automatically expires this batch."""
    path=Path('public-article-edits.json')
    if not path.is_file() or path.stat().st_size>2_000_000:return {}
    try:
        patch=json.loads(path.read_bytes())
        if patch.get('version')!=digest(encode(posts)):return {}
        known={p['id']:p for p in posts}
        require(set(patch['edits'])<=known.keys(),'Unknown article')
        result={}
        for part in cache.values():
            for old in part:
                pid=old['id']
                if pid in untrusted or pid not in patch['edits']:continue
                meta=known[pid]
                if old['url']!=meta['url'] or old.get('updated')==meta['updated']:continue
                edit=patch['edits'][pid]
                if digest(old['body'].encode())!=edit['before']:continue
                before=old['body'].split(' ')
                out=[]
                first=0
                for start,end,words in edit['edits']:
                    require(type(start)==type(end)==int and first<=start<=end<=len(before)
                            and type(words)==list and all(type(w)==str for w in words),'Invalid text edit')
                    out.extend(before[first:start])
                    out.extend(words)
                    first=end
                out.extend(before[first:])
                body=' '.join(out)
                require(body.strip() and digest(body.encode())==edit['after'],'Edited article mismatch')
                result[pid]=dict(meta,body=body)
        return result
    except (KeyError,ValueError,TypeError,AttributeError,UnicodeError):
        return {}

def main():
    posts=feed()
    version=digest(encode(posts))
    old=json.loads(Path('published.json').read_bytes()) if Path('published.json').exists() else {}
    report={}
    try:
        report=json.loads(get('https://raw.githubusercontent.com/visionnomadj/beyond-k-class-search/site-reports/result.json'))
        state,heal=plan(posts,old,report)
    except Exception:
        state,heal=plan(posts,old,{})
    require(posts,'No public articles returned')
    cache,intact=inventory(posts,old)
    if os.getenv('GITHUB_EVENT_NAME')=='schedule' and old.get('version')==version and not heal:
        try:
            if intact and json.loads(get(PAGES+'manifest.json'))==old:
                print('No changes across',len(posts),'published posts.')
                return
        except Exception:pass
        heal=True
        # A failed download can interrupt the cloud scan before it records a code.
        if (report.get('scope')=='catalog-and-covers' and report.get('status')=='review' and
            report.get('count')==len(posts) and re.fullmatch('[0-9]{6,20}',str(report.get('run',''))) and
            int(report['run'])>int(state['run'] or '0') and
            all(report.get('posts',{}).get(p['id'],{}).get('stamp')==digest(json.dumps(p,sort_keys=True).encode())[:20] for p in posts)):
            state['run']=str(report['run'])
    # Only re-read affected posts when verified shards are still intact.
    # Missing files and invalid hashes already force the corresponding reads.
    bad=set()
    if heal and state['run'] and state['run']==str(report.get('run')):
        bad={pid for code,_,pid,_ in report['issues'] if code=='index-body'}
    edited=public_edits(posts,cache,bad)
    if edited:print('Applied verified text changes to',len(edited),'published articles')
    def verified(h):
        return [edited.get(row['id'],row) for row in cache.get(h,[]) if row['id'] not in bad]
    manifest=build(posts,old,load=verified)
    manifest['recovery']=state
    require(sum(len(json.loads(gzip.decompress((OUT/(h+'.bin')).read_bytes()))) for h in manifest['parts'])==len(posts),'output count')
    (OUT/'manifest.json').write_bytes(encode(manifest))
    if heal:
        print('Automatic recovery, source run',state['run'])
        if 'GITHUB_OUTPUT' in os.environ:
            with open(os.environ['GITHUB_OUTPUT'],'a') as f:print('healed=true',file=f)
    require(feed()==posts,'Posts changed during build. Keep previous version until next run.')
    Path('next.json').write_bytes(encode(manifest))
    print(len(posts),'public posts in',len(manifest['parts']),'compressed files')
    if 'GITHUB_OUTPUT' in os.environ:
        with open(os.environ['GITHUB_OUTPUT'],'a') as f:
            print('changed=true',file=f)

if __name__=='__main__':
    main()
