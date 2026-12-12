"""Build immutable search bundles using only published Beyond K Class posts."""
from concurrent.futures import ThreadPoolExecutor
import hashlib, gzip, json, os, re, subprocess
from pathlib import Path
from lxml import html

BLOG = 'https://www.beyondkclass.com'
PAGES = 'https://visionnomadj.github.io/beyond-k-class-search/'
OUT = Path('public')
def require(check, reason):
    if not check:
        raise ValueError(reason)

def get(url):
    return subprocess.run(['curl','--proto','=https','-fsS','--compressed','--max-time','20',
                           '--retry','2','--retry-delay','1',url],check=True,capture_output=True).stdout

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
    for suffix in ('?m=0','','?m=1'):
        try:
            raw=get(p['url']+suffix)
            root=html.fromstring(raw.decode())
            canonical=root.xpath('//link[@rel="canonical"]/@href')
            require(canonical==[p['url']],f'Canonical mismatch {canonical!r} ({len(raw)} bytes)')
            return extract(root.get_element_by_id('post-body-'+p['id']))
        except Exception as error:
            problems.append(str(error))
    raise ValueError(f"Could not verify {p['url']}: {problems}")

def prior(h):
    require(re.fullmatch('[a-f0-9]{64}',h),'Invalid shard')
    data=get(PAGES+h+'.bin')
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
    with ThreadPoolExecutor(4) as pool:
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
        manifest['parts'].append(h)
    (OUT/'manifest.json').write_bytes(encode(manifest))
    (OUT/'index.html').write_text('<!doctype html><html lang="en"><meta name="robots" content="noindex"><title>Beyond K Class</title><a href="https://www.beyondkclass.com/">Search Beyond K Class</a></html>',encoding='utf8')
    return manifest

def main():
    posts=feed()
    version=digest(encode(posts))
    old={}
    if os.getenv('GITHUB_EVENT_NAME')=='schedule' and Path('published.json').exists():
        old=json.loads(Path('published.json').read_bytes())
        if old.get('version')==version:
            print('No changes across',len(posts),'published posts.')
            return
    manifest=build(posts,old)
    require(feed()==posts,'Posts changed during build. Keep previous version until next run.')
    Path('next.json').write_bytes(encode(manifest))
    print(len(posts),'public posts in',len(manifest['parts']),'compressed files')
    if 'GITHUB_OUTPUT' in os.environ:
        with open(os.environ['GITHUB_OUTPUT'],'a') as f:
            print('changed=true',file=f)

if __name__=='__main__':
    main()
