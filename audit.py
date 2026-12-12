"""Compare live Blogger bodies to the exact data served to readers."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import json
from build import PAGES, get, prior, feed, encode, digest, extract, require
from lxml import html
from time import sleep
import subprocess

def read_post(p):
    # Space requests out and verify the final public page even after redirects.
    issues = []
    for suffix, delay in [('?m=0', 0.45), ('', 4), ('?m=1', 12)]:
        sleep(delay)
        result = subprocess.run(['curl','-sS','--compressed','--proto','=https',
            '--location','--max-redirs','4','--proto-redir','=https','--max-time','25',
            '-w','\n%{http_code}',p['url']+suffix], capture_output=True)
        raw, _, status = result.stdout.rpartition(b'\n')
        issues.append((result.returncode, status[:3].decode(errors='replace'), len(raw)))
        if result.returncode or status != b'200' or not raw:
            continue
        root = html.fromstring(raw.decode())
        if root.xpath('//link[@rel="canonical"]/@href') != [p['url']]:
            continue
        return extract(root.get_element_by_id('post-body-'+p['id']))
    raise ValueError(f"Page could not be verified {p['url']} {issues}")

def audit(manifest, posts, bundles, reader):
    require(manifest['count'] == len(posts) > 0, 'Unexpected number of posts')
    require(manifest['version'] == digest(encode(posts)), 'Feed not yet synchronized')
    rows = [row for h in manifest['parts'] for row in bundles(h)]
    require(len(rows) == len(posts), 'Missing or duplicated posts')
    require([{k: v for k, v in row.items() if k != 'body'} for row in rows] == posts, 'Metadata mismatch')
    with ThreadPoolExecutor(2) as pool:
        for row, live in zip(rows, pool.map(reader, posts)):
            require(live == row['body'], 'Search text differs for '+row['url'])
    return {'posts': len(rows), 'checksum': digest(encode(rows))}

if __name__ == '__main__':
    published = json.loads(get(PAGES+'manifest.json'))
    posts = feed()
    report = audit(published, posts, prior, read_post)
    require(posts == feed() and published == json.loads(get(PAGES+'manifest.json')), 'Changed during audit')
    report['checked_utc'] = datetime.now(timezone.utc).date().isoformat()
    Path('audit-result.json').write_bytes(encode(report))
    print(report)
