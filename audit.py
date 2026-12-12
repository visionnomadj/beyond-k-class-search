"""Compare live Blogger bodies to the exact data served to readers."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import json
from build import PAGES, get, prior, feed, encode, digest, read_post, require

def audit(manifest, posts, bundles, reader):
    require(manifest['count'] == len(posts) > 0, 'Unexpected number of posts')
    require(manifest['version'] == digest(encode(posts)), 'Feed not yet synchronized')
    rows = [row for h in manifest['parts'] for row in bundles(h)]
    require(len(rows) == len(posts), 'Missing or duplicated posts')
    require([{k: v for k, v in row.items() if k != 'body'} for row in rows] == posts, 'Metadata mismatch')
    with ThreadPoolExecutor(3) as pool:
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
