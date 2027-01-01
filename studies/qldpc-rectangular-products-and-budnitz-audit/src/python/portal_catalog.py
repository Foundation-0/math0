"""Check the archive inventory offline. Optionally resolve one statement from its public original."""
import argparse
import csv
from collections import Counter
from hashlib import sha256
from io import BytesIO, StringIO
import json
import re
from pathlib import Path
import subprocess
from urllib.parse import urlsplit
from urllib.request import build_opener, HTTPRedirectHandler, Request
from zipfile import ZipFile

DATA = Path(__file__).resolve().parents[2] / 'data' / 'portal'
HOST = 'jacobbudnitz.com'


def check(p, context):
    if not p:
        raise ValueError(context)


def digest(content):
    return sha256(content).hexdigest()


def load(name):
    return [json.loads(line) for line in (DATA/name).read_text().splitlines()]


def statistics(catalog, ledger):
    by_url = {r['url']: r for r in ledger}
    by_key = {r['key']: r for r in catalog}
    check(len(by_url) == len(ledger), 'duplicate URL')
    check(len(by_key) == len(catalog) == 626, 'inventory size')
    for i, row in enumerate(catalog, 1):
        check(row['index'] == i and row['operator'] and row['result'], 'empty result')
        check(row['route'].rstrip('/').endswith('/'+row['key']), 'route mismatch')
        for u in (row['route'], row['source'], *row['paper']):
            check(urlsplit(u).hostname == HOST and by_url[u]['status'] == 200, u)
            check(by_url[u]['size'] > 0 and len(by_url[u]['sha256']) == 64, u)
        check(row['statements'] and row['portal_status'], 'missing statement')
        check(all(0 <= v['start'] < v['end'] <= row['text_size'] and len(v['sha256']) == 64
                  for v in row['statements']), 'invalid statement offsets')
        check(all(u in by_url for u in row['links']), 'missing edge')
    direct = [r for r in ledger if 'directory' in r['via']]
    check(all(r['status'] == 200 and r['size'] > 0 for r in direct), 'directory link')
    count = sum(len(r['statements']) for r in catalog)
    return dict(results=len(by_key), fields=len(set(r['field'] for r in catalog)),
                status=Counter(r['portal_status'] for r in catalog),
                sources=Counter(r['kind'] for r in catalog), statement_spans=count,
                spans_by_type=Counter(v['type'] for r in catalog for v in r['statements']),
                math_expressions=sum(len(v['expressions']) for r in catalog for v in r['statements']),
                directory_urls=len(direct), urls=len(ledger),
                http=Counter(r['status'] for r in ledger),
                local_http=Counter(r['status'] for r in ledger if urlsplit(r['url']).hostname == HOST),
                empty_200=sum(r['status'] == 200 and not r['size'] for r in ledger),
                repository_http=Counter(r['status'] for r in ledger if urlsplit(r['url']).hostname == 'github.com'),
                lean_inventory=sum(r['source_lean_files'] for r in catalog),
                with_lean_files=sum(r['source_lean_files'] > 0 for r in catalog))


class SameSite(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        check(newurl.startswith('https://'+HOST+'/'), 'redirect outside public archive')
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def inspect_source(row, ledger, cache=None):
    u = row['source']
    check(u.startswith('https://'+HOST+'/'), 'invalid source host')
    if cache:
        raw = (cache / digest(u.encode())[:24]).read_bytes()
    else:
        query = Request(u, headers={'User-Agent': 'MathArchiveReview/1.0 (reference verification; public files only)'})
        with build_opener(SameSite).open(query, timeout=45) as f:
            raw = f.read(125829121)
    if row['kind'] == 'html' and cache is None and digest(raw) != ledger[u]['sha256']:
        # The host can insert a changing analytics footer outside the proof.
        # Resolve the named section only. Its exact digest still has to match.
        pattern = rb'<section[^>]*\bid="' + re.escape(row['key'].encode()) + rb'"'
        hits = list(re.finditer(pattern, raw))
        check(len(hits) == 1 and len(row['statements']) == 1, 'ambiguous reader section')
        ref = row['statements'][0]
        start = hits[0].start()
        piece = raw[start:start+ref['end']-ref['start']]
        check(digest(piece) == ref['sha256'], 'reader section differs from snapshot')
        yield piece.decode('utf-8')
        return
    check(digest(raw) == ledger[u]['sha256'], 'published artifact differs from snapshot')
    if row.get('member'):
        with ZipFile(BytesIO(raw)) as z:
            raw = z.read(row['member'])
    if row['kind'] == 'pdf':
        raw = subprocess.check_output(['pdftotext', '-layout', '-', '-'], input=raw)
    check(len(raw) == row['text_size'] and digest(raw) == row['text_sha256'], 'text version changed')
    for ref in row['statements']:
        piece = raw[ref['start']:ref['end']]
        check(digest(piece) == ref['sha256'], 'statement mismatch')
        yield piece.decode('utf-8')



def check_witness_sources(cache, catalog):
    # Only open data members. All source archive checksums have already matched.
    def bundle(i):
        u = catalog[i-1]['source']
        return ZipFile(cache / digest(u.encode())[:24])

    with bundle(33) as z:
        tab = csv.DictReader(StringIO(z.read('data/cayley_records.csv').decode()))
        graphs = []
        for rec in tab:
            values = {k: int(rec[k]) for k in ('d', 'k', 'N', 'a', 'r', 'b', 'girth')}
            values['S'] = list(map(int, rec['S_encoded'].split()))
            graphs.append(values)
        check(graphs == json.loads((DATA/'cayley.json').read_text()), 'generator table changed')
    with bundle(213) as z:
        arrays = []
        for name in z.namelist():
            member = Path(name)
            if member.name.startswith('CA_') and member.suffix == '.txt':
                numbers = list(map(int, member.stem.split('_')[1:]))
                arrays.append(numbers+[''.join(z.read(name).decode().split())])
        check(sorted(arrays) == json.loads((DATA/'arrays.json').read_text()), 'array table changed')
    with bundle(586) as z:
        graphs = json.loads(z.read('manifest.json'))['larger']
        codes = graphs['21']['hits']+graphs['22']['hits']
        check(codes == (DATA/'ramsey.g6').read_text().splitlines(), 'graph6 list changed')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--show', type=int, help='fetch one numbered public original and print the pinned ranges')
    parser.add_argument('--cache', type=Path, help='use a previously collected hash-addressed source cache')
    args = parser.parse_args()
    catalog, ledger = load('catalog.jsonl'), load('links.jsonl')
    result = statistics(catalog, ledger)
    urls = {r['url']: r for r in ledger}
    repo = json.loads((DATA/'repository.json').read_text())
    check(not repo['truncated'], 'incomplete tree')
    matched = [entry for entry in repo['files'] if entry[3]]
    for name, oid, size, u in matched:
        check(urls[u]['size'] == size and len(oid) == 40, name)
        if args.cache:
            from hashlib import sha1
            blob = (args.cache / digest(u.encode())[:24]).read_bytes()
            check(sha1(f'blob {len(blob)}\0'.encode()+blob).hexdigest() == oid, name)
    result.update(repository_files=len(repo['files']), matching_files=len(matched),
                  distinct_matching_blobs=len({row[1] for row in matched}))
    if args.show is not None:
        check(1 <= args.show <= len(catalog), 'index outside 1..626')
        row = catalog[args.show-1]
        print(row['source'], row.get('member', ''))
        for text in inspect_source(row, urls, args.cache):
            print(text)
    else:
        if args.cache:
            for row in catalog:
                list(inspect_source(row, urls, args.cache))
            check_witness_sources(args.cache, catalog)
        print(json.dumps(result, indent=1, ensure_ascii=False))


if __name__ == '__main__':
    main()
