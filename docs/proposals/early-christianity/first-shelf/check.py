#!/usr/bin/env python3
"""Check the records of the first shelf.

    python3 check.py                 records well formed; pages, threads and drills use only what is recorded
    python3 check.py --fetch DIR     also look for every quotation at its address (pages are kept in DIR)

What this shows: the words stand in the edition named. It does not show that they are well translated or understood.
Records marked "scan" were read on a page image by eye, and are listed, not checked. So are the pages that refuse programs.
"""
import argparse, html, pathlib, re, subprocess, sys, unicodedata
import yaml

HERE = pathlib.Path(__file__).parent
REFUSE = ('scaife.perseus.org', 'relbib.de', 'archive.org')  # ask for a human reader, or hold a book of many pages


def plain(s):
    """Letters only, without accents, case, ligatures or line breaks."""
    s = unicodedata.normalize('NFKD', re.sub(r'[-­]\s*\n\s*', '', s).lower().replace('æ', 'ae'))
    return ''.join(c for c in s if c.isalnum()).replace('ς', 'σ')


def load(name):
    return yaml.safe_load((HERE / name).read_text())


def text(folder, url):
    folder.mkdir(parents=True, exist_ok=True)
    f = folder / (re.sub(r'\W+', '_', url)[:150] + '.txt')
    if not f.exists():
        subprocess.run(['curl', '-sfL', '-m', '60', '-A', 'Mozilla/5.0', '-o', str(f), url], check=True)
    t = f.read_text(errors='replace')
    if '<html' in t[:3000].lower():
        t = re.sub(r'(?s)<(script|style).*?</\1>', ' ', t)
        t = html.unescape(re.sub(r'<[^>]+>', ' ', t))
        if 'â€' in t:
            t = t.encode('cp1252', 'ignore').decode('utf8', 'ignore')
    return t


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--fetch', type=pathlib.Path)
    a = ap.parse_args()
    P, S, T, G = load('passages.yaml'), load('positions.yaml'), load('threads.yaml'), load('pages.yaml')
    bad = []
    for kind, rows, need in (('passage', P, 'id who work about english edition url checked'),
                             ('position', S, 'id who work url seen stance quote says')):
        ids = [r['id'] for r in rows]
        bad += [f'{kind} {i}: the id occurs twice' for i in set(ids) if ids.count(i) > 1]
        bad += [f"{kind} {r['id']}: no {k}" for r in rows for k in need.split() if not r.get(k)]
    pas, pos, pages = {r['id'] for r in P}, {r['id'] for r in S}, {g['id'] for g in G}
    for r in S:
        if (r['seen'] == 'through') != ('via' in r) or r.get('via', r['id']) not in pos:
            bad.append(f"position {r['id']}: 'seen' and 'via' do not fit")
    things = {t['id']: t for t in T['things']}
    bad += [f"thing {t['id']}: no page {t['page']}" for t in T['things'] if t['page'] not in pages]
    for t in T['threads']:
        name = f"thread {t['from']} to {t['to']}"
        bad += [f'{name}: no thing {t[k]}' for k in ('from', 'to') if t[k] not in things]
        if t['how'] == 'shown' and t.get('passage') not in pas or t['how'] == 'argued' and t.get('position') not in pos:
            bad.append(f'{name}: no evidence')
        if t['how'] in ('ours', 'sought') and not t.get('note'):
            bad.append(f'{name}: say why')
        if t.get('passage') and t['passage'] not in pas:
            bad.append(f"{name}: no passage {t['passage']}")
        if things[t['from']]['year'] > things[t['to']]['year']:
            bad.append(f'{name}: runs backwards in time')
    used = {'p': set(), 's': set()}
    source = ''.join(f.read_text() for f in [*sorted((HERE / 'pages').glob('*.html')), HERE / 'drills.yaml', HERE / 'app.js'])
    for k, i in re.findall(r'\{\{([ps]):([\w-]+)', source) + [('p', i) for i in re.findall(r"rec\('([\w-]+)'\)", source)]:
        used[k].add(i)
    used['p'] |= {t.get('passage') for t in T['threads']} - {None}
    used['s'] |= {t.get('position') for t in T['threads']} - {None}
    bad += [f'a page names {i}, which has no record' for i in (used['p'] - pas) | (used['s'] - pos)]
    for i in sorted((pas - used['p']) | (pos - used['s'])):
        print(f'note: record {i} is not used')
    byeye = []
    if a.fetch:
        n = 0
        for r in P + S:
            quote = r.get('quote') or (r['english'] if r['checked'] == 'english' else r['original'])
            if r.get('checked') == 'scan' or any(x in r['url'] for x in REFUSE):
                byeye.append(r['id'])
                continue
            t = text(a.fetch, r['url'])
            for s in r.get('skip', []):
                t = t.replace(s, ' ')
            if plain(quote) in plain(t):
                n += 1
            else:
                bad.append(f"{r['id']}: the words were not found at {r['url']}")
        print(f'{n} quotations found word for word at their address')
        print('read by eye, on a page image or a page that refuses programs:', ', '.join(byeye))
    for b in bad:
        print('ERROR', b)
    print('errors:', len(bad))
    return bool(bad)


if __name__ == '__main__':
    sys.exit(main())
