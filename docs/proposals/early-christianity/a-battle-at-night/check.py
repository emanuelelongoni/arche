#!/usr/bin/env python3
"""Check the quotations of "A battle at night".

    python3 check.py                 the records are well formed; the page uses only recorded passages and positions
    python3 check.py --fetch DIR     also compare every passage marked "text" or "english" with the open edition on
                                     the web (pages are kept in DIR, so a second run asks nothing of the servers)
    python3 check.py --second DIR    also look for the words of the modern scholars in DIR/<name>.txt, the text
                                     layers of the articles we opened (they are not ours to publish, so not here)

What this shows: the words stand in the edition named. It does not show that they are translated or understood well.
Passages marked "scan" were read on a page image by eye, and are listed, not checked.
"""
import argparse, html, pathlib, re, subprocess, sys, unicodedata
import yaml

HERE = pathlib.Path(__file__).parent
SECOND = {'oleary': 'etj', 'beatrice': 'etj', 'edwards': 'edwards', 'bethune': 'bethune', 'strong': 'strong', 'stead': 'etj', 'harnack': 'harnack',
          'zachhuber': 'zachhuber', 'parvis': 'parvis', 'nguyen': 'nguyen', 'dudzik': 'dudzik', 'buil': 'buil'}


def plain(s):
    """Letters only, without accents, breathings, case or line breaks."""
    s = unicodedata.normalize('NFD', s.lower())
    return ''.join(c for c in s if c.isalnum()).replace('ς', 'σ')


def load():
    return (yaml.safe_load((HERE / 'passages.yaml').read_text()), yaml.safe_load((HERE / 'positions.yaml').read_text()))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--fetch', type=pathlib.Path)
    ap.add_argument('--second', type=pathlib.Path)
    a = ap.parse_args()
    P, S = load()
    bad = []
    for kind, rows, need in (('passage', P, 'id who work about english edition url checked'),
                             ('position', S, 'id who work page url seen stance quote says')):
        ids = [r['id'] for r in rows]
        bad += [f'{kind} {i}: the id occurs twice' for i in set(ids) if ids.count(i) > 1]
        for r in rows:
            bad += [f"{kind} {r['id']}: no {k}" for k in need.split() if not r.get(k)]
    ids = {r['id'] for r in S}
    for r in S:
        if (r['seen'] == 'through') != ('via' in r) or r.get('via', r['id']) not in ids:
            bad.append(f"position {r['id']}: 'seen' and 'via' do not fit")
        if r['seen'] not in ('direct', 'through', 'abstract') or r['stance'] not in ('asserts', 'reports', 'rejects'):
            bad.append(f"position {r['id']}: unknown mark")
    page = (HERE / 'page.html').read_text() if (HERE / 'page.html').exists() else ''
    used = {k: re.findall(r'\{\{%s:([\w-]+)' % k, page) for k in 'ps'}
    used['p'] += re.findall(r"rec\('([\w-]+)'\)", (HERE / 'scenes.js').read_text())
    for k, rows in (('p', P), ('s', S)):
        have = {r['id'] for r in rows}
        bad += [f'the page names {i}, which has no record' for i in set(used[k]) - have]
        for i in sorted(have - set(used[k])):
            print(f'note: record {i} is not used on the page')
    found = 0
    if a.fetch:
        a.fetch.mkdir(parents=True, exist_ok=True)
        for r in P:
            if r['checked'] == 'scan':
                continue
            f = a.fetch / (re.sub(r'\W+', '_', r['url']) + '.txt')
            if not f.exists():
                subprocess.run(['curl', '-sL', '-m', '60', '-o', str(f), r['url']], check=True)
            t = f.read_text(errors='replace')
            if '<html' in t[:2000].lower():
                t = html.unescape(re.sub(r'<[^>]+>', ' ', t))
            t = re.sub(r'\s+', ' ', t)
            for note in r.get('skip', []):
                t = t.replace(note, ' ')
            words = r['english'] if r['checked'] == 'english' else r['original']
            if plain(words) in plain(t):
                found += 1
            else:
                bad.append(f"passage {r['id']}: the words were not found at {r['url']}")
        print(f'{found} passages found word for word in the open edition')
    if a.second:
        n = 0
        for r in S:
            name = 'etj' if r.get('via') == 'oleary' else SECOND[r['id'].split('-')[0]]
            t = (a.second / (name + '.txt')).read_text(errors='replace')
            if plain(r['quote']) in plain(re.sub(r'[-¬­]\s*\n\s*', '', t)):
                n += 1
            else:
                print(f"look by eye: position {r['id']} (the text layer may be faulty)")
        print(f'{n} of {len(S)} quotations of scholars found in the text layers')
    print('read by eye on a page image:', ', '.join(r['id'] for r in P if r['checked'] == 'scan'))
    for b in bad:
        print('ERROR', b)
    print('errors:', len(bad))
    return bool(bad)


if __name__ == '__main__':
    sys.exit(main())
