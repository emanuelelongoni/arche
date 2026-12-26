#!/usr/bin/env python3
"""Put the pages, the records, the questions, the threads, the degree and the fonts into one file.

    python3 build.py OUT.html
"""
import base64, html, json, pathlib, re, sys
import yaml

HERE = pathlib.Path(__file__).parent
load = lambda f: yaml.safe_load((HERE / f).read_text())
P, S, T, G, D = map(load, ('passages.yaml', 'positions.yaml', 'threads.yaml', 'pages.yaml', 'drills.yaml'))
DEGREE = load('../programme.yaml')
PASS, POS = {r['id']: r for r in P}, {r['id']: r for r in S}
MACRO = r'\{\{([ps]):([\w-]+)(:(\w+))?\}\}'
esc = lambda s: html.escape(str(s), quote=False)
up = lambda s: s[0].upper() + s[1:]
b64 = lambda f: base64.b64encode((HERE / f).read_bytes()).decode()
FACES = [('Gentium Book Plus', 'normal', 400, 'gentium-book-plus-latin-400-normal', 'latin'),
         ('Gentium Book Plus', 'italic', 400, 'gentium-book-plus-latin-400-italic', 'latin'),
         ('Gentium Book Plus', 'normal', 700, 'gentium-book-plus-latin-700-normal', 'latin'),
         ('Gentium Book Plus', 'normal', 400, 'gentium-book-plus-greek-400-normal', 'greek'),
         ('Gentium Book Plus', 'normal', 400, 'gentium-book-plus-greek-ext-400-normal', 'greek-ext'),
         ('GFS Neohellenic', 'normal', 400, 'gfs-neohellenic-latin-400-normal', 'latin'),
         ('GFS Neohellenic', 'normal', 700, 'gfs-neohellenic-latin-700-normal', 'latin'),
         ('GFS Neohellenic', 'normal', 400, 'gfs-neohellenic-greek-400-normal', 'greek'),
         ('GFS Neohellenic', 'normal', 700, 'gfs-neohellenic-greek-700-normal', 'greek')]
RANGE = {'latin': 'U+0-2FF,U+2000-206F', 'greek': 'U+300-3FF', 'greek-ext': 'U+1F00-1FFF'}


def link(url, text):
    return f'<a href="{html.escape(url)}">{esc(text)}</a>'


def translated(r):
    if r['checked'] != 'english':
        return 'our translation' + (', from a photograph of the printed page' if r['checked'] == 'scan' else '')
    t = r.get('translator', '')
    return t if t.startswith('trans') else 'translated by ' + t


def passage(r):
    lang = r.get('lang') or ('grc' if re.search(r'[\u0370-\u03ff]', r.get('original', '')) else 'la')
    first = f'<p class="gr" lang="{lang}">{esc(r["original"])}</p>' if r.get('original') and r['checked'] != 'english' else ''
    return (f'<figure class="src"><blockquote>{esc(r["english"])}</blockquote>{first}'
            f'<figcaption>{esc(up(r["who"]))}, {esc(r["work"])}. {esc(up(str(r["about"])))}. '
            f'{link(r["url"], "See the source")}; {esc(translated(r))}.</figcaption></figure>')


via = lambda who: 'the Wikipedia article' if 'Wikipedia' in who else who.split()[-1]


def seen(r):
    if r['seen'] == 'direct':
        return '<span class="seen direct">we read this page</span>'
    if r['seen'] == 'abstract':
        return '<span class="seen">we read only the summary</span>'
    return f'<span class="seen">known to us through {esc(via(POS[r["via"]]["who"]))}</span>'


def position(r):
    at = str(r.get('page') or '')
    pp = 'pp.' if re.search(r' (to|and) |;', at) and 'note' not in at else 'p.'
    page = f', {pp} {at}' if at[:1].isdigit() else (', ' + at if 'para' in at else '')
    year = f' ({r["year"]})' if r.get('year') else ''
    return (f'<div class="pos"><p class="who"><b>{esc(up(r["who"]))}</b></p><p>{esc(r["says"])}</p>'
            f'<p class="bib">{link(r["url"], r["work"])}{year}{esc(page)}</p>{seen(r)}</div>')


NOTES = []


def paragraph(m):
    """Expand one paragraph; the notes behind its "source" buttons follow it, closed."""
    first = len(NOTES)
    p = re.sub(MACRO, macro, m.group(0))
    return p + ''.join(f'<div class="note" id="n{first + i + 1}" hidden>{position(POS[n])}</div>'
                       for i, n in enumerate(NOTES[first:]))


def macro(m):
    kind, name, _, form = m.groups()
    if kind == 'p':
        return passage(PASS[name])
    if form == 'mark':
        NOTES.append(name)
        return f'<button class="mk" aria-expanded="false" aria-controls="n{len(NOTES)}">source</button>'
    return position(POS[name])


def page(g):
    body = (HERE / 'pages' / f'{g["id"]}.html').read_text()
    body = re.sub(r'<p[ >](?:(?!</p>).)*</p>', paragraph, body, flags=re.S)
    body = re.sub(MACRO, macro, body)
    assert '{{' not in body, g['id']
    return (f'<article id="page-{g["id"]}" class="page pg-{g["id"]}" hidden><header class="head"><p class="kind">{esc(g["kind"])}, level {g["level"]}</p>'
            f'<h1 tabindex="-1">{esc(g["title"])}</h1></header>{body}<nav class="onward"></nav></article>')


def listing():
    a = ''.join(f'<li>{esc(up(r["who"]))}, {esc(r["work"])}. {esc(r["edition"])}. {link(r["url"], "Source")}, {esc(translated(r))}.</li>' for r in P)
    b = ''.join(f'<li>{esc(up(r["who"]))}, <i>{esc(r["work"])}</i>{" " + str(r["year"]) if r.get("year") else ""}, {esc(r.get("page") or "")}. '
                f'“{esc(r["quote"])}” {seen(r)} {link(r["url"], "Source")}</li>' for r in S)
    return f'<h2>Ancient texts</h2><ul>{a}</ul><h2>Modern scholars and reference works</h2><ul>{b}</ul>'


def evidence(t):
    out = ''
    if t.get('passage'):
        r = PASS[t['passage']]
        out += f'<p>{esc(up(r["who"]))}: “{esc(r["english"])}” {link(r["url"], "See the source")}</p>'
    if t.get('position'):
        r = POS[t['position']]
        out += f'<p>{esc(up(r["who"]))}: {esc(r["says"])} {link(r["url"], "Source")}, {seen(r)}</p>'
    return out + (f'<p>{esc(t["note"])}</p>' if t.get('note') else '')


def main(out):
    own = [g for g in G if not g.get('url')]
    count = {k: sum(r['checked'] == k for r in P) for k in ('text', 'scan', 'english')}
    body = (HERE / 'shell.html').read_text()
    for k, v in {'pages': ''.join(map(page, own)), 'list': listing(), 'passages': len(P), 'positions': len(S),
                 'ours': count['text'] + count['scan'], 'english': count['english']}.items():
        body = body.replace('{{%s}}' % k, str(v))
    assert '{{' not in body
    data = {
        'RECORDS': {r['id']: {k: str(r.get(k, '')) for k in ('who', 'work', 'about', 'original', 'english', 'url')} for r in P},
        'THINGS': T['things'], 'THREADS': [{**t, 'evidence': evidence(t)} for t in T['threads']],
        'PAGES': G, 'DRILLS': D['drills'], 'ASKS': D['asks'],
        'DEGREE': {k: DEGREE[k] for k in ('prerequisites', 'treatises', 'trees', 'arcs', 'atlas')},
        'STRIPS': {f.stem.split('-')[1]: 'data:image/jpeg;base64,' + b64(f.relative_to(HERE)) for f in sorted((HERE / 'figures').glob('*.jpg'))},
    }
    consts = ''.join(f'const {k}={json.dumps(v, ensure_ascii=False, default=str)};\n' for k, v in data.items()).replace('</', '<\\/')
    faces = ''.join(f'@font-face{{font-family:"{f}";font-style:{st};font-weight:{w};font-display:swap;src:url(data:font/woff2;base64,'
                    f'{b64(f"fonts/{n}.woff2")}) format("woff2");unicode-range:{RANGE[u]}}}' for f, st, w, n, u in FACES)
    about = ('Five short pages and two readings in Early Christian Studies: a Greek word, a scrap of papyrus, the small print of an '
             'edition, ways of writing a year, the Didache, Pliny and the Christians, the list of the New Testament. Threads of '
             'influence between them, questions that come back, written answers with a review, and a map of the whole degree.')
    script = '\n'.join((HERE / f).read_text() for f in ('app.js', 'scenes.js', 'maps.js'))
    pathlib.Path(out).write_text(
        '<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><title>The first shelf: Early Christian Studies</title>'
        f'<meta name="claude:search" content="{about}"><meta name="viewport" content="width=device-width">'
        f'<style>{faces}\n{(HERE / "style.css").read_text()}</style></head><body>\n{body}\n'
        f'<script>{{\n{consts}{script}\nstart();\n}}</script></body></html>')


if __name__ == '__main__':
    main(sys.argv[1])
