#!/usr/bin/env python3
"""Put page.html, the records, the style, the scenes, the fonts and the photograph into one file.

    python3 build.py OUT.html
"""
import base64, html, json, pathlib, re, sys
import yaml

from calendar_check import moons

HERE = pathlib.Path(__file__).parent
P = yaml.safe_load((HERE / 'passages.yaml').read_text())
S = yaml.safe_load((HERE / 'positions.yaml').read_text())
PASS, POS = {r['id']: r for r in P}, {r['id']: r for r in S}
MACRO = r"\{\{([ps]):([\w-]+)(:(\w+))?\}\}"
esc = lambda s: html.escape(str(s), quote=False)
b64 = lambda f: base64.b64encode((HERE / f).read_bytes()).decode()


def link(url, text):
    return f'<a href="{html.escape(url)}">{esc(text)}</a>'


def passage(r):
    lang = 'la' if r['id'] == 'verona' else 'grc'
    greek = f'<p class="gr" lang="{lang}">{esc(r["original"])}</p>' if r['original'] and r['checked'] != 'english' else ''
    how = {'text': 'our translation', 'scan': 'our translation, from a photograph of the printed page'}.get(
        r['checked'], 'translated by ' + r.get('translator', '') if not r.get('translator', '').startswith('trans')
        else r.get('translator', ''))
    return (f'<figure class="src" id="p-{r["id"]}"><blockquote>{esc(r["english"])}</blockquote>{greek}'
            f'<figcaption>{esc(r["who"][0].upper() + r["who"][1:])}, {esc(r["work"])}. {esc(r["about"][0].upper() + r["about"][1:])}. '
            f'{link(r["url"], "See the source")}; {esc(how)}.</figcaption></figure>')


def seen(r):
    if r['seen'] == 'direct':
        return '<span class="seen direct">we read this page</span>'
    if r['seen'] == 'abstract':
        return '<span class="seen">we read only the summary</span>'
    return f'<span class="seen">known to us through {esc(POS[r["via"]]["who"].split()[-1])}</span>'


def position(r):
    pp = 'pp.' if re.search(r' (to|and) |;', str(r['page'])) and 'note' not in str(r['page']) else 'p.'
    page = f', {pp} {r["page"]}' if str(r['page'])[0].isdigit() else (', ' + r['page'] if 'para' in r['page'] else '')
    year = f' ({r["year"]})' if r['year'] else ''
    return (f'<div class="pos"><p class="who"><b>{esc(r["who"][0].upper() + r["who"][1:])}</b></p><p>{esc(r["says"])}</p>'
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


def listing():
    a = ''.join(f'<li>{esc(r["who"])}, {esc(r["work"])}. {esc(r["edition"])}. {link(r["url"], r["url"])}</li>' for r in P)
    b = ''.join(f'<li>{esc(r["who"])}, <i>{esc(r["work"])}</i> {r["year"]}, {esc(r["page"])}. “{esc(r["quote"])}” '
                f'{seen(r)} {link(r["url"], r["url"])}</li>' for r in S)
    return f'<h3>Ancient texts</h3><ul>{a}</ul><h3>Modern scholars</h3><ul>{b}</ul>'


def main(out):
    body = re.sub(r'<p[ >](?:(?!</p>).)*</p>', paragraph, (HERE / 'page.html').read_text())
    body = re.sub(MACRO, macro, body)
    for k in ('text', 'scan', 'english'):
        body = body.replace('{{count:%s}}' % k, str(sum(r['checked'] == k for r in P)))
    body = body.replace('{{list}}', listing())
    assert '{{' not in body
    faces = ''.join(
        '@font-face{font-family:"%s";font-style:%s;font-weight:%s;font-display:swap;src:url(data:font/woff2;base64,%s) '
        'format("woff2");unicode-range:%s}' % (f, st, w, b64(f'fonts/{n}.woff2'), u)
        for f, st, w, n, u in [
            ('EB Garamond', 'normal', '400 600', 'EBGaramond-normal-latin', 'U+0-2FF,U+2000-206F,U+2190-21FF'),
            ('EB Garamond', 'italic', '400 500', 'EBGaramond-italic-latin', 'U+0-2FF,U+2000-206F,U+2190-21FF'),
            ('EB Garamond', 'normal', '400 600', 'EBGaramond-normal-greek', 'U+300-3FF'),
            ('EB Garamond', 'normal', '400 600', 'EBGaramond-normal-greek-ext', 'U+1F00-1FFF'),
            ('Marcellus', 'normal', '400', 'Marcellus-normal-latin', 'U+0-2FF,U+2000-206F')])
    stone = json.loads((HERE / 'stone.json').read_text())['wedges']
    body = body.replace('</nav>\n</header>', '</nav>\n  <img class="round" src="data:image/jpeg;base64,%s" id="stone-img" '
                        'alt="The marble Easter calendar of Ravenna: nineteen wedges of carved letters around a small cross">\n</header>'
                        % b64('stone.jpg'))
    about = ('An inquiry into why the early Christians disagreed about the date of Easter, told through one day, the fourteenth '
             'of the moon. The reader unrolls a carved marble calendar, compares Greek passages with translations, repairs '
             'an old table of dates and sees where scholars disagree. Lapis blue and marble; a long illustrated essay.')
    pathlib.Path(out).write_text(
        f'<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><title>The fourteenth day</title>'
        f'<meta name="claude:search" content="{about}"><meta name="viewport" content="width=device-width">'
        f'<style>{faces}\n{(HERE / "style.css").read_text()}</style></head><body>\n{body}\n'
        f'<script>const STONE={json.dumps(stone, ensure_ascii=False)}, FULL={json.dumps(moons())};\n{(HERE / "scenes.js").read_text()}</script></body></html>')


if __name__ == '__main__':
    main(sys.argv[1])
