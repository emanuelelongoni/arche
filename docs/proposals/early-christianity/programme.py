#!/usr/bin/env python3
"""Check programme.yaml and write programme.md from it.

    python3 programme.py            check, and say whether programme.md is up to date
    python3 programme.py --write    write programme.md

It checks that every theme of the Roman examination and every other requirement has a place, that whatever an inquiry
needs exists, and that nothing needs itself. It cannot check that the plan is wise.
"""
import pathlib, sys
import yaml

HERE = pathlib.Path(__file__).parent


def load():
    return yaml.safe_load((HERE / 'programme.yaml').read_text())


def check(d):
    pre = {p['id']: p for p in d['prerequisites']}
    inq = {i['id']: i for t in d['treatises'] for i in t['inquiries']}
    bad, all_ = [], {**pre, **inq}
    if len(all_) != len(pre) + sum(len(t['inquiries']) for t in d['treatises']):
        bad.append('an id occurs twice')
    covered = {c for x in all_.values() for c in x['covers']}
    wanted = set(d['theses']) | set(d['asks'])
    bad += [f'nothing covers {c}' for c in wanted - covered] + [f'unknown requirement {c}' for c in covered - wanted]
    bad += [f"{i['id']} needs {n}, which does not exist" for i in inq.values() for n in i['needs'] if n not in all_]

    def circle(x, path=()):
        if x in path:
            bad.append('a circle: ' + ' '.join(path + (x,)))
            return
        for n in all_.get(x, {}).get('needs', []):
            circle(n, path + (x,))
    for i in inq:
        circle(i)
    return bad


def sizes(d):
    units = d['prerequisites'] + [i for t in d['treatises'] for i in t['inquiries']]
    return dict(atoms=len({a.lower() for u in units for a in u['atoms']}),
                readings=sum(len(u['readings']) for u in units if 'built' not in u),
                inquiries=len(units), treatises=len(d['treatises']))


def write(d):
    n, o = sizes(d), []
    units = [i for t in d['treatises'] for i in t['inquiries']]
    name = {u['id']: u['title'] for u in d['prerequisites'] + units}
    shelf = yaml.safe_load((HERE / 'first-shelf' / 'pages.yaml').read_text()) if (HERE / 'first-shelf' / 'pages.yaml').exists() else []
    done = {p['covers'].lower() for p in shelf}
    mark = lambda s: f'**{s}** (written)' if s.lower() in done else s
    o += ['# A master’s degree in Early Christian Studies, on seven levels', '',
          '<!-- made by programme.py from programme.yaml: change that file, not this one -->', '',
          'Status: a proposal by Opus 5.6, not ruled on, and read by no historian. It is an outline: it names what is to be '
          'known and asked, and claims nothing about it.', '',
          '| Level | What it is here | How many |', '|---|---|---:|',
          f"| 0 | One thing to know: a word, a work, a witness, a person, an event, a tool | {n['atoms']} |",
          f"| 1 | A reading: one question, answered on a page | {n['readings']} |",
          f"| 2 | An inquiry: one thing carried through | {n['inquiries']}, of which 2 are written |",
          f"| 3 | A treatise: one argument | {n['treatises']} |",
          f"| 4 | A tree: the field, its history and its neighbours | {len(d['trees'])} |",
          f"| 5 | An arc: one idea through several fields | {len(d['arcs'])} |",
          f"| 6 | The atlas: one question put to every field | {len(d['atlas'])} |", '', '## Before the degree', '']
    for p in d['prerequisites']:
        o += [f"### {p['title']}", '', p['why'], '', *[f'- {mark(r)}' for r in p['readings']], '',
              'To know: ' + '; '.join(mark(a) for a in p['atoms']) + '.', '']
    o += ['## The degree', '']
    for t in d['treatises']:
        o += [f"### {t['title']}", '', f"*{t['argument']}*", '']
        for i in t['inquiries']:
            o += [f"#### {i['title']}", '']
            if i.get('built'):
                o += [f"Written: [open the inquiry]({i['built']}).", '']
            else:
                o += [*[f'- {mark(r)}' for r in i['readings']], '']
            o += ['Needs: ' + '; '.join(name[x] for x in i['needs']) + '.', '',
                  'To know: ' + '; '.join(mark(a) for a in i['atoms']) + '.', '']
    for head, key in (('Level 4: the trees', 'trees'), ('Level 5: the arcs', 'arcs'), ('Level 6: the atlas', 'atlas')):
        o += [f'## {head}', '', *[f"- **{x['title']}** " + (f"({x['through']}) " if 'through' in x else '') + x['says'] for x in d[key]], '']
    o += ['## Is anything missing?', '', 'Each theme of the final examination in Rome, and each requirement of the other '
          'programmes, with the inquiries that cover it.', '', '| Asked for | Where |', '|---|---|']
    alls = d['prerequisites'] + units
    for k, v in {**d['theses'], **d['asks']}.items():
        o.append(f"| {v} | {'; '.join(u['title'] for u in alls if k in u['covers'])} |")
    return '\n'.join(o) + '\n'


if __name__ == '__main__':
    d = load()
    bad = check(d)
    for b in bad:
        print('ERROR', b)
    out, text = HERE / 'programme.md', write(d)
    if '--write' in sys.argv:
        out.write_text(text)
    elif not out.exists() or out.read_text() != text:
        bad.append('stale')
        print('ERROR programme.md is out of date: run with --write')
    print(sizes(d), 'errors:', len(bad))
    sys.exit(bool(bad))
