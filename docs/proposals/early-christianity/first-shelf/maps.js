/* The two maps: the threads between things in time, and the whole degree. */

/* Everything that can be reached from id along the links, not counting id itself. */
function along(id, links, from, to) {
  const got = new Set(), next = [id];
  while (next.length) { const x = next.pop(); for (const l of links) if (l[from] === x && !got.has(l[to]) && l[to] !== id) { got.add(l[to]); next.push(l[to]); } }
  return got;
}

let chosen = '';
function loom() {
  const root = $('#loom'); if (root.childElementCount) return;
  const W = 1500, H = 660, KNOTS = [[-360, 90], [0, 250], [250, 560], [300, 640], [450, 1130], [560, 1230], [740, 1290], [1060, 1350], [1860, 1395], [1960, 1450]];
  const X = y => { for (let i = 1; i < KNOTS.length; i++) if (y <= KNOTS[i][0]) { const [a, p] = KNOTS[i - 1], [b, q] = KNOTS[i]; return p + (y - a) / (b - a) * (q - p); } return 1450; };
  const SHIFT = { john: -14, didache: -36, barnabas: 34, roberts: 20, bryennios: 16, tischendorf: -12, h1056: -18, jerome: 26, socrates: 20, twoways: -20 };
  const at = t => [X(t.year) + (SHIFT[t.id] || 0), H - 78 - t.lane * 88];
  const s = svg('svg', { viewBox: `0 0 ${W} ${H}`, role: 'group', 'aria-label': 'Things in the order of time, joined by threads of influence' });
  for (const [y, n] of [[-300, '300 BC'], [1, 'AD 1'], [100, '100'], [200, '200'], [300, '300'], [350, '350'], [400, '400'], [450, '450'], [525, ''], [731, ''], [1056, ''], [1900, '1900']]) s.append(svg('path', { d: `M${X(y)} 20 V${H - 40}`, class: 'grid' }), text(X(y), H - 18, n, 'tick'));
  for (const [l, n] of [[0, 'words'], [1.2, 'time'], [2.5, 'copies'], [4.5, 'books'], [6, 'power']]) s.append(text(10, H - 78 - l * 88 + 5, n, 'lane'));
  const lines = THREADS.map(t => {
    const [a, b] = at(thingOf(t.from)), [c, d] = at(thingOf(t.to)), m = Math.max(24, Math.abs(c - a) * .45), flat = Math.abs(d - b) < 12 ? -26 : 0;
    const e = svg('path', { d: `M${a} ${b} C${a + m} ${b + flat} ${c - m} ${d + flat} ${c} ${d}`, class: 'line ' + t.how }); s.append(e); return e;
  });
  const nodes = {};
  THINGS.forEach(t => {
    const [x, y] = at(t), g = svg('g', { class: 'node l' + Math.min(2, pageOf(t.page).level), tabindex: 0, role: 'button', 'aria-label': t.name + ', ' + t.date });
    g.append(svg('circle', { cx: x, cy: y, r: 22, class: 'hit' }), svg('circle', { cx: x, cy: y, r: 8 }));
    const words = t.short.split(' '), rows = ['']; for (const w of words) { if ((rows.at(-1) + ' ' + w).length > 13 && rows.at(-1)) rows.push(w); else rows[rows.length - 1] = (rows.at(-1) + ' ' + w).trim(); }
    rows.forEach((r, i) => g.append(text(x, y + 23 + i * 14, r, 'name')));
    const go = () => { pick(t.id); if (innerWidth < 760) seek(); else { const y = out.getBoundingClientRect().top - innerHeight + 280; if (y > 0) scrollBy({ top: y, behavior: still ? 'auto' : 'smooth' }); } }; g.addEventListener('click', go); g.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); go(); } });
    nodes[t.id] = g; s.append(g);
  });
  const scroll = make('div', 'scroll'), out = live('panel threads'), key = make('p', 'key');
  key.innerHTML = '<span><i class="before"></i>before it</span><span><i class="after"></i>after it</span><span><i class="shown"></i>the source says so</span><span><i class="argued"></i>reported or argued by scholars</span><span><i class="ours"></i>our own link</span><span><i class="sought"></i>looked for, not found</span>';
  scroll.append(s); root.append(make('p', 'small drag', 'Drag the picture sideways. It goes from Aristotle to 1935.'), scroll, key, out);
  function pick(id) {
    chosen = id; const real = THREADS.filter(t => t.how === 'shown' || t.how === 'argued'), up = along(id, real, 'to', 'from'), down = along(id, real, 'from', 'to');
    /* A link of our own lights the thing at its other end, and nothing beyond. */
    THREADS.forEach(t => { if (t.how === 'ours') { if (t.to === id) up.add(t.from); if (t.from === id) down.add(t.to); } });
    s.classList.add('picked');
    for (const k in nodes) { nodes[k].classList.toggle('on', k === id); nodes[k].classList.toggle('up', up.has(k)); nodes[k].classList.toggle('down', down.has(k)); }
    THREADS.forEach((t, i) => { const c = lines[i].classList, r = t.how === 'shown' || t.how === 'argued', o = t.how === 'ours'; c.toggle('up', (r && (t.to === id || up.has(t.to)) && up.has(t.from)) || (o && t.to === id)); c.toggle('down', (r && (t.from === id || down.has(t.from)) && down.has(t.to)) || (o && t.from === id)); c.toggle('near', t.how === 'sought' && (t.from === id || t.to === id)); });
    const t = thingOf(id), p = pageOf(t.page), head = make('div', 'what'), a = make('a', 'go', 'Read: ' + p.title); a.href = hrefOf(p);
    head.append(make('p', 'count', when(t)), make('h3', '', t.name), a);
    const side = (list, end, title) => {
      const e = make('div', end === 'from' ? 'before' : 'after'); e.append(make('h4', '', title)); if (!list.length) e.append(make('p', 'small', 'No thread on this shelf.'));
      list.forEach(x => { const d = threadCard(x, end), o = thingOf(x[end]); $('p.how', d).append(' ', button('Follow it to ' + o.short, () => { pick(o.id); centre(o.id); }, 'plain')); e.append(d); }); return e;
    };
    out.replaceChildren(head, side(THREADS.filter(x => x.to === id), 'from', 'Before it'), side(THREADS.filter(x => x.from === id), 'to', 'After it'));
  }
  const seek = () => out.scrollIntoView({ block: innerWidth < 760 ? 'start' : 'nearest', behavior: still ? 'auto' : 'smooth' });
  const centre = id => { const [x] = at(thingOf(id)), k = s.getBoundingClientRect().width / W; scroll.scrollTo({ left: x * k - scroll.clientWidth / 2, behavior: still ? 'auto' : 'smooth' }); };
  pick('didache'); requestAnimationFrame(() => { const [x] = at(thingOf('didache')); scroll.scrollLeft = x * s.getBoundingClientRect().width / W - scroll.clientWidth / 2; });
}

function degree() {
  const root = $('#map'); if (root.childElementCount) return;
  const ALL = [], links = [], page = new Map(PAGES.filter(p => p.covers).map(p => [p.covers.toLowerCase(), p]));
  const INQ = { 'fourteenth-day': 'fourteenth', 'battle-at-night': 'battle' }, out = live('panel threads'), els = {};
  const block = (o, kind) => {
    const e = button('', () => pick(o.id), 'block ' + kind), r = o.readings || [], a = o.atoms || [];
    const lit = [...r, ...a].filter(x => page.has(String(x).toLowerCase())).length;
    e.append(says('b', '', o.title)); e.addEventListener('click', () => out.scrollIntoView({ block: 'nearest', behavior: still ? 'auto' : 'smooth' })); const d = make('span', 'dots');
    d.setAttribute('aria-hidden', 'true'); r.forEach(x => d.append(make('i', page.has(String(x).toLowerCase()) ? 'r lit' : 'r'))); a.forEach(x => d.append(make('i', page.has(String(x).toLowerCase()) ? 'a lit' : 'a')));
    e.append(d); if (lit || INQ[o.id]) e.classList.add('lit');
    ALL.push(o); (o.needs || []).forEach(n => links.push({ from: n, to: o.id })); els[o.id] = e; return e;
  };
  const layer = (n, t, list, cls) => { const e = make('div', 'layer ' + (cls || '')); e.append(make('p', 'level', '<b>' + n + '</b> ' + t)); const w = make('div', 'things'); list.forEach(x => w.append(x)); e.append(w); return e; };
  const note = x => { const e = make('details', 'high'); e.append(says('summary', '', x.title), says('p', '', x.says)); if (x.through) e.append(says('p', 'small', 'Through ' + (Array.isArray(x.through) ? x.through.join(', ') : x.through))); return e; };
  const cols = DEGREE.treatises.map(t => { const e = make('div', 'column'); e.append(says('h3', '', t.title), says('p', 'small', t.argument)); t.inquiries.forEach(i => e.append(block(i, 'inq'))); return e; });
  root.append(layer(6, 'Atlas. One question put to every subject', DEGREE.atlas.map(note)), layer(5, 'Arcs. One question through several subjects', DEGREE.arcs.map(note)), layer(4, 'Trees. The subject and its neighbours', DEGREE.trees.map(note)),
    layer(3, 'Treatises. One argument each, and under it the inquiries of level 2. A bar is a reading of level 1, a dot is a thing of level 0', cols, 'columns'),
    layer('Below', 'What one brings or learns first', DEGREE.prerequisites.map(p => block(p, 'pre'))));
  function pick(id) {
    const o = ALL.find(x => x.id === id), up = along(id, links, 'to', 'from'), down = along(id, links, 'from', 'to'), name = x => ALL.find(y => y.id === x).title;
    for (const k in els) { els[k].classList.toggle('on', k === id); els[k].classList.toggle('up', up.has(k)); els[k].classList.toggle('down', down.has(k)); els[k].setAttribute('aria-pressed', String(k === id)); }
    const go = (list, t, cls) => { const e = make('div', cls); e.append(make('h4', '', t)); if (!list.length) e.append(make('p', 'small', 'Nothing in this plan.')); list.forEach(x => e.append(button(name(x), () => { pick(x); }, 'plain'))); return e; };
    const item = x => { const p = page.get(String(x).toLowerCase()), li = make('li'); if (p) { const a = says('a', '', String(x)); a.href = hrefOf(p); li.append(a); } else li.textContent = x; return li; };
    const head = make('div', 'what'); head.append(make('p', 'count', o.why ? 'Learned first' : 'Inquiry, level 2'), says('h3', '', o.title)); if (o.why) head.append(says('p', '', o.why));
    if (INQ[id]) { const a = make('a', 'go', 'Read it'); a.href = hrefOf(pageOf(INQ[id])); head.append(a); }
    const r = make('ul'), l = make('ul', 'inline'); (o.readings || []).forEach(x => r.append(item(x))); (o.atoms || []).forEach(x => l.append(item(x)));
    head.append(make('h4', '', 'Readings, level 1'), r, make('h4', '', 'Things to know, level 0'), l);
    (els[id].closest('.column') || els[id]).after(out);
    out.replaceChildren(head, go(links.filter(x => x.to === id).map(x => x.from), 'What it needs', 'before'), go(links.filter(x => x.from === id).map(x => x.to), 'What builds on it', 'after'));
  }
  pick('nuisance');
}
