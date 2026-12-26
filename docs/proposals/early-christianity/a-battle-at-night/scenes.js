{
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
/* t is our own markup, never what a reader typed: that goes through textContent. */
const make = (tag, cls, t) => { const e = document.createElement(tag); if (cls) e.className = cls; if (t !== undefined) e.innerHTML = t; return e; };
const store = {
  get(k) { try { return localStorage.getItem('battle-at-night.' + k) || ''; } catch { return ''; } },
  set(k, v) { try { localStorage.setItem('battle-at-night.' + k, v); } catch {} },
};
const rec = id => RECORDS[id];
const still = matchMedia('(prefers-reduced-motion: reduce)').matches;

/* Notes behind the word "source" */
for (const b of $$('.mk')) b.addEventListener('click', () => {
  const n = document.getElementById(b.getAttribute('aria-controls'));
  n.hidden = !n.hidden; b.setAttribute('aria-expanded', String(!n.hidden));
});

/* What the reader writes */
for (const box of $$('.write')) {
  const id = 'write-' + box.dataset.key, label = make('label'), area = make('textarea');
  label.textContent = box.dataset.label; label.htmlFor = area.id = id; area.value = store.get(box.dataset.key);
  box.append(label, area);
  if (box.dataset.then) {
    const then = make('p', 'then'), b = make('button', '', 'Compare');
    then.textContent = box.dataset.then; then.hidden = true; box.append(b, then);
    b.addEventListener('click', () => { then.hidden = false; b.remove(); });
  }
  area.addEventListener('input', () => { store.set(box.dataset.key, area.value); echo(); });
}
function echo() {
  const box = $('.echo'), v = ($('#write-guess').value || '').trim();
  box.replaceChildren();
  if (v) { const q = make('blockquote'); q.textContent = v; box.append(make('p', '', 'At the beginning you wrote:'), q); }
  box.append(make('p', '', v ? 'Whom would you have agreed with? Here are five answers from this page, in our words.' : 'What does it say, then, that the Son is <i>homoousios</i> with the Father? Here are five answers from this page, in our words.'),
    make('ul', '', '<li><b>Eusebius of Caesarea.</b> He is like the Father alone, and like nothing that was made.</li><li><b>Bishops who shunned the word.</b> It says that Father and Son are one and the same, and takes away the Son’s own existence.</li><li><b>The five who refused, in Socrates.</b> It makes him a piece, a shoot or an offspring, as with bodies.</li><li><b>Basil of Caesarea.</b> There are two of one nature, and the one has his being from the other.</li><li><b>Epiphanius.</b> There is one <i>hypostasis</i>, and yet Father and Son each have a being of their own.</li>'));
}
echo();

for (const c of $$('.choice')) for (const b of $$('button', c)) {
  b.setAttribute('aria-pressed', 'false');
  b.addEventListener('click', () => {
    for (const o of $$('button', c)) o.setAttribute('aria-pressed', String(o === b));
    $('.say', c).textContent = b.dataset.say; $('.say', c).hidden = false;
  });
}

/* Who is who, within reach everywhere */
{
  const b = $('#who-open'), w = $('#who');
  const show = on => { w.hidden = !on; b.setAttribute('aria-expanded', String(on)); b.textContent = on ? 'Close' : 'Who is who'; };
  b.addEventListener('click', () => show(w.hidden));
  addEventListener('keydown', e => { if (e.key === 'Escape' && !w.hidden) { show(false); b.focus(); } });
}

/* A row of buttons of which one is down. */
function tabs(names, pick, first = 0) {
  const row = make('div', 'row');
  const bs = names.map((n, i) => { const b = make('button', '', n); b.addEventListener('click', () => go(i)); row.append(b); return b; });
  function go(i) { bs.forEach((b, k) => b.setAttribute('aria-pressed', String(k === i))); pick(i); }
  row.start = () => go(first);
  return row;
}
/* Each picture is redrawn at the width it really has, so its letters keep their size. */
function drawn(host, height, draw) {
  const s = document.createElementNS('http://www.w3.org/2000/svg', 'svg'); s.setAttribute('aria-hidden', 'true'); host.append(s);
  const go = () => {
    const c = getComputedStyle(host), W = Math.max(240, host.clientWidth - parseFloat(c.paddingLeft) * 2);
    const h = typeof height === 'function' ? height(W) : height;
    s.setAttribute('viewBox', `0 0 ${W} ${h}`); s.innerHTML = draw(W, h);
  };
  addEventListener('resize', go); go();
  return go;
}
const text = (x, y, s, o = '') => `<text x="${x}" y="${y}" ${o}>${s}</text>`;
/* The same random numbers each time, so that a redrawn sky keeps its stars. */
const dice = seed => () => (seed = (seed * 16807) % 2147483647) / 2147483647;

/* Night: stars, two hills, and the lamps of two camps. light: 0 night, 1 morning. sides: which camp is lit. */
function field(W, H, light, sides) {
  const r = dice(11), mix = (a, b) => `color-mix(in oklab, ${b} ${light * 100}%, ${a})`;
  let s = `<defs><linearGradient id="sky${light}" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="${mix('#0b1028', '#5f86b4')}"/><stop offset="1" stop-color="${mix('#1c2a55', '#f6cf92')}"/></linearGradient>
    <radialGradient id="glow"><stop offset="0" stop-color="#ffd98a" stop-opacity=".75"/><stop offset="1" stop-color="#ffb84d" stop-opacity="0"/></radialGradient></defs>
    <rect width="${W}" height="${H}" fill="url(#sky${light})"/>`;
  if (light < 1) for (let i = 0; i < W / 9; i++) s += `<circle cx="${r() * W}" cy="${r() * H * .62}" r="${.5 + r() * 1.1}" fill="#fff" opacity="${(1 - light) * (.3 + r() * .7)}"/>`;
  const hill = (x0, x1, top, c) => `<path d="M${x0} ${H}V${H * .82}C${x0 + (x1 - x0) * .25} ${top} ${x0 + (x1 - x0) * .7} ${top} ${x1} ${H}Z" fill="${c}"/>`;
  s += `<rect y="${H * .9}" width="${W}" height="${H * .1 + 1}" fill="${mix('#0a0f22', '#6d7f56')}"/>`;
  s += hill(-W * .12, W * .5, H * .6, mix('#0a0f22', '#7c8d5f')) + hill(W * 1.12, W * .5, H * .6, mix('#0a0f22', '#71835b'));
  for (const side of [0, 1]) for (let i = 0; i < 7; i++) {
    const t = .05 + i * (W < 520 ? .05 : .058), k = W < 520 ? .62 : 1, x = side ? W * (1 - t) : W * t, y = H * (.8 + .025 * Math.abs(3 - i) + (i % 2) * .035);
    s += `<path d="M${x - 11 * k} ${y + 9 * k}L${x} ${y - 9 * k}L${x + 11 * k} ${y + 9 * k}Z" fill="${mix('#1d2647', '#efe3c8')}"/>`;
    if (sides[side]) s += `<circle cx="${x}" cy="${y}" r="${26 * k}" fill="url(#glow)"/><circle cx="${x}" cy="${y + 2}" r="2.6" fill="#ffe9b0"/>`;
  }
  return s;
}
drawn($('#hero-word'), W => Math.min(420, W * .82), (W, H) => field(W, H, 0, [1, 1])
  + text(W / 2, H * .4, 'ὁμοούσιος', `text-anchor="middle" class="leaf" style="font-size:${Math.min(92, W * .19)}px"`));

/* The scroll. 1 marks what the creed of 325 does not have; / is the end of a painted line. */
{
  const parts = [
    ['Πιστεύω εἰς ἕνα Θεόν, πατέρα παντοκράτορα,', 'I believe in one God, Father almighty,'], ['ποιητὴν', 'maker'],
    ['οὐρανοῦ καὶ γῆς,/', 'of heaven and earth,', 1], ['ὁρατῶν τε πάντων καὶ ἀοράτων.', 'of all things seen and unseen,'],
    ['καὶ εἰς ἕνα κύριον Ἰησοῦν Χριστόν,', 'and in one Lord, Jesus Christ,'], ['τὸν υἱὸν/ τοῦ Θεοῦ τὸν μονογενῆ,', 'the only-begotten Son of God,'],
    ['τὸν ἐκ τοῦ πατρὸς γεννηθέντα', 'begotten from the Father'], ['πρὸ πάντων τῶν αἰώνων·/', 'before all ages,', 1],
    ['φῶς ἐκ φωτός,', 'light from light,'], ['Θεὸν ἀληθινὸν ἐκ Θεοῦ ἀληθινοῦ,', 'true God from true God,'], ['γεννηθέντα, οὐ/ ποιηθέντα,', 'begotten, not made,'],
    ['ὁμοούσιον', 'homoousion', 2], ['τῷ πατρί,', 'with the Father,'], ['δι᾽ οὗ τὰ πάντα ἐγένετο.', 'through whom all things came to be;'],
    ['Τὸν δι᾽ ἡμᾶς τοὺς/ ἀνθρώπους καὶ διὰ τὴν ἡμετέραν σωτηρίαν κατελθόντα', 'who for us human beings and for our salvation came down'],
    ['ἐκ τῶν οὐρανῶν/', 'from heaven', 1], ['καὶ σαρκωθέντα', 'and took flesh'], ['ἐκ πνεύματος Ἁγίου καὶ Μαρίας τῆς παρθένου', 'from the Holy Spirit and Mary the virgin', 1],
    ['καὶ ἐνανθρω/πήσαντα.', 'and became human,'], ['σταυρωθέντα τε ὑπὲρ ἡμῶν ἐπὶ Ποντίου Πιλάτου./', 'and was crucified for us under Pontius Pilate,', 1],
    ['καὶ παθόντα,', 'and suffered,'], ['καὶ ταφέντα…', 'and was buried…', 1]];
  const f = $('#fig-scroll'), row = make('div', 'row'), b = make('button', '', 'Fade what is not in the creed of 325');
  b.setAttribute('aria-pressed', 'false'); row.append(b);
  const pic = make('div', 'fathers'); f.append(pic);
  drawn(pic, W => Math.max(120, W * .24), (W, H) => {
    const n = W < 520 ? 7 : 11, step = W / n, m = (n - 1) / 2, robes = ['#7a2f2a', '#25406e', '#8a6a2a', '#3e5a46', '#5a3a5e'];
    let s = `<rect width="${W}" height="${H}" fill="#d9a93f"/><rect width="${W}" height="${H}" fill="url(#leafy)" />`;
    for (const back of [1, 0]) for (let i = 0; i < n; i++) {
      if ((i % 2 === 0) === !!back) continue;
      const mid = i === m, x = step * (i + .5), y = H * (mid ? .34 : back ? .36 : .44), q = Math.min(step * .36, H * .16), c = mid ? '#6b1f3d' : robes[i % 5];
      s += `<path d="M${x - step * .56} ${H}C${x - step * .56} ${y + q * 1.6} ${x - q} ${y + q * .9} ${x} ${y + q * .9}S${x + step * .56} ${y + q * 1.6} ${x + step * .56} ${H}Z" fill="${c}" stroke="#2a1c10" stroke-width="1.2"/>`
        + (mid ? '' : `<path d="M${x - q * .55} ${y + q}L${x} ${H * .86}L${x + q * .55} ${y + q}" fill="none" stroke="#f1e6cd" stroke-width="${q * .3}"/>${[.3, .62].map(k => `<path d="M${x} ${y + q * 1.5 + k * H * .3}m-4 0h8m-4 -4v8" stroke="#2a1c10" stroke-width="2"/>`).join('')}`)
        + `<circle cx="${x}" cy="${y}" r="${q * 1.12}" fill="#f0cb62" stroke="#8a5a12" stroke-width="1.6"/>`
        + `<ellipse cx="${x}" cy="${y + q * .08}" rx="${q * .5}" ry="${q * .64}" fill="#c98f5f"/>`
        + `<path d="M${x - q * .5} ${y + q * .12}Q${x - q * .45} ${y + q * 1.15} ${x} ${y + q * 1.2}T${x + q * .5} ${y + q * .12}Q${x} ${y + q * .55} ${x - q * .5} ${y + q * .12}Z" fill="${mid ? '#5a3820' : ['#ece6da', '#6a5140', '#cfc6b6'][i % 3]}"/>`
        + `<path d="M${x - q * .22} ${y - q * .04}h.1M${x + q * .22} ${y - q * .04}h.1" stroke="#2a1c10" stroke-width="${q * .12}" stroke-linecap="round"/>`
        + (mid ? `<path d="M${x - q * .55} ${y - q * .3}V${y - q * .8}L${x - q * .25} ${y - q * .55}L${x} ${y - q * .95}L${x + q * .25} ${y - q * .55}L${x + q * .55} ${y - q * .8}V${y - q * .3}Z" fill="#c8901e" stroke="#2a1c10"/>`
          : `<path d="M${x - q * .5} ${y}Q${x - q * .45} ${y - q * .62} ${x} ${y - q * .6}T${x + q * .5} ${y}Q${x} ${y - q * .45} ${x - q * .5} ${y}Z" fill="${['#ece6da', '#6a5140', '#cfc6b6'][i % 3]}"/>`);
    }
    return s;
  });
  const gr = make('p', 'greek'), en = make('p', 'eng'), now = make('p', 'now'), lack = make('p', 'small');
  gr.lang = 'grc';
  lack.textContent = 'Two things go the other way. After “begotten from the Father” the creed of 325 had “that is, from the ousia of the Father, God from God”. After “through whom all things came to be” it had “those in heaven and those on earth”. The later text leaves both out. Very small differences, such as “we believe” for “I believe”, are not shown.';
  lack.hidden = true;
  const lines = [make('span', 'line')], all = [];
  parts.forEach(([g, e, k], i) => {
    const cls = 'ph' + (k === 1 ? ' late' : k === 2 ? ' key' : ''), t = make('span', cls, e);
    const on = () => { for (const x of all) x.el.classList.toggle('lit', x.i === i); now.textContent = e; };
    const add = el => { all.push({ el, i }); el.addEventListener('click', on); return el; };
    g.split('/').forEach((bit, j) => {
      if (j) lines.push(make('span', 'line'));
      if (!bit.trim()) return;
      const q = add(make('button', cls, bit.trim())); q.addEventListener('focus', on); lines.at(-1).append(q, ' ');
    });
    en.append(add(t), ' ');
  });
  gr.append(...lines);
  const sheet = make('div', 'sheet'); sheet.append(gr); now.textContent = 'Touch a phrase on the scroll.'; f.append(sheet, now, en, row, lack);
  b.addEventListener('click', () => { const on = f.classList.toggle('early'); b.setAttribute('aria-pressed', String(on)); lack.hidden = !on; });
}

/* Who was homoousios with whom */
{
  const f = $('#fig-pairs'), list = make('div', 'list'), out = make('div', 'out'); out.setAttribute('aria-live', 'polite');
  const items = [
    ['The Word of God', 'the Mind that makes the world', rec('poimandres'), 'From a book that speaks in the name of Hermes, a god of Greeks and Egyptians. The Word is here a divine being, not a book. It has leapt up from the lower elements to the pure part of the world above, and'],
    ['What is good', 'what it brings forth', rec('ptolemy'), 'Ptolemy was a Christian teacher of the school of Valentinus, which other Christians came to reject. He writes to a woman named Flora. How can decay and darkness come from a source that is good? A good source ought to bring forth only good things. She should not be troubled by this now, he says, though it is hard to see,'],
    ['The souls of animals', 'our own souls', rec('porphyry'), 'Porphyry was a philosopher who did not eat meat. He first lets the other side speak at length. In that speech stands this objection:'],
    ['The earthly soul of a human being', 'the souls of beasts', rec('beasts'), 'From the same school as Ptolemy. A lower god makes the first human being. Out of matter'],
    ['The body of Jesus', 'the church', rec('church'), 'From the same school, on the saying of Jesus about taking up one’s cross. In this text Jesus and Christ are not simply the same. Someone, probably Christ, took up'],
    ['The human soul at its best', 'the divine', rec('plotinus'), 'Plotinus was the greatest philosopher of the third century. Look at a soul that has been made clean, he says, and you find wisdom and virtue in it. These would not come to be in something poor and mortal,']];
  items.forEach(([a, b, r, note]) => {
    const k = make('button', '', a);
    k.addEventListener('click', () => {
      for (const o of $$('button', list)) o.setAttribute('aria-pressed', String(o === k));
      out.innerHTML = `<p class="pair"><span>${a}</span><b class="gr" lang="grc">ὁμοούσιος</b><span>${b}</span></p><p>${note}</p><blockquote>${r.english}</blockquote><p class="gr" lang="grc">${r.original}</p>`
        + `<p class="small">${r.who[0].toUpperCase() + r.who.slice(1)}, ${r.work}. <a href="${r.url}">See the source</a>.</p>`;
    });
    list.append(k);
  });
  f.append(list, out); $('button', list).click();
}

/* Three ways to come from something */
{
  const f = $('#fig-ways'), cap = make('p'), pic = make('div'), lab = make('label', 'slide'), sl = make('input');
  cap.setAttribute('aria-live', 'polite'); sl.type = 'range'; sl.min = 0; sl.max = 100; sl.value = 0;
  let way = 0, go = null;
  const say = [
    ['A root lies in the earth.', 'A shoot is pushing out of it.', 'The shoot has come out of the root and is still joined to it. It is one plant, grown longer.'],
    ['A father stands alone.', 'Something leaves him, and a child is growing.', 'Now there are two. In the common view of the time, seed flows out of the father’s body and becomes the child. Something of his has left him.'],
    ['A lump of gold lies there whole.', 'One piece after another is cut off.', 'Each piece is gold, just as the lump is. And the lump is smaller by what has been cut off.']];
  const row = tabs(['Like a shoot from a root', 'Like a child from its father', 'Like pieces from a lump of gold'], i => { way = i; sl.value = 0; draw(); });
  const draw = () => { if (go) go(); cap.textContent = say[way][+sl.value > 90 ? 2 : +sl.value > 3 ? 1 : 0]; };
  lab.append(make('span', '', 'Drag to let it happen'), sl); sl.addEventListener('input', draw);
  f.append(row, lab, pic, cap);
  const man = (x, y, h, c) => `<g fill="${c}"><circle cx="${x}" cy="${y - h * .86}" r="${h * .13}"/><path d="M${x - h * .2} ${y}C${x - h * .24} ${y - h * .5} ${x - h * .16} ${y - h * .7} ${x} ${y - h * .7}S${x + h * .24} ${y - h * .5} ${x + h * .2} ${y}Z"/></g>`;
  const lump = (x, y, r) => `<path d="M${x - r} ${y}C${x - r * 1.05} ${y - r * .8} ${x - r * .4} ${y - r * 1.15} ${x + r * .1} ${y - r}S${x + r * 1.1} ${y - r * .6} ${x + r} ${y}Z" fill="url(#au)" stroke="#7a5310"/>`;
  go = drawn(pic, 230, (W, H) => {
    const t = sl.value / 100, m = W / 2, g = 176, au = '<defs><linearGradient id="au" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#ffe59a"/><stop offset=".5" stop-color="#d9a22e"/><stop offset="1" stop-color="#9a6a14"/></linearGradient></defs>';
    if (way === 0) {
      const top = g - 150 * t, roots = [[-90, 40], [-48, 48], [0, 50], [46, 47], [92, 38]].map(([a, b]) => `<path d="M${m} ${g}Q${m + a * .3} ${g + b * .4} ${m + a} ${g + b}" stroke="#8a5a34" stroke-width="7" fill="none" stroke-linecap="round"/>`).join('');
      const leaves = [.35, .55, .75, .95].filter(k => t > k).map((k, i) => `<path d="M${m} ${g - 150 * k}q${i % 2 ? 36 : -36} -26 ${i % 2 ? 52 : -52} 2q${i % 2 ? -26 : 26} 14 ${i % 2 ? -52 : 52} -2Z" fill="#5d8a4a"/>`).join('');
      return `<path d="M0 ${g}H${W}" stroke="var(--soft)" stroke-dasharray="3 5"/>${roots}<path d="M${m} ${g}V${top}" stroke="#5d8a4a" stroke-width="7" stroke-linecap="round" opacity="${t ? 1 : 0}"/>${leaves}`;
    }
    if (way === 1) {
      const d = Math.min(120, W * .24), n = Math.round(t * 9), dots = Array.from({ length: n }, (_, i) => `<circle cx="${m - d + 30 + i * (2 * d - 50) / 9}" cy="${g - 62 - Math.sin(i / 9 * Math.PI) * 22}" r="3.4" fill="var(--red)"/>`).join('');
      return man(m - d, g + 24, 160, 'var(--blue)') + dots + (t > .25 ? man(m + d, g + 24, 90 * Math.min(1, (t - .25) / .6), 'var(--gold)') : '');
    }
    const R = 74, cut = [0, 1, 2].map(i => Math.max(0, Math.min(1, t * 3.2 - i))), r = R * Math.cbrt(1 - .19 * (cut[0] + cut[1] + cut[2]));
    const sp = Math.min(62, W * .15), q = Math.min(26, sp * .46), x0 = m - Math.min(110, W * .22);
    return au + `<path d="M${x0 - R} ${g + 24}V${g + 24 - R}" stroke="none"/>` + lump(x0, g + 24, r) + cut.map((c, i) => c ? lump(x0 + 60 + (55 + i * sp) * c - 30 * (1 - c), g + 24, q * c) : '').join('')
      + (t > .55 ? `<path d="M${x0 - R} ${g + 24}C${x0 - R * 1.05} ${g + 24 - R * .8} ${x0 - R * .4} ${g + 24 - R * 1.15} ${x0 + R * .1} ${g + 24 - R}S${x0 + R * 1.1} ${g + 24 - R * .6} ${x0 + R} ${g + 24}" fill="none" stroke="var(--soft)" stroke-dasharray="3 4"/>` : '');
  });
  row.start();
}

/* The creed of the council, compared with the one that Eusebius had read out */
{
  const parts = [['We believe in one God, Father almighty, maker of all things seen and unseen,'], ['and in one Lord, Jesus Christ,'], ['the Son of God,'],
    ['begotten from the Father, only-begotten,'], ['that is, from the <i>ousia</i> of the Father,', 1], ['God from God, light from light,'], ['true God from true God,', 1],
    ['begotten, not made,', 1], ['<i>homoousios</i> with the Father,', 1], ['through whom all things came to be,'], ['those in heaven and those on earth;', 1],
    ['who for us human beings', 1], ['and for our salvation'], ['came down', 1], ['and took flesh,'], ['became human,', 1], ['suffered, and rose on the third day,'],
    ['went up to heaven, and is coming to judge the living and the dead;'], ['and in the Holy Spirit.'],
    ['But those who say: there was a time when he was not, or: before he was begotten he was not, or that he came to be out of nothing, or from another <i>hypostasis</i> or <i>ousia</i> […], these the church condemns.', 1]];
  const f = $('#fig-creeds'), row = make('div', 'row'), b = make('button', '', 'Gild what was not in Eusebius’ creed'), p = make('p', 'pieces'), cap = make('p');
  parts.forEach(([t, k]) => p.append(make('span', k ? 'new' : '', t), ' '));
  cap.setAttribute('aria-live', 'polite'); cap.textContent = `The creed of 325 in ${parts.length} pieces. The cuts are ours, and the last piece is shortened.`;
  row.append(b); f.append(row, p, cap);
  b.addEventListener('click', () => {
    f.classList.add('gilt'); b.setAttribute('aria-pressed', 'true');
    cap.textContent = `By this count ${parts.filter(x => x[1]).length} of the ${parts.length} pieces are new. In the others we have passed over small changes of wording. Some things also went the other way: Eusebius had called the Son “the Word of God”, “life from life” and “first-born of all creation”, begotten “before all ages”, and the council's text does not. Where the council has “became human”, he had “lived among human beings”.`;
  });
}

/* The battle at night */
{
  const f = $('#fig-night'), pic = make('div', 'sky'), out = make('div', 'heard'); out.setAttribute('aria-live', 'polite');
  let at = 0;
  const say = [
    ['You are on the hill of those who hold to the word.', 'You say', 'The Son is <i>homoousios</i> with the Father.', 'On the other hill they hear', 'The Son has no existence of his own. Father and Son are one and the same.', 'They call you blasphemers and followers of Sabellius.'],
    ['You are on the hill of those who avoid the word.', 'You say', 'The Son has an existence of his own. This word takes it away.', 'On the other hill they hear', 'There is more than one God.', 'They turn away from you as from pagans.'],
    ['Two bishops, one from each hill, as Socrates sees them a century later.', 'Eustathius of Antioch says', 'The Son has an existence of his own. There is one God in three <i>hypostaseis</i>.', 'Eusebius of Caesarea says', 'The Son has an existence of his own. There is one God in three <i>hypostaseis</i>.', '“And yet, I do not know how, they could not agree with each other.” (A <i>hypostasis</i> is something that exists in its own right.)']];
  let go = null;
  const row = tabs(['Stand with those who hold the word', 'Stand with those who avoid it', 'Wait for the morning'], i => {
    at = i; if (go) go(); const [h, a, b, c, d, e] = say[i];
    out.innerHTML = `<p>${h}</p><div class="${i === 1 ? 'flip' : ''}"><blockquote><b>${a}</b>${b}</blockquote><blockquote class="${i < 2 ? 'dim' : ''}"><b>${c}</b>${d}</blockquote></div><p>${e}</p>`;
  });
  f.append(row, pic, out, make('p', 'small', 'The words in the boxes are ours. They follow the passages above, and the last lines of the chapter in Socrates.'));
  go = drawn(pic, W => Math.max(170, Math.min(300, W * .34)), (W, H) => field(W, H, at === 2 ? 1 : 0, [at === 0, at === 1]));
  row.start();
}

/* What was feared at Antioch */
{
  const f = $('#fig-antioch'), pic = make('div'), cap = make('p'); cap.setAttribute('aria-live', 'polite');
  let at = 0, go = null;
  const say = ['On Athanasius’ account they feared something older. If the two are of one <i>ousia</i>, then there was first an <i>ousia</i>, and both of them come from it. That makes three.',
    'In Hilary, who repeats the opponents of the word, they feared that there is nothing to tell apart. God is single, and Father and Son are only two names for him.',
    'On the account of Basil of Caesarea they feared pieces. Bronze, he adds, is cut up into coins, and the coins are called <i>homoousioi</i> because they were once one lump.'];
  const row = tabs(['Athanasius', 'Hilary', 'Basil of Caesarea'], i => { at = i; if (go) go(); cap.innerHTML = say[i]; });
  f.append(row, pic, cap);
  const ball = (x, y, r, c, t) => `<circle cx="${x}" cy="${y}" r="${r}" fill="${c}"/>` + text(x, y + 6, t, 'text-anchor="middle" class="on"');
  go = drawn(pic, 230, (W, H) => {
    const m = W / 2, d = Math.min(130, W * .27);
    if (at === 0) return `<path d="M${m} 52L${m - d} 172M${m} 52L${m + d} 172" stroke="var(--soft)" stroke-width="3"/>` + ball(m, 52, 44, 'var(--red)', 'ousia') + ball(m - d, 176, 44, 'var(--blue)', 'Father') + ball(m + d, 176, 44, 'var(--blue)', 'Son');
    if (at === 1) return `<circle cx="${m}" cy="112" r="82" fill="var(--blue)"/>` + text(m, 98, 'Father', 'text-anchor="middle" class="on"') + `<path d="M${m - 40} 113h80" stroke="var(--bg)" stroke-dasharray="3 5"/>` + text(m, 142, 'Son', 'text-anchor="middle" class="on"');
    const br = '<defs><linearGradient id="br" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#e0a878"/><stop offset="1" stop-color="#7a4520"/></linearGradient></defs>';
    const coin = x => `<circle cx="${x}" cy="164" r="34" fill="url(#br)" stroke="#5a3214" stroke-width="2"/><circle cx="${x}" cy="164" r="27" fill="none" stroke="#5a3214"/><path d="M${x - 9} 180c0-16 2-34 12-34s10 10 8 16l4 6-5 2v10Z" fill="#5a3214" opacity=".75"/>`;
    return br + `<path d="M${m - 84} 84C${m - 96} 34 ${m - 40} 10 ${m + 6} 16S${m + 98} 40 ${m + 84} 84Z" fill="url(#br)" stroke="#5a3214"/>` + [-1, 0, 1].map(k => `<path d="M${m + k * 40} 92L${m + k * d * .8} 122" stroke="var(--soft)" stroke-width="2.5"/>` + coin(m + k * d * .8)).join('');
  });
  row.start();
}

/* The iota */
{
  const f = $('#fig-iota'), b = make('button', '', 'Put in one letter, iota'), w = make('p', 'big', 'ὁμο<span class="iota">ι</span>ούσιος'), cap = make('p', 'under'), row = make('div', 'row');
  w.lang = 'grc'; cap.setAttribute('aria-live', 'polite'); row.append(b); f.append(row, w, cap);
  const show = on => { f.classList.toggle('in', on); b.textContent = on ? 'Take the letter out' : 'Put in one letter, iota'; w.setAttribute('aria-label', on ? 'homoiousios' : 'homoousios');
    cap.innerHTML = on ? '<i>homoiousios</i>: of <b>like</b> ousia' : '<i>homoousios</i>: of the <b>same</b> ousia'; };
  b.addEventListener('click', () => show(!f.classList.contains('in'))); show(false);
}

/* Two cups, one of gold and one only gilded */
{
  const f = $('#fig-cups'), row = make('div', 'row'), b = make('button', '', 'Rub both cups clean'), pair = make('div', 'cups'), cap = make('p');
  cap.textContent = 'Both look like gold.'; cap.setAttribute('aria-live', 'polite'); row.append(b); f.append(row, cap, pair);
  const N = 480, tone = { gold: ['#fff0b4', '#dba62f', '#8a5c0e'], bronze: ['#b98a63', '#6d4426', '#33200f'] };
  function cup(g, c) {
    const [a, m, z] = tone[c], l = g.createLinearGradient(110, 0, 370, 0);
    l.addColorStop(0, m); l.addColorStop(.3, a); l.addColorStop(.62, m); l.addColorStop(1, z);
    g.fillStyle = l; g.strokeStyle = z; g.lineWidth = 3;
    g.beginPath(); g.moveTo(105, 90); g.bezierCurveTo(105, 270, 190, 290, 222, 300); g.lineTo(222, 372); g.bezierCurveTo(215, 396, 150, 398, 140, 420); g.lineTo(340, 420);
    g.bezierCurveTo(330, 398, 265, 396, 258, 372); g.lineTo(258, 300); g.bezierCurveTo(290, 290, 375, 270, 375, 90); g.closePath(); g.fill(); g.stroke();
    g.beginPath(); g.ellipse(240, 90, 135, 26, 0, 0, 7); g.fillStyle = z; g.fill(); g.stroke();
    g.beginPath(); g.ellipse(240, 336, 34, 13, 0, 0, 7); g.fillStyle = m; g.fill(); g.stroke();
  }
  const done = [false, false];
  function seen(...which) {
    for (const i of which) done[i] = true;
    cap.textContent = done[0] && done[1] ? 'The first cup is gold all through. Under the gold of the second there is another metal. We have made it bronze; Hilary does not say which.'
      : done[0] ? 'Under the gold of the first cup there is gold. Now try the second.' : 'Under the gold of the second cup there is bronze. Now try the first.';
  }
  const cups = ['gold', 'bronze'].map((under, i) => {
    const c = make('canvas'), top = make('canvas'); c.width = c.height = top.width = top.height = N;
    c.setAttribute('role', 'img'); c.setAttribute('aria-label', i ? 'The second cup' : 'The first cup');
    const g = c.getContext('2d'), t = top.getContext('2d'); cup(t, 'gold');
    const paint = () => { g.clearRect(0, 0, N, N); cup(g, under); g.drawImage(top, 0, 0); };
    let worn = 0;
    const rub = e => {
      const r = c.getBoundingClientRect(), x = (e.clientX - r.left) * N / r.width, y = (e.clientY - r.top) * N / r.height;
      t.globalCompositeOperation = 'destination-out'; t.beginPath(); t.arc(x, y, 30, 0, 7); t.fill(); paint();
      if (x > 105 && x < 375 && y > 70 && y < 420 && ++worn === 12) seen(i);
    };
    c.addEventListener('pointerdown', rub); c.addEventListener('pointermove', e => { if (e.pointerType === 'mouse' || e.buttons) rub(e); });
    paint(); pair.append(c);
    return () => { t.clearRect(0, 0, N, N); paint(); };
  });
  b.addEventListener('click', () => { cups.forEach(x => x()); seen(0, 1); });
}

/* The word through the years */
{
  const f = $('#fig-years'), pic = make('div', 'sky'), cap = make('p'); cap.setAttribute('aria-live', 'polite');
  const same = ['ὁμοούσιος', 'homoousios, of the same ousia'], alike = ['ὁμοιούσιος', 'homoiousios, of like ousia'];
  const years = [
    ['325', 0, [same], 'Nicaea. The word stands in the creed.'],
    ['350s', 0, [same, alike], 'Two words are now in use, and bishops argue about them.'],
    ['357', 1, [same, alike], 'Sirmium. Nobody is to mention ousia, nor either of these two words. The Scriptures do not have them, and the matter is beyond human understanding.'],
    ['359', 1, [same, alike], 'Seleucia. Acacius and his party throw out both words, and condemn “unlike” as well. The majority does not follow them.'],
    ['360', 0, [['ὅμοιος', 'homoios, like']], 'Constantinople. Ousia is to go, as at Sirmium, and now hypostasis as well. The Son is “like” the Father, as the Scriptures say.'],
    ['381', 0, [same], 'Constantinople again. The council stands by the creed of Nicaea. After more than twenty years our word is back.'],
    ['451', 0, [same, same], 'Chalcedon. The word is used twice of Christ in one sentence. We shall come to it.']];
  let at = 0, go = null;
  const row = tabs(years.map(y => y[0]), i => { at = i; if (go) go(); cap.textContent = years[i][3]; });
  f.append(row, pic, cap);
  go = drawn(pic, W => Math.max(210, Math.min(240, W * .3)), (W, H) => {
    const [, out, ws] = years[at], size = Math.min(ws.length > 1 ? 58 : 76, W * .14), o = out ? .5 : 1;
    return field(W, H, 0, [0, 0]) + ws.map(([w, say], i) => {
      const y = H * (ws.length > 1 ? .22 + i * .42 : .42);
      return text(W / 2, y, w, `text-anchor="middle" class="leaf" style="font-size:${size}px" opacity="${o}"`)
        + (out ? `<path d="M${W / 2 - size * 2.6} ${y - size * .22}h${size * 5.2}" stroke="#ff8f7a" stroke-width="3"/>` : '')
        + text(W / 2, y + (ws.length > 1 ? 31 : 40), say, `text-anchor="middle" style="fill:#e4e8fb;font-size:18px" opacity="${out ? .8 : 1}"`);
    }).join('');
  });
  row.start();
}
}
