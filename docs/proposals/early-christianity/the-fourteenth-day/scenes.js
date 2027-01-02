{
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
/* t is our own markup, never what a reader typed: that goes through textContent. */
const make = (tag, cls, t) => { const e = document.createElement(tag); if (cls) e.className = cls; if (t !== undefined) e.innerHTML = t; return e; };
const store = {
  get(k) { try { return localStorage.getItem('fourteenth-day.' + k) || ''; } catch { return ''; } },
  set(k, v) { try { localStorage.setItem('fourteenth-day.' + k, v); } catch {} },
};
const DAYS = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'];
const say = d => d <= 31 ? d + ' March' : d <= 61 ? (d - 31) + ' April' : (d - 61) + ' May';
const wedges = STONE;

/* The reckoning of Alexandria. Days are counted from 0 March, old calendar. */
const M14 = [36, 25, 44, 33, 22, 41, 30, 49, 38, 27, 46, 35, 24, 43, 32, 21, 40, 29, 48];
const easter = y => { const p = M14[y % 19]; return [p, p + 7 - (365 * y + Math.floor(y / 4) + p) % 7]; };
const shift = y => Math.floor(y / 100) - Math.floor(y / 400) - 2;   // old calendar to ours, March to December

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
  const then = box.dataset.then && make('p', 'then'), b = then && make('button', '', 'Compare');
  if (then) {
    then.textContent = box.dataset.then; then.hidden = true; box.append(b, then);
    b.addEventListener('click', () => { then.hidden = false; b.remove(); });
  }
  area.addEventListener('input', () => { store.set(box.dataset.key, area.value); echo(); });
}
function echo() {
  const box = $('.echo'), v = ($('#write-guess').value || '').trim();
  box.replaceChildren();
  if (!v) { box.hidden = true; return; }
  box.hidden = false;
  const q = make('blockquote'); q.textContent = v;
  box.append(make('p', '', 'At the beginning you wrote:'), q);
}
echo();

for (const c of $$('.choice')) for (const b of $$('button', c)) {
  b.setAttribute('aria-pressed', 'false');
  b.addEventListener('click', () => {
    for (const o of $$('button', c)) o.setAttribute('aria-pressed', String(o === b));
    $('.say', c).textContent = b.dataset.say;
  });
}

/* The stone. The ring's centre and radii were measured on the photograph. */
const photo = $('#stone-img'), CX = 617 / 1300, CY = 667 / 1296, IN = 130 / 1952, OUT = 1040 / 1952, STEP = 2 * Math.PI / 19;
function unroll(canvas, i, w, h) {
  const nw = photo.naturalWidth, nh = photo.naturalHeight;
  const src = document.createElement('canvas'); src.width = nw; src.height = nh;
  const sx = src.getContext('2d', { willReadFrequently: true }); sx.drawImage(photo, 0, 0);
  const from = sx.getImageData(0, 0, nw, nh).data, g = canvas.getContext('2d');
  canvas.width = w; canvas.height = h;
  const out = g.createImageData(w, h);
  for (let y = 0; y < h; y++) {
    const r = (OUT + (IN - OUT) * y / h) * nw;
    for (let x = 0; x < w; x++) {
      const a = (i + (x / w - .5) * 1.12) * STEP, px = CX * nw + r * Math.sin(a), py = CY * nh - r * Math.cos(a), o = 4 * (y * w + x);
      const x0 = Math.floor(px), y0 = Math.floor(py), fx = px - x0, fy = py - y0;
      if (x0 < 0 || y0 < 0 || x0 > nw - 2 || y0 > nh - 2) { out.data[o] = out.data[o + 1] = out.data[o + 2] = 150; out.data[o + 3] = 255; continue; }
      const k = 4 * (y0 * nw + x0);
      for (let c = 0; c < 3; c++) out.data[o + c] = (from[k + c] * (1 - fx) + from[k + 4 + c] * fx) * (1 - fy)
        + (from[k + 4 * nw + c] * (1 - fx) + from[k + 4 * nw + 4 + c] * fx) * fy;
      out.data[o + 3] = 255;
    }
  }
  g.putImageData(out, 0, 0);
}
const VALUE = { I: 1, V: 5, X: 10, G: 6 }, roman = s => [...s].reduce((n, c) => n + VALUE[c], 0);
const cut = s => s.replace(/G/g, 'Ç');
function carvedDay(t) {
  const m = t.match(/^(PD|PR|[IVXG]+)?\s*(K|ID|N)[LON]*\s*(AP|M)/);
  if (!m) return null;
  const n = !m[1] ? 1 : m[1][0] === 'P' ? 2 : roman(m[1]);
  return (m[3] === 'AP' ? 31 : 61) + { K: 1, ID: 13, N: 5 }[m[2]] + 1 - n;
}
function plainLine(t, moon) {
  const c = t.replace(/\?/g, ''), d = moon ? (c.match(/[IVXG]+$/) || [''])[0].replace(/^LV?/, '') : carvedDay(c);
  if (d === null || d === '') return 'damaged';
  return (moon ? 'moon ' + roman(d) : say(d)) + (t.includes('?') ? ' (hard to read)' : '');
}
{
  const box = $('#stonebox'), left = make('div'), pic = make('div', 'pic'), right = make('div');
  const img = new Image(); img.src = photo.src; img.alt = 'The marble calendar of Ravenna. The buttons beneath choose a wedge.';
  const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
  svg.setAttribute('viewBox', '0 0 1500 1495'); svg.setAttribute('aria-hidden', 'true');
  const row = make('div', 'row'), head = make('p', 'which'), canvas = make('canvas'), table = make('table', 'carved');
  row.innerHTML = '<button aria-label="Previous wedge">←</button><button aria-label="Next wedge">→</button>';
  head.setAttribute('aria-live', 'polite'); canvas.setAttribute('role', 'img');
  pic.append(img, svg); left.append(row, pic); row.append(head); right.append(canvas, table); box.append(left, right);
  let at = 0;
  const pt = (r, a) => `${CX * 1500 + r * 1500 * Math.sin(a)} ${CY * 1495 - r * 1500 * Math.cos(a)}`;
  const show = i => {
    at = (i + 19) % 19; const w = wedges[at], a = (at - .5) * STEP, b = (at + .5) * STEP, R = OUT * 1500, q = IN * 1500;
    svg.innerHTML = `<path d="M${pt(IN, a)}L${pt(OUT, a)}A${R} ${R} 0 0 1 ${pt(OUT, b)}L${pt(IN, b)}A${q} ${q} 0 0 0 ${pt(IN, a)}Z" fill="#f0c453" fill-opacity=".2" stroke="#122253" stroke-width="9"/>`;
    head.textContent = `Wedge ${at + 1} of 19`;
    canvas.setAttribute('aria-label', `Wedge ${at + 1} of the stone, straightened out`);
    if (photo.complete && photo.naturalWidth) unroll(canvas, at, 380, 620);
    const p = w.moon14.replace(/\?/g, '');
    table.innerHTML = `<tr><td>LV XIIII ${cut(w.moon14)}</td><td>moon 14: ${carvedDay(p) ? plainLine(w.moon14) : 'damaged'}</td></tr>`
      + [1, 2, 3, 4, 5].map(k => `<tr><td>PAS ${cut(w['pas' + k])} ${cut(w['lu' + k])}</td><td>${532 + at + 19 * (k - 1)}: Pascha ${plainLine(w['pas' + k])}, ${plainLine(w['lu' + k], true)}</td></tr>`).join('');
  };
  const [prev, next] = $$('button', row);
  prev.addEventListener('click', () => show(at - 1)); next.addEventListener('click', () => show(at + 1));
  pic.addEventListener('click', e => {
    const r = pic.getBoundingClientRect(), x = (e.clientX - r.left) / r.width - CX, y = CY - (e.clientY - r.top) / r.height;
    show(Math.round(((Math.atan2(x, y) + 2 * Math.PI) % (2 * Math.PI)) / STEP));
  });
  left.append(make('p', 'small', 'LV is <i>luna</i>, the moon. PAS is <i>Pascha</i>. NO, ID and K are the Nones, the Ides and the Kalends, the first day of a month. AP is April, MAI is May, and PD is the day before. Ç is the stone\'s sign for six, so XÇ is sixteen. The table leaves out the outermost line, the number of the wedge after AN, the words CY II to CY V, which count the rounds of nineteen years, and the letters nearest the cross.'));
  const start = () => { show(0); slip(); };
  if (photo.complete && photo.naturalWidth) setTimeout(start); else { show(0); photo.addEventListener('load', start); }
}

/* Drawing: each picture is redrawn at the width it really has, so its letters keep their size. */
const text = (x, y, s, o = '') => `<text x="${x}" y="${y}" ${o}>${s}</text>`;
function drawn(host, height, draw) {
  const s = document.createElementNS('http://www.w3.org/2000/svg', 'svg'); host.append(s);
  let W = 0;
  const go = () => { W = host.clientWidth - parseFloat(getComputedStyle(host).paddingLeft) * 2; const h = typeof height === 'function' ? height(W) : height;
    s.setAttribute('viewBox', `0 0 ${W} ${h}`); s.innerHTML = draw(W, h); };
  addEventListener('resize', go); go();
  return { svg: s, go };
}
function moon(x, y, r, day) {   // lit part of the moon on a day of its month, seen from the northern hemisphere
  const f = Math.min(day / 29.53, 1), k = Math.cos(2 * Math.PI * f), wax = f < .5;
  return `<circle cx="${x}" cy="${y}" r="${r}" fill="#25345f"/><path d="M${x} ${y - r}A${r} ${r} 0 0 ${wax ? 1 : 0} ${x} ${y + r}A${Math.abs(k) * r} ${r} 0 0 ${(k > 0) === wax ? 0 : 1} ${x} ${y - r}Z" fill="#f3e6b8"/><circle cx="${x}" cy="${y}" r="${r}" fill="none" stroke="#25345f"/>`;
}

/* One month, two answers */
{
  const f = $('#fig-week'), row = make('div', 'row', '<span>This year the fourteenth falls on a</span>'), cap = make('p');
  let d = 2;
  DAYS.forEach((n, i) => { const b = make('button', '', n); b.addEventListener('click', () => { d = i; up(); }); row.append(b); });
  f.append(row); cap.setAttribute('aria-live', 'polite');
  const fig = drawn(f, 176, W => {
    const c = W / 9, sun = 14 + (7 - d || 7), r = Math.min(c * .34, 22);
    let o = `<rect x="${c}" y="0" width="${c}" height="116" fill="var(--gold)" fill-opacity=".3"/><rect x="${(sun - 13) * c}" y="0" width="${c}" height="116" fill="var(--blue)" fill-opacity=".25"/>`;
    for (let k = 0; k < 9; k++) {
      const n = 13 + k, x = (k + .5) * c;
      o += moon(x, 34, r, n) + text(x, 82, n, 'text-anchor="middle" font-size="19"') + text(x, 105, DAYS[(d + n - 14 + 7) % 7].slice(0, W < 500 ? 2 : 3), 'text-anchor="middle" font-size="16"');
    }
    const end = sun === 21, sx = end ? 9 * c : (sun - 12.5) * c;
    o += text(c * 1.5, 140, 'Asia', 'text-anchor="middle" font-size="18" style="fill:var(--gold)"') + text(sx, sun === 15 ? 164 : 140, 'the others', `text-anchor="${end ? 'end' : 'middle'}" font-size="18" style="fill:var(--blue)"`);
    return o;
  });
  const up = () => {
    $$('button', row).forEach((b, i) => b.setAttribute('aria-pressed', String(i === d))); fig.go();
    const gap = 7 - d || 7;
    cap.innerHTML = (d === 0 ? 'The fourteenth is itself a Sunday. By the rule of the stone, the Sunday churches wait for the next one, seven days later.'
      : `Asia ends its fast on ${DAYS[d]}. The others end theirs on Sunday, ${gap === 1 ? 'one day' : gap + ' days'} later. How long each had fasted before that is another question.`)
      + ' <span class="small">Eusebius does not say how the others chose their Sunday. The picture uses the later rule of the stone, the first Sunday after the fourteenth.</span>';
  };
  f.append(cap); up();
}

/* The same Friday with two numbers */
{
  const f = $('#fig-passion'), row = make('div', 'row', '<button>as Mark tells it</button><button>as John tells it</button>'), cap = make('p');
  let john = 0; f.append(row); cap.setAttribute('aria-live', 'polite');
  const fig = drawn(f, 250, W => {
    const u = W / 72, small = W < 520, fs = small ? 14 : 17, at = h => h * u;   // hours from noon on Thursday
    let o = '';
    ['Thu', 'Fri', 'Sat', 'Sun'].forEach((n, i) => {
      const night = at(6 + 24 * i);
      if (i < 3) o += `<rect x="${night}" y="26" width="${12 * u}" height="94" fill="#1d2c5c" fill-opacity=".8"/>`;
      const a = i ? at(24 * i - 6) : 0, b = Math.min(W, at(24 * i + 6));
      o += `<rect x="${a}" y="26" width="${b - a}" height="94" fill="#f0c453" fill-opacity=".22"/>` + text((a + b) / 2, 18, small ? n : ['Thursday', 'Friday', 'Saturday', 'Sunday'][i], `text-anchor="middle" font-size="${fs}"`);
    });
    const mark = (h, y, s, light) => `<circle cx="${at(h)}" cy="${y - 5}" r="6" fill="${light ? '#fff' : 'var(--ink)'}"/>` + text(at(h) + 10, y, s, `font-size="${fs}" ${light ? 'style="fill:#fff"' : ''}`);
    o += mark(8, 62, 'supper', 1) + `<circle cx="${at(27)}" cy="93" r="6" fill="var(--ink)"/>` + text(at(27) - 10, 98, 'death', `text-anchor="end" font-size="${fs}"`) + text(W, 62, 'tomb', `text-anchor="end" font-size="${fs}"`) + text(W, 62 + fs + 2, 'empty', `text-anchor="end" font-size="${fs}"`);
    const s = john ? 6 : -18;
    for (let k = 0; k < 4; k++) {
      const a = Math.max(0, at(s + 24 * k)), b = Math.min(W, at(s + 24 * (k + 1)));
      if (b - a < 2) continue;
      o += `<rect x="${a + 1}" y="132" width="${b - a - 2}" height="46" fill="${k ? 'var(--card)' : 'var(--gold)'}" stroke="var(--line)"/>` + (b - a > 26 ? text((a + b) / 2, 162, 14 + k, `text-anchor="middle" font-size="22" ${k ? '' : 'style="fill:var(--bg)"'}`) : '');
    }
    const L = at(s + 21), E = at(s + 26);
    o += `<path d="M${L} 180V196M${E} 180V${small ? 218 : 196}" stroke="var(--ink)"/>` + text(L, 212, 'lambs killed', `text-anchor="${john && !small ? 'end' : john ? 'end' : 'start'}" font-size="${fs}"`) + text(E, small || !john ? 236 : 212, 'lambs eaten', `text-anchor="start" font-size="${fs}"`);
    return o;
  });
  f.append(cap);
  const bs = $$('button', row), up = () => {
    bs.forEach((b, i) => b.setAttribute('aria-pressed', String(i === john))); fig.go();
    cap.textContent = john ? 'The fourteenth runs from Thursday\'s sunset to Friday\'s. The supper comes a day before the lambs are eaten, and Jesus dies on the day when they are killed. The hour of his death is taken from Mark, since John gives none.'
      : 'The fourteenth ends at sunset on Thursday. The lambs are killed that afternoon, the supper is the Passover meal, and Jesus dies on the fifteenth.';
  };
  bs.forEach((b, i) => b.addEventListener('click', () => { john = i; up(); })); up();
}

/* The two lists of Verona. Days of March; COPY is what the manuscript has, JEWS what Schwartz restores. */
{
  const JEWS = [11, 30, 19, 8, 27, 16, 5, 24, 13, 2, 21, 10, 29, 18, 7, 26], COPY = [11, 30, 19, 18, 23, 16, 5, 24, 16, 2, 21, 10, 25, 19, 5, 36];
  const f = $('#fig-verona'), lead = make('p'), row = make('div', 'row'), cap = make('p'), more = make('div', 'row');
  more.style.marginTop = '14px'; row.style.marginTop = '14px';
  let n = 1, chr = false, full = false;
  lead.innerHTML = 'Each square is a date of the first list, as the scribe of Verona copied it. The dates are linked by a rule: from one year to the next, go eleven days back; if that falls before 1 March, go nineteen forward instead. Start in 328, on 11 March, and follow the rule.';
  row.innerHTML = '<button>eleven days back</button><button>nineteen days forward</button><button>follow it to the end</button>';
  more.innerHTML = '<button aria-pressed="false">show the Christian dates</button><button aria-pressed="false">show the full moons</button>';
  cap.setAttribute('aria-live', 'polite'); f.append(lead, row, more, cap);
  const H = 400, y = d => 24 + (d - 1) * 6.2;
  const fig = drawn(f, H, W => {
    const L = 58, c = (W - L - 6) / 16, x = i => L + (i + .5) * c; let o = '';
    for (const d of [1, 11, 21, 31, 41, 51]) o += `<path d="M${L} ${y(d)}H${W}" stroke="${d === 21 ? 'var(--blue)' : 'var(--line)'}" stroke-width="${d === 21 ? 2 : 1}"/>` + text(L - 8, y(d) + 5, d <= 31 ? d + ' Mar' : (d - 31) + ' Apr', 'text-anchor="end" font-size="15"');
    for (let i = 0; i < 16; i++) {
      if (i % (W < 500 ? 5 : 2) === 0) o += text(x(i), H - 8, 328 + i, 'text-anchor="middle" font-size="15"');
      const bad = i < n && COPY[i] !== JEWS[i];
      o += `<rect x="${x(i) - 5}" y="${y(COPY[i]) - 5}" width="10" height="10" fill="${bad ? 'var(--bg)' : 'var(--soft)'}" stroke="${bad ? '#c23b22' : 'var(--soft)'}" stroke-width="2"/>`;
      if (i < n) {
        if (i) o += `<path d="M${x(i - 1)} ${y(JEWS[i - 1])}L${x(i)} ${y(JEWS[i])}" stroke="var(--gold)" stroke-width="1.5"/>`;
        o += `<circle cx="${x(i)}" cy="${y(JEWS[i])}" r="6.5" fill="var(--gold)"/>`;
      }
      if (chr) { const e = JEWS[i] < 21 ? JEWS[i] + 30 : JEWS[i]; if (e !== JEWS[i]) o += `<path d="M${x(i)} ${y(JEWS[i]) + 8}V${y(e) - 9}" stroke="var(--blue)" stroke-dasharray="3 4"/>`; o += `<circle cx="${x(i)}" cy="${y(e)}" r="9" fill="none" stroke="var(--blue)" stroke-width="2.5"/>`; }
      if (full) o += moon(x(i), y(FULL[i]), Math.min(5, c / 3), 14.77);
    }
    return o;
  });
  const tell = t => { cap.textContent = t; }, [back, fwd, all] = $$('button', row), [bc, bm] = $$('button', more);
  const end = () => { if (n === 16) { back.disabled = fwd.disabled = all.disabled = true; row.hidden = true; more.hidden = false; } };
  const step = k => {
    const want = JEWS[n] - JEWS[n - 1];
    if (k !== want) { tell(k < 0 ? `Eleven days back from ${JEWS[n - 1]} March would be before 1 March. Go forward here.` : `Eleven days back from ${JEWS[n - 1]} March is still in March, so the rule goes back here.`); return; }
    n++; fig.go(); const i = n - 1;
    tell(`${328 + i}: ${JEWS[i]} March. ` + (COPY[i] === JEWS[i] ? 'The copy agrees.' : `The copy has ${COPY[i]} March. If the rule holds, the scribe miscopied a numeral, and Schwartz corrects it.`)); end();
  };
  back.addEventListener('click', () => step(-11)); fwd.addEventListener('click', () => step(19));
  all.addEventListener('click', () => { n = 16; fig.go(); tell('Nine of the sixteen dates in the copy keep the rule. The seven hollow squares do not. The gold dots are the dates that Schwartz restores.'); end(); });
  bc.addEventListener('click', () => { chr = !chr; bc.setAttribute('aria-pressed', chr); fig.go(); tell(chr ? 'Blue rings are the second list, “by what number we Christians keep it”, as Schwartz corrects it. The copy has slips here too. The blue line is 21 March.' : ''); });
  bm.addEventListener('click', () => { full = !full; bm.setAttribute('aria-pressed', full); fig.go(); tell(full ? 'The small moons are full moons over Antioch, as we calculated them.' : ''); });
  more.hidden = true; tell('Gold marks where you are. Dates near the top are early, dates near the bottom late.');
}

/* The ring of nineteen */
{
  const f = $('#fig-ring'), row = make('div', 'row', '<label for="year">Year</label><input id="year" type="number" min="532" max="2399" value="532"><button>one year on</button>'), cap = make('p');
  f.append(row); cap.setAttribute('aria-live', 'polite');
  const inp = $('input', row); let y = 532;
  const fig = drawn(f, W => Math.min(W, 520), (W, H) => {
    const cx = W / 2, cy = H / 2, R = H / 2 - 40, at = y % 19, rad = d => R * (.42 + .5 * (d - 21) / 28), p = (r, i) => [cx + r * Math.sin(i * STEP), cy - r * Math.cos(i * STEP)]; let o = '';
    for (const d of [21, 49]) o += `<circle cx="${cx}" cy="${cy}" r="${rad(d)}" fill="none" stroke="var(--line)"/>`;
    for (let i = 0; i < 19; i++) {
      const a = p(rad(M14[i]), i), b = p(rad(M14[(i + 1) % 19]), i + 1), last = i === 18;
      o += `<path d="M${a}L${b}" stroke="${last ? 'var(--blue)' : 'var(--gold)'}" stroke-width="${last ? 4 : 1.5}"/>`;
    }
    for (let i = 0; i < 19; i++) {
      const a = p(rad(M14[i]), i), t = p(R + 20, i), on = i === at;
      o += `<circle cx="${a[0]}" cy="${a[1]}" r="${on ? 11 : 6}" fill="var(--${on ? 'blue' : 'gold'})"/>` + text(t[0], t[1] + 5, M14[i] <= 31 ? M14[i] + ' Mar' : M14[i] - 31 + ' Apr', `text-anchor="middle" font-size="${on ? 17 : 14}" ${on ? 'style="fill:var(--blue);font-weight:600"' : ''}`);
    }
    return o + text(cx, cy + 7, y, 'text-anchor="middle" font-size="26"');
  });
  f.append(cap);
  const up = () => {
    fig.go(); const [p, e] = easter(y), s = shift(y), wd = DAYS[(7 - (e - p)) % 7];
    cap.innerHTML = `The year ${y} has place ${y % 19 + 1} on the ring. The fourteenth is ${say(p)}, a ${wd}. Easter is the Sunday after it, ${say(e)}, moon ${14 + e - p}.`
      + (y > 1582 ? ` These are dates of the old calendar, the Julian. In today's calendar this Easter is ${say(e + s)}.` : '')
      + ' <span class="small">The further out a dot lies, the later the date. Each gold step goes eleven days back or nineteen forward. The one blue step goes twelve back, and closes the ring.</span>';
  };
  inp.addEventListener('input', () => { const v = Math.round(+inp.value); if (v >= 532 && v <= 2399) { y = v; up(); } else cap.textContent = 'Type a year from 532 to 2399.'; });
  $('button', row).addEventListener('click', () => { y = y >= 2399 ? 532 : y + 1; inp.value = y; up(); }); up();
}

/* The wrong line in wedge twelve */
function slip() {
  const f = $('#fig-slip'); if (f.childElementCount) return;
  const g = make('div', 'slip'), c = make('canvas'), r = make('div'), cap = make('p'), w = wedges[11];
  c.setAttribute('role', 'img'); c.setAttribute('aria-label', 'Wedge twelve of the stone, straightened out');
  cap.setAttribute('aria-live', 'polite'); r.append(make('p', '', 'One of the five lines cannot be right. Which one?')); g.append(c, r); f.append(g); unroll(c, 11, 380, 620);
  for (let k = 1; k < 6; k++) {
    const d = carvedDay(w['pas' + k]), l = roman((w['lu' + k].replace(/\?/g, '').match(/[IVXG]+$/) || [''])[0].replace(/^LV?/, ''));
    const b = make('button', '', `<span class="cut">PAS ${cut(w['pas' + k])} ${cut(w['lu' + k])}</span><span>${say(d)}, moon ${l}</span>`); b.setAttribute('aria-pressed', 'false');
    b.addEventListener('click', () => {
      $$('button', r).forEach(o => o.setAttribute('aria-pressed', String(o === b)));
      const need = 14 + d - 35;
      cap.textContent = `From 4 April to ${say(d)} is ${d - 35 === 1 ? 'one day' : d - 35 + ' days'}, and 14 + ${d - 35} = ${need}. ` + (need === l ? 'This line is right.' : `The stone says ${l}. The carver cut one stroke too many. The year is ${532 + 11 + 19 * (k - 1)}.`);
    });
    r.append(b);
  }
  r.append(cap);
}
}
