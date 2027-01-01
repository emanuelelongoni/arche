{
const $ = (q, e = document) => e.querySelector(q), $$ = (q, e = document) => [...e.querySelectorAll(q)];
const KEY = 'arche-problems-prototype';
// What the reader has done here: words by field, the help opened, the paper.
let S = { words: {}, help: 0, solved: false, paper: 'idle', end: 0, fast: false, marks: {} };
try { S = { ...S, ...JSON.parse(localStorage.getItem(KEY) || '{}') }; } catch {}
const keep = () => { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch {} };

/* The four pages */
const views = ['reading', 'problem', 'moves', 'paper'];
const show = () => {
  const at = views.includes(location.hash.slice(1)) ? location.hash.slice(1) : 'reading';
  views.forEach(v => { $('#v-' + v).hidden = v !== at; const a = $(`nav a[href="#${v}"]`); v === at ? a.setAttribute('aria-current', 'page') : a.removeAttribute('aria-current'); });
  scrollTo(0, 0);
};
addEventListener('hashchange', show);

/* Words */
const fill = () => $$('textarea').forEach(t => { if (S.words[t.id]) t.value = S.words[t.id]; });
addEventListener('input', e => {
  if (e.target.matches('textarea')) { S.words[e.target.id] = e.target.value; keep(); help(); moves(); }
});

/* The problem: help opens one step at a time, once something has been tried */
const help = () => {
  const tried = (S.words.tried || '').trim().length >= 15;
  $$('.way').forEach((w, i) => {
    $('button', w).hidden = S.help > i; $('.said', w).hidden = S.help <= i;
    $('button', w).disabled = i > S.help || !(tried || S.anyway);
  });
  $('#anyway').hidden = tried || S.anyway || S.help > 0;
  $('#solution').hidden = !S.solved; $('#finish').hidden = S.solved;
};
$$('.way button').forEach((b, i) => b.onclick = () => { S.help = i + 1; keep(); help(); });
$('#anyway').onclick = () => { S.anyway = true; keep(); help(); };
$('#finish').onclick = () => { S.solved = true; keep(); help(); };

/* Squared paper */
const W = 20, H = 12, lab = $('#lab'), NS = 'http://www.w3.org/2000/svg';
const put = (n, a) => { const e = document.createElementNS(NS, n); for (const k in a) e.setAttribute(k, a[k]); lab.append(e); return e; };
for (let x = 0; x <= W; x++) put('line', { x1: x, x2: x, y1: 0, y2: H, class: 'g' });
for (let y = 0; y <= H; y++) put('line', { x1: 0, x2: W, y1: y, y2: y, class: 'g' });
const dots = []; for (let x = 0; x <= W; x++) for (let y = 0; y <= H; y++) dots.push([x, y, put('circle', { cx: x, cy: y, r: .09, class: 'p' })]);
const ring = put('circle', { class: 'c' }), mid = put('circle', { r: .22, class: 'm', tabindex: 0, role: 'application', 'aria-label': 'Centre of the circle. Move it with the arrow keys.' });
let cx = 10, cy = 6, r = 1.2;
const draw = () => {
  let n = 0;
  for (const [x, y, e] of dots) { const inside = Math.hypot(x - cx, y - cy) < r - 1e-9; e.setAttribute('class', inside ? 'in' : 'p'); e.setAttribute('r', inside ? .15 : .09); n += inside; }
  ring.setAttribute('cx', cx); ring.setAttribute('cy', cy); ring.setAttribute('r', r); mid.setAttribute('cx', cx); mid.setAttribute('cy', cy);
  $('#n').textContent = n; $('#r').value = r;
};
// The whole circle stays on the sheet, so nothing outside it goes uncounted.
const set = (x, y, s) => { r = Math.min(5, Math.max(.05, s)); cx = Math.min(W - r, Math.max(r, x)); cy = Math.min(H - r, Math.max(r, y)); draw(); };
mid.onpointerdown = e => mid.setPointerCapture(e.pointerId);
mid.onpointermove = e => { if (!mid.hasPointerCapture(e.pointerId)) return; const b = lab.getBoundingClientRect(); set((e.clientX - b.left) / b.width * (W + 1) - .5, (e.clientY - b.top) / b.height * (H + 1) - .5, r); };
mid.onkeydown = e => { const d = { ArrowLeft: [-.05, 0], ArrowRight: [.05, 0], ArrowUp: [0, -.05], ArrowDown: [0, .05] }[e.key]; if (d) { e.preventDefault(); set(+(cx + d[0]).toFixed(3), +(cy + d[1]).toFixed(3), r); } };
$('#r').oninput = e => set(cx, cy, +e.target.value);
$('#back').onclick = () => set(10, 6, r);

/* First moves */
const moves = () => $$('.move').forEach(m => { $('button', m).disabled = !$('textarea', m).value.trim(); });
$$('.move button').forEach(b => b.onclick = () => { b.hidden = true; $('.said', b.closest('.move')).hidden = false; });

/* The paper */
const MIN = +$('#v-paper').dataset.minutes;
let exact = false, beat = 0;
const left = () => Math.max(0, S.end - Date.now()) * (S.fast ? 60 : 1) / 60000;
const paper = () => {
  const s = S.paper;
  $('#p-before').hidden = s !== 'idle'; $('#p-work').hidden = s === 'idle';
  $('#clock').hidden = s !== 'on' && s !== 'late';
  $$('.late').forEach(e => e.hidden = s === 'on' || s === 'idle' || (s === 'read' && !$('textarea', e).value.trim()));
  $$('#p-work .item > textarea').forEach(t => t.readOnly = s !== 'on');
  $$('.judge').forEach(e => e.hidden = s !== 'read');
  $('#hand-in').hidden = s === 'read'; $('#p-end').hidden = s !== 'read';
  clearInterval(beat); if (s === 'on') { beat = setInterval(tick, 500); tick(); }
  if (s === 'late') $('#time').textContent = 'The time is over. You may go on, in the second field.';
  $('#exact').hidden = s !== 'on';
  result();
};
const tick = () => {
  const m = left();
  if (!m) { S.paper = 'late'; keep(); paper(); return; }
  $('#time').textContent = exact ? `${Math.floor(m)} min ${Math.floor(m % 1 * 60)} s left` : m <= 10 ? 'The last ten minutes' : `About ${Math.ceil(m / 15) * 15} minutes left`;
};
const start = fast => { S.paper = 'on'; S.fast = fast; S.end = Date.now() + MIN * 60000 / (fast ? 60 : 1); keep(); paper(); scrollTo(0, 0); };
$('#start').onclick = () => start(false); $('#quick').onclick = () => start(true);
$('#exact').onclick = () => { exact = !exact; $('#exact').textContent = exact ? 'Hide the clock' : 'Show the clock'; tick(); };
$('#hand-in').onclick = () => { S.paper = 'read'; keep(); paper(); scrollTo(0, 0); };
$('#again').onclick = () => { S.paper = 'idle'; S.marks = {}; $$('#p-work textarea').forEach(t => { t.value = ''; delete S.words[t.id]; }); keep(); paper(); scrollTo(0, 0); };
$$('.judge button').forEach(b => b.onclick = () => { S.marks[b.dataset.q] = b.textContent; keep(); result(); });
const result = () => {
  $$('.judge button').forEach(b => b.setAttribute('aria-pressed', S.marks[b.dataset.q] === b.textContent));
  const q = $$('#p-work .item'), done = q.filter(i => S.marks[i.dataset.q]);
  const say = (w, i) => q.filter(i2 => i2.dataset.part === i && S.marks[i2.dataset.q] === w).length;
  const out = $('#sum'); out.replaceChildren();
  const line = t => { const p = document.createElement('p'); p.textContent = t; out.append(p); return p; };
  if (!done.length) return line('Compare each answer with ours, and say how yours stands.');
  line(`Part one: ${say('Whole', '1')} of 4 whole. Part two: ${say('Whole', '2')} whole, and two were asked for.`);
  const links = new Map(); done.filter(i => S.marks[i.dataset.q] !== 'Whole').forEach(i => $$('.to a', i).forEach(a => links.set(a.href, a.textContent)));
  if (links.size) { line('Worth another visit before the next paper:'); const ul = document.createElement('ul'); links.forEach((t, h) => { const li = document.createElement('li'), a = document.createElement('a'); a.href = h; a.textContent = t; li.append(a); ul.append(li); }); out.append(ul); }
};

const boot = d => { if (d && d.words) S = d; fill(); help(); moves(); draw(); paper(); show(); };
window.claude?.hot?.snapshot(() => S);
window.claude?.hot?.ready ? window.claude.hot.ready(boot) : boot(window.claude?.hot?.data);
}
