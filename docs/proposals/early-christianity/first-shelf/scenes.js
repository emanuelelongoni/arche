/* The pictures that answer. Each takes its place holder and fills it. */
const SCENES = {};
const caption = t => make('p', 'caption', t);
const text = (x, y, t, cls = '', more = {}) => { const e = svg('text', { x, y, class: cls, ...more }); e.textContent = t; return e; };

/* ---- Hypostasis ---- */
SCENES.jar = root => {
  const L = [
    ['mud, dregs', '#6b4a2b', 'Aristotle’s school watched what settles: at the bottom of liquids, in the body, in urine. In the passage below, the dictionary says, it is the urine itself. The verb behind the word means “to stand under”.', 'hyp-urine'],
    ['something to stand on', '#94683a', 'The foundation of a temple. Firm ground under the feet. When the singer of the Psalm sinks, this is what he does not have.', 'hyp-psalm'],
    ['courage, a promise', '#b98324', 'Soldiers who do not give way have it. In papyri of the third century BC it can be an undertaking that somebody gives. A person, too, can stand firm.', 'heb-3'],
    ['what is really there', '#2c7a69', 'On one side is how a thing looks, and on the other what there is to it. Later, among philosophers and bishops, it is a thing that exists, or what makes it what it is.', 'hyp-dream'],
  ];
  const box = make('div', 'jar'), s = svg('svg', { viewBox: '0 0 300 380', role: 'img', 'aria-label': 'A clay jar cut open. River water clears and four layers settle in it.' });
  const inner = 'M98 60 C96 96 52 120 46 190 C42 262 76 330 112 346 L188 346 C224 330 258 262 254 190 C248 120 204 96 202 60 Z';
  s.append(svg('defs', {}, svg('clipPath', { id: 'jarclip' }, svg('path', { d: inner }))));
  const water = svg('g', { 'clip-path': 'url(#jarclip)' });
  water.append(svg('rect', { x: 0, y: 78, width: 300, height: 280, class: 'water' }));
  const bands = [[310, 40], [268, 42], [224, 44], [178, 46]].map(([y, h], i) => {
    const g = svg('g', { class: 'band' });
    let top = `M0 ${y}`; for (let x = 0; x <= 300; x += 30) top += ` Q${x + 15} ${y + (x / 30 % 2 ? 5 : -5)} ${x + 30} ${y}`;
    g.append(svg('path', { d: top + ` L330 ${y + h + 8} L0 ${y + h + 8} Z`, fill: L[i][1] }));
    water.prepend(g); return g;
  });
  bands.slice().reverse().forEach(b => water.append(b));
  const grit = svg('g', { class: 'grit' });
  for (let i = 0; i < 90; i++) { const c = svg('circle', { cx: 50 + (i * 73) % 200, cy: 90 + (i * 47) % 200, r: 1.2 + i % 3 * .7 }); c.style.setProperty('--d', (i % 9) * .12 + 's'); grit.append(c); }
  water.append(grit); s.append(water);
  s.append(svg('path', { d: inner, class: 'clay' }), svg('path', { d: 'M88 60 L212 60 L208 44 L92 44 Z', class: 'lip' }),
    svg('path', { d: 'M94 66 C40 60 34 126 58 140', class: 'handle' }), svg('path', { d: 'M206 66 C260 60 266 126 242 140', class: 'handle' }));
  const out = live('panel'), row = make('div', 'row layers');
  const order = [3, 2, 1, 0], bs = [];
  order.forEach(i => { const b = button(L[i][0], () => pick(i)); b.style.setProperty('--c', L[i][1]); row.append(b); bs[i] = b; });
  function pick(i) {
    settle(); bs.forEach((b, k) => b.setAttribute('aria-pressed', String(k === i)));
    bands.forEach((b, k) => b.classList.toggle('on', k === i));
    out.replaceChildren(make('h3', '', L[i][0]), make('p', '', L[i][2]), quoted(L[i][3]));
  }
  const settle = () => { box.classList.add('settled'); wait.remove(); row.hidden = false; };
  const wait = button('Let it stand overnight', () => { settle(); out.replaceChildren(make('p', '', 'Four layers. Choose one, from the bottom up or from the top down.')); bs[0].focus({ preventScroll: true }); }, 'go');
  bands.forEach((b, i) => b.addEventListener('click', () => pick(i)));
  row.hidden = true; box.append(s, wait, row, out); root.append(box, caption('The meanings are from the dictionary of Liddell, Scott and Jones. That one could lie above another like mud and clear water is our picture, and not the dictionary’s.'));
};
SCENES.dictionaries = root => {
  const D = ['a real one, who exists', 'essence, what a thing is'], Q = ['There are three <i>hypostaseis</i> in God.', 'There is one <i>hypostasis</i> in God.'];
  const H = [['Father, Son and Spirit are real, and not three names for one.', 'There are three kinds of being in God. So there are three gods.'],
    ['Only one of them really exists. The others are names he goes by.', 'There is one Godhead. The Son is of the same being as the Father.']];
  let say = 0, own = 0, his = 1;
  const s = svg('svg', { viewBox: '0 0 640 210', 'aria-hidden': 'true', class: 'talk' });
  const head = (x, f, c) => svg('g', { transform: `translate(${x} 0) scale(${f} 1)` }, svg('path', { d: 'M0 206 C2 168 26 158 38 152 L38 138 C18 128 12 100 22 78 C34 52 76 50 88 76 C92 88 90 94 96 106 L104 118 L95 122 L95 134 C95 144 80 146 72 144 L72 154 C92 160 112 172 114 206 Z', fill: c }), svg('path', { d: 'M20 92 C10 40 82 24 92 76 C70 66 50 84 44 108 C36 112 28 106 20 92Z', fill: '#18282c', opacity: .8 }));
  s.append(head(60, 1, '#1f4e8c'), head(580, -1, '#c23a22'));
  for (let i = 0; i < 4; i++) s.append(svg('path', { d: `M${200 + i * 60} ${120 - i % 2 * 8} q30 -18 60 0`, class: 'wave' }));
  const out = live('heard');
  const a = tabs(Q, i => { say = i; show(); }), b = tabs(D, i => { own = i; show(); }), c = tabs(D, i => { his = i; show(); }, 1);
  function show() {
    out.replaceChildren(make('p', 'says', '<b>The speaker means:</b> ' + H[say][own]), make('p', 'hears', '<b>The listener hears:</b> ' + H[say][his]),
      make('p', '', own === his ? 'They use the word alike. If they still quarrel, it is about God.' : 'The same words, and two different sentences. Each may believe what the other believes.'));
  }
  const col = (t, r) => { const e = make('div'); e.append(make('p', 'count', t), r); return e; }, g = make('div', 'three');
  g.append(col('The speaker takes the word for', b), col('He says', a), col('The listener takes it for', c));
  root.append(s, g, out, caption('The sentences are ours, after the letter of 362 and the letters of Jerome.'));
  say = 0; a.start(); b.start(); c.start();
};

/* ---- Papyrus 52 ---- */
/* Letters in square brackets can be seen on the papyrus. The rest is put in from other copies. */
const FRONT = ['[ΟΙΙΟΥΔΑΙ]ΟΙ[ΗΜΕ]ΙΝΟΥΚΕΞΕΣΤΙΝΑΠΟΚΤΕΙΝΑΙ', '[ΟΥΔΕΝΑΙΝΑΟΛ]ΟΓΟΣΤΟΥΙΗΣΟΥΠΛΗΡΩΘΗΟΝΕΙ', '[ΠΕΝΣΗΜΑΙΝΩ]ΝΠΟΙΩΘΑΝΑΤΩΗΜΕΛΛΕΝΑΠΟ', '[ΘΝΗΣΚΕΙΝΙΣ]ΗΛΘΕΝΟΥΝΠΑΛΙΝΕΙΣΤΟΠΡΑΙΤΩ', '[ΡΙΟΝΟΠ]ΙΛΑΤΟΣΚΑΙΕΦΩΝΗΣΕΝΤΟΝΙΗΣΟΥΝ', '[ΚΑΙΕΙΠ]ΕΝΑΥΤΩΣΥΕΙΟΒΑΣΙΛΕΥΣΤΩΝΙΟΥ', 'Δ[ΑΙΩ]Ν'];
const BACK = ['ΒΑΣΙΛΕΥΣΕΙΜΙΕΓΩΕΙΣΤΟ[ΥΤΟΓ]Ε[ΓΕΝΝΗΜΑΙ]', 'ΚΑΙΕΛΗΛΥΘΑΕΙΣΤΟΝΚΟ[ΣΜΟΝΙΝΑΜΑΡΤΥ]', 'ΡΗΣΩΤΗΑΛΗΘΕΙΑΠΑΣΟΩΝ[ΕΚΤΗΣΑΛΗΘΕ]Ι', 'ΑΣΑΚΟΥΕΙΜΟΥΤΗΣΦΩΝΗΣ[ΛΕΓΕΙΑΥΤΩ]', 'ΟΠΙΛΑΤΟΣΤΙΕΣΤΙΝΑΛΗΘΕΙΑΚ[ΑΙΤΟΥΤΟ]', 'ΕΙΠΩΝΠΑΛΙΝΕΞΗΛΘΕΝΠΡΟΣ[ΤΟΥΣΙ]ΟΥ', 'ΔΑΙΟΥΣΚΑΙΛΕΓΕΙΑΥΤΟΙΣΕΓΩΟΥΔ[ΕΜΙ]ΑΝ'];
/* Iota is narrow. */
const wide = c => c === 'Ι' ? .55 : 1.09;
const letters = l => { const out = []; let on = false; for (const c of l) if (c === '[') on = true; else if (c === ']') on = false; else out.push([c === 'Σ' ? 'Ϲ' : c, on]); return out; };
SCENES.scrap = root => {
  let side = 0, all = false, whole = false;
  const s = svg('svg', { role: 'img', class: 'papyrus' });
  const W = 630, H = 600, X = 62, Y = 66, w = 14.4, h = 27;
  function draw() {
    const rows = (side ? BACK : FRONT).map(letters), right = side === 1;
    s.replaceChildren();
    s.setAttribute('viewBox', whole ? `0 0 ${W} ${H}` : right ? '262 16 366 250' : '20 16 366 250');
    s.setAttribute('aria-label', (right ? 'The back' : 'The front') + ' of the scrap, drawn. The letters that survive are dark.' + (all ? ' The lost letters are pale.' : ''));
    if (whole) s.append(svg('rect', { x: 3, y: 3, width: W - 6, height: H - 6, class: 'sheet' }));
    const R = W - 34, span = (r, i) => r.slice(0, i).reduce((s, [c]) => s + wide(c) * w, 0);
    const at = (r, i) => span(r, i) + wide(r[i][0]) * w / 2 + (right ? R - span(r, r.length) - [2, 0, 4, 12, 0, 6, 4][rows.indexOf(r)] : X - 6);
    /* the outline of the scrap, the same on both sides, mirrored */
    const edge = [[24, 18], [150, 20], [214, 30], [262, 40], [270, 62], [262, 84], [236, 96], [222, 112], [226, 134], [206, 146], [214, 164], [168, 172], [150, 186], [162, 204], [148, 224], [138, 240], [112, 250], [98, 262], [84, 254], [62, 258], [50, 244], [40, 214], [44, 160], [34, 110], [36, 60]].map(([x, y]) => [right ? W - x : x, y]);
    const shape = 'M' + edge.map(p => p.join(' ')).join(' L') + ' Z';
    s.append(svg('path', { d: shape, class: 'fragment' }));
    const id = 'f' + side + (whole ? 1 : 0); s.append(svg('clipPath', { id }, svg('path', { d: shape })));
    const fibre = svg('g', { 'clip-path': `url(#${id})`, class: 'fibre' });
    for (let i = 0; i < 90; i++) fibre.append(right ? svg('path', { d: `M${W - 280 + i * 3.2} 10 v260` }) : svg('path', { d: `M10 ${14 + i * 2.9} h290` }));
    s.append(fibre);
    if (whole) for (let i = 7; i < 18; i++) s.append(svg('path', { d: `M${X} ${Y + i * h - 6} H${W - 60}`, class: 'lost' }));
    rows.forEach((r, k) => r.forEach(([c, on], i) => { if (on || all) s.append(text(at(r, i), Y + k * h, c, on ? 'ink' : 'pale')); }));
  }
  const row = make('div', 'row');
  const flip = button('Turn it over', () => { side = 1 - side; flip.textContent = side ? 'Back to the front' : 'Turn it over'; what(); s.classList.remove('turn'); void s.getBoundingClientRect(); s.classList.add('turn'); draw(); });
  const fill = button('Put in the lost letters', () => { all = !all; fill.setAttribute('aria-pressed', String(all)); what(); draw(); });
  const page = button('Show the whole page', () => { whole = !whole; page.setAttribute('aria-pressed', String(whole)); what(); draw(); });
  fill.setAttribute('aria-pressed', 'false'); page.setAttribute('aria-pressed', 'false');
  const out = live('panel');
  function what() {
    out.innerHTML = side ? '<p><b>The back.</b> “… For this I have been born and have come into the world, to bear witness to the truth. Everyone who is of the truth hears my voice. Pilate says to him: What is truth? And when he had said this he went out again to the Jews, and says to them: I find no …” John 18.37 to 38</p>'
      : '<p><b>The front.</b> “… the Jews: We are not allowed to kill anyone. So that the word of Jesus should be fulfilled, which he spoke, showing by what death he was to die. So Pilate went into the praetorium again and called Jesus and said to him: Are you the king of the Jews? …” John 18.31 to 33</p>';
    if (whole) out.innerHTML += '<p>The page was about 21 by 20 centimetres. Seven lines are here in part. The pale strokes are lines of which nothing is left.</p>';
  }
  row.append(flip, fill, page); draw(); what();
  root.append(s, row, out, caption('Our drawing, not a photograph. The outline is rough. Which letters can be seen follows the published transcription, and the pale ones are put in from other copies. We wrote the name Jesus in full, although scribes often shortened it. Whether this one did is disputed, since the place is lost.'));
};
SCENES.arithmetic = root => {
  const step = (n, t) => { const e = make('div', 'step'); e.append(make('b', '', n), make('div', '', t)); return e; };
  const a = make('div', 'steps');
  a.append(step(1, '<p>Fill the lines of the front with the words of John and count the letters. We get 35, 34, 31, 34, 32 and 31. On the back they are a little shorter. So a line has about <b>32</b>.</p>'));
  const s2 = step(2, '<p>From the start of the last line on the front to the first letter on the back, John has 388 letters, as we count them in a modern edition. How many lines is that?</p>');
  const s3 = step(3, '<p>One of these twelve is the last line on the scrap itself. So eleven are lost, and the page had <b>18</b> lines. The whole Gospel has about 71,300 letters. Move the two numbers and see the book grow.</p>'); s3.hidden = true;
  const f = drill({ id: 'p52-count', once: true, type: 'number', ask: '388 letters, 32 to a line', answer: 12, within: .3, hint: 'Divide 388 by 32.', why: '388 divided by 32 is a little more than 12. So about twelve lines.' }, () => { s3.hidden = false; });
  $('div', s2).append(f);
  const out = live('panel'), book = svg('svg', { viewBox: '30 36 260 70', 'aria-hidden': 'true', class: 'book' });
  const slide = (t, min, max, v) => { const l = make('label', 'slide'), i = make('input'), o = make('output'); i.type = 'range'; i.min = min; i.max = max; i.value = v; l.append(t + ' ', o, i); i.addEventListener('input', show); return [l, i, o]; };
  const [l1, n, o1] = slide('Letters in a line', 28, 36, 32), [l2, m, o2] = slide('Lines on a page', 15, 21, 18);
  function show() {
    o1.textContent = n.value; o2.textContent = m.value;
    const pages = Math.round(71300 / (n.value * m.value)), t = pages / 2 * .55; out.innerHTML = `<p>About <b>${pages} pages</b>, on ${Math.ceil(pages / 2)} leaves.</p>`;
    book.replaceChildren(svg('path', { d: `M60 ${100 - t} L240 ${100 - t} L262 ${88 - t} L82 ${88 - t} Z`, class: 'sheet' }), svg('rect', { x: 60, y: 100 - t, width: 180, height: t, class: 'bulk' }), svg('path', { d: `M240 ${100 - t} L262 ${88 - t} L262 88 L240 100 Z`, class: 'bulk' }));
    for (let y = 100 - t + 2; y < 100; y += 2.2) book.append(svg('path', { d: `M60 ${y} H240 L262 ${y - 12}`, class: 'leafline' }));
  }
  $('div', s3).append(l1, l2, book, out); show(); a.append(s2, s3); root.append(a);
};
SCENES.toolong = root => {
  const plain = BACK.map(l => l.replace(/[[\]]/g, '')), out = live('panel'), box = make('div', 'lines'); let on = false;
  const b = button('Put in εἰς τοῦτο', () => { on = !on; b.setAttribute('aria-pressed', String(on)); draw(); }); b.setAttribute('aria-pressed', 'false');
  function draw() {
    box.replaceChildren();
    plain.forEach((l, i) => {
      const d = make('div', 'line'), n = i === 1 && on ? l.length + 8 : l.length; d.style.setProperty('--n', n);
      d.append(says('span', 'g', i === 1 && on ? 'ΚΑΙ' : l.replaceAll('Σ', 'Ϲ')));
      if (i === 1 && on) { d.firstChild.after(says('mark', 'g', 'ΕΙϹΤΟΥΤΟ'), says('span', 'g', l.slice(3).replaceAll('Σ', 'Ϲ'))); }
      d.append(make('span', 'n', String(n))); box.append(d);
    });
    out.innerHTML = on ? '<p>38 letters. The other lines on this side have between 28 and 33. Even on the front the longest has 35. So this would be the longest line of all.</p>' : '<p>30 letters. It sits well among the others.</p>';
  }
  root.append(b, box, out, caption('Lost letters are filled in. Every letter counts as one, although some are wider than others.')); draw();
};
SCENES.dates = root => {
  const out = live('panel'), s = svg('svg', { viewBox: '0 0 640 220', role: 'img', 'aria-label': 'Three proposed ranges of years on one line from 25 to 275' });
  const x = y => 24 + (y - 25) * 2.37; for (let y = 25; y <= 275; y += 25) s.append(svg('path', { d: `M${x(y)} 20 V180`, class: y === 125 ? 'mark' : 'grid' }), text(x(y), 198, y, 'tick'));
  [['Roberts, 1935', 100, 150, '#1f4e8c'], ['Orsini and Clarysse, 2012', 125, 175, '#2c7a69'], ['Nongbri, 2020: possible', 100, 250, '#c23a22']].forEach(([n, a, b, c], i) => {
    const g = svg('g', {}, svg('rect', { x: x(a), y: 34 + i * 48, width: x(b) - x(a), height: 16, rx: 3, fill: i === 2 ? 'url(#fade)' : c }), text(x(a), 28 + i * 48, n, 'lab')); s.append(g);
  });
  s.prepend(svg('defs', {}, svg('linearGradient', { id: 'fade' }, svg('stop', { offset: 0, 'stop-color': '#c23a22', 'stop-opacity': .15 }), svg('stop', { offset: .3, 'stop-color': '#c23a22', 'stop-opacity': .7 }), svg('stop', { offset: .75, 'stop-color': '#c23a22', 'stop-opacity': .7 }), svg('stop', { offset: 1, 'stop-color': '#c23a22', 'stop-opacity': .1 }))));
  const own = svg('rect', { y: 164, height: 12, rx: 3, fill: '#b98324' }); s.append(own);
  const l = make('label', 'slide', 'A style of writing stays in use for '), i = make('input'), o = make('output'); i.type = 'range'; i.min = 10; i.max = 80; i.step = 5; i.value = 25; l.append(o, i);
  const show = () => { const n = +i.value; o.textContent = n + ' years either way'; own.setAttribute('x', x(125 - n)); own.setAttribute('width', x(125 + n) - x(125 - n)); out.innerHTML = `<p>Suppose that the closest dated piece of writing is from the year 125. If scribes wrote so for ${n} years before and after, your papyrus is from ${125 - n} to ${125 + n}.</p>`; };
  i.addEventListener('input', show); const sc = make('div', 'scroll broad'); sc.append(s); root.append(sc, l, out, caption('The upper bars are what the scholars propose. For Nongbri we drew the ends pale, since the summary that we read gives no fixed years. The yellow bar is our own example, and the numbers in it are made up.')); show();
};

/* ---- The small print ---- */
SCENES.print = root => {
  const P = [
    ['verse', 'Mark 1.1 as he prints it', [[0, 100, 'the text', '“Beginning of the gospel of Jesus Christ.” After the last word he prints a comma, and nothing more. Everything below is about what could stand after it.']]],
    ['short', 'Who has nothing more', [[0, 14, 'ιυ χυ', '“Jesus Christ”, in the short form used for holy names: first letter, last letter, and a line above.'], [15, 50, 'sine additam', '“Without addition.” So these witnesses stop at “Jesus Christ”.'], [51, 62, 'cum', '“With.” Now the witnesses follow.'], [63, 71, 'ℵ*', 'The Codex Sinaiticus, a Bible of the fourth century. The star means the first hand, what the scribe wrote before anybody corrected it.'], [72, 93, '28. 255.', 'Numbers stand for later manuscripts in small letters.'], [94, 100, 'Ir', 'Irenaeus, bishop of Lyons in the late second century, in one place where he quotes the verse. In others he has the longer text. A quotation is a witness too. Tischendorf’s list goes on with other writers, Origen among them.']]],
    ['add', 'Who has “son of God”', [[0, 16, 'Ln Ti', 'Two editors who printed the longer text: Lachmann, and Tischendorf himself, in an earlier edition.'], [18, 28, 'add', '“Add.”'], [30, 56, 'υιου θεου', '“Son of God”, without the article.'], [57, 68, 'cum', '“With.”'], [70, 76, 'ℵᵃ', 'The Codex Sinaiticus once more. The small letter means an early corrector, who put the words in.'], [76.5, 87, 'B D L', 'The Vaticanus of the fourth century, the Codex Bezae of about 400, and the Regius of the eighth.'], [88, 100, '102', 'Readings that somebody had noted in the margin of a printed New Testament. Scholars later concluded that they were taken from B. If so, B is counted twice here.']]],
    ['item', 'Who has “son of the God”', [[2, 20, 'item', '“Likewise.”'], [21, 27, 'ς', 'The old printed text, from which the King James Bible was made, more or less.'], [28, 81, 'υιου του θεου', '“Son of <i>the</i> God.” The Greek now has the article. In English one cannot see the difference.'], [82, 98, 'cum', '“With.”']]],
    ['most', 'and these are', [[1, 76, 'A E F G … Π', 'Manuscripts in capital letters, most of them from the eighth to the tenth century. A, the Alexandrinus, is from the fifth.'], [77, 100, 'al pler', '<i>Alii plerique</i>, “most others”. Hundreds of manuscripts, in two short words.']]],
    ['latin', 'and the translations', [[0, 32, 'Item filii dei', '“Likewise, <i>filii dei</i>”, the same in Latin. Latin has no article.'], [33, 47, 'it vg', 'The Old Latin translations, and the Vulgate.'], [48, 57, 'cop', 'The Coptic, from Egypt.'], [59, 74, 'syr utr', 'Two Syriac translations.'], [76, 87, 'arm', 'The Armenian.'], [88, 100, 'aeth', 'The Ethiopic.']]],
  ];
  const out = live('panel'); out.innerHTML = '<p>Touch any sign in the print.</p>'; const spots = [];
  P.forEach(([k, t, parts]) => {
    const f = make('div', 'strip'), i = make('div', 'print'), im = make('img'); im.src = STRIPS[k]; im.alt = parts.map(p => p[2]).join(' '); i.append(im);
    parts.forEach(([a, b, sign, why]) => {
      const e = button('', () => { spots.forEach(x => x.setAttribute('aria-pressed', String(x === e))); out.replaceChildren(make('p', '', '<b class="sign">' + sign + '</b> ' + why)); });
      e.setAttribute('aria-label', sign); e.setAttribute('aria-pressed', 'false'); e.style.left = a + '%'; e.style.width = b - a + '%'; i.append(e); spots.push(e);
    });
    f.append(make('p', 'count', t), i); root.append(f);
  });
  root.append(out, caption('Cut from Tischendorf’s eighth edition, 1869, pages 214 and 215. We left out the long quotations between the lines. Most of his letters for manuscripts are still in use. Some of his numbers now mean other books.'));
};
SCENES.eyeslip = root => {
  const T = ['ΑΡΧΗΤΟΥΕΥΑΓΓΕΛΙΟΥ', 'ΙΥ', 'ΧΥ', 'ΥΥ', 'ΘΥ', 'ΚΑΘΩϹ'], M = ['', 'Jesus', 'Christ', 'son', 'God', '“As it is written”'];
  const src = make('p', 'exemplar g'), copy = make('p', 'exemplar g copy'), out = live('panel');
  T.forEach((t, i) => {
    if (i === 0 || i === 5) { src.append(says('span', '', t)); return; }
    const b = button('<span class="over">' + t + '</span>', () => {
      copy.replaceChildren(says('span', '', T[0]), ...[1, 2].map(k => make('span', 'over', T[k])), ...T.slice(i + 1).map((x, k) => { const s = says('span', i + 1 + k < 5 ? 'over' : '', x); return s; }));
      out.innerHTML = '<p>' + ({ 1: 'You went on after the first name, and wrote “Christ” twice. That happens too. It is easy to see and easy to correct.', 2: 'You went on in the right place. The copy has all four names.', 3: 'You went on after the third name. The copy says “of Jesus Christ God”. Somebody will notice.', 4: 'You went on after the fourth name. The copy says “of Jesus Christ. As it is written”. It makes good sense, so it is easy to miss. “Son of God” is gone.' })[i] + '</p>';
    });
    b.setAttribute('aria-label', 'after ' + t + ', ' + M[i]); src.append(b);
  });
  root.append(make('p', '', 'You are the copyist. You have just written ΧΥ, and your eye goes back to the page. You remember a Υ with a line above. <b>Touch the name after which you go on.</b>'), src, make('p', 'count', 'Your copy'), copy, out);
  out.innerHTML = '<p class="small">ΙΥ is Jesus, ΧΥ Christ, ΥΥ son, ΘΥ God, all in the form for “of”.</p>';
};
SCENES.buildapp = root => {
  const W = { M: ['ἀγαπᾶτε', 'the whole book, copied in 1056'], P: ['φιλεῖτε', 'two leaves from Egypt, 4th century'], C: ['φιλεῖτε', 'a rewriting, late 4th century'] };
  const g = make('div', 'three witnesses-3'), out = live('panel');
  for (const [k, [t, d]] of Object.entries(W)) { const e = make('div', 'wit'); e.append(make('b', '', k), says('p', 'g', t), make('p', 'small', d)); g.append(e); }
  let print, has = {};
  const line = make('p', 'entry g'), row = tabs(['ἀγαπᾶτε', 'φιλεῖτε'], i => { print = ['ἀγαπᾶτε', 'φιλεῖτε'][i]; has = {}; paint(); });
  const pick = make('div', 'row'), chips = {};
  for (const k of 'MPC') { chips[k] = button(k, () => { has[k] = !has[k]; paint(); }); pick.append(chips[k]); }
  function paint() {
    const other = print === 'ἀγαπᾶτε' ? 'φιλεῖτε' : 'ἀγαπᾶτε', got = Object.keys(W).filter(k => has[k]), want = Object.keys(W).filter(k => W[k][0] === other);
    for (const k in chips) chips[k].setAttribute('aria-pressed', String(!!has[k]));
    line.textContent = print + ' ] ' + other + ' ' + got.join(' ');
    out.innerHTML = got.join() === want.join() ? '<p><b>That is a critical apparatus.</b> Read it so: we print ' + print + '; instead of it, ' + other + ' stands in ' + want.join(' and ') + '. The witness that has the printed word need not be named. A careful editor would add that C is a rewriting, and would ask whether its author had “love” from his Didache or from his own memory.</p>'
      : '<p>Behind the bracket stands the word that you do <i>not</i> print. Which witnesses have it?</p>';
  }
  root.append(make('p', '', '“Love those who hate you.” Greek has two common verbs for it. M has ἀγαπᾶτε, <i>agapate</i>, which the Gospels like for love of neighbour and enemy. P and C have φιλεῖτε, <i>phileite</i>, which is also what one says of friends. There is no wrong choice in step 1.'), g, make('p', 'count', '1. Which word do you print?'), row, make('p', 'count', '2. Name the witnesses for the other word'), pick, line, out); row.start();
};

/* ---- The year ---- */
SCENES.sliderule = root => {
  const MON = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
  const w = innerWidth < 600 ? 400 : 640, step = 96, mid = w / 2; let t = 325 + 4.6 / 12;
  /* name, colour, where in the year a new number begins, the number from the year of Christ in which it begins */
  const S = [
    ['from Christ', '#18282c', 0, y => y], ['consuls', '#5b6b6c', 0, y => ({ 325: 'Paulinus, Julian', 525: 'Probus, Philoxenus' })[y] || '·'],
    ['from the founding of Rome', '#c23a22', 0, y => y + 753], ['from Seleucus', '#2c7a69', 9 / 12, y => y + 312],
    ['from Diocletian', '#b98324', 7.93 / 12, y => y - 283], ['indiction', '#1f4e8c', 8 / 12, y => (y + 3) % 15 + 1],
  ];
  const s = svg('svg', { viewBox: `0 0 ${w} 372`, class: 'rule', role: 'img', 'aria-label': 'Six tapes with years, one above another, under a red line' }), g = svg('g'); s.append(g);
  s.append(svg('path', { d: `M${mid} 8 V364`, class: 'hair' }));
  const out = live('panel');
  function draw() {
    g.replaceChildren(); const now = [];
    S.forEach(([n, c, at, f], i) => {
      const y = 26 + i * 58; g.append(svg('rect', { x: 0, y, width: w, height: 36, class: 'tape' }), text(8, y - 5, n, 'lab'));
      for (let k = Math.floor(t) - 6; k <= t + 6; k++) {
        const x = mid + (k + at - t) * step; if (x > -step && x < w) { g.append(svg('path', { d: `M${x} ${y} v36`, stroke: c, 'stroke-width': 2 }), text(x + step / 2, y + 24, i === 5 && k < 312 ? '·' : f(k), i === 1 ? 'yr small' : 'yr', { fill: c })); }
        if (k + at <= t && t < k + at + 1) now.push(f(k));
      }
    });
    const year = Math.floor(t + 1e-9), m = MON[Math.min(11, Math.floor((t - year) * 12 + 1e-6))];
    const con = now[1] === '·' ? '' : ' The consul' + (year === 325 ? 's were Paulinus and Julian.' : 's were Probus and Philoxenus. Dionysius names only Probus.');
    out.innerHTML = `<p><b>${m} ${year}</b> by our count.${con} From the founding of Rome <b>${now[2]}</b>, from Seleucus <b>${now[3]}</b>, from Diocletian <b>${now[4] > 0 ? now[4] : 'not yet'}</b>, indiction <b>${year < 312 || t < 312 + 8 / 12 ? 'not yet' : now[5]}</b>.</p>`;
    r.value = Math.round(t * 12); r.setAttribute('aria-valuetext', m + ' ' + year);
  }
  const r = make('input'); r.type = 'range'; r.min = 290 * 12; r.max = 560 * 12; r.step = 1; r.setAttribute('aria-label', 'Month and year');
  r.addEventListener('input', () => { t = (+r.value + .5) / 12; draw(); });
  let from; s.addEventListener('pointerdown', e => { from = [e.clientX, t]; s.setPointerCapture(e.pointerId); });
  s.addEventListener('pointermove', e => { if (from) { t = Math.min(560, Math.max(290, from[1] - (e.clientX - from[0]) * w / s.getBoundingClientRect().width / step)); draw(); } });
  for (const k of ['pointerup', 'pointercancel']) s.addEventListener(k, () => { from = null; });
  const row = make('div', 'row'), to = (n, v) => row.append(button(n, () => { const a = t, z = performance.now(); if (still) { t = v; draw(); return; } (function go(now) { const p = Math.min(1, (now - z) / 900), q = p * p * (3 - 2 * p); t = a + (v - a) * q; draw(); if (p < 1) requestAnimationFrame(go); })(z); }));
  to('Nicaea, May 325', 325 + 4.6 / 12); to('The same year, November', 325 + 10.5 / 12); to('Dionysius writes, 525', 525 + 4.5 / 12); to('His table begins, 532', 532 + 2.5 / 12);
  root.append(s, r, row, out, caption('We put the new years at 1 January, 1 October for the count from Seleucus, 29 August for Diocletian, and 1 September for the indiction. In real life they varied by place and time. For the indiction an older custom began on 23 September.')); draw();
};

/* ---- The Didache ---- */
SCENES.witnesses = root => {
  const C = ['two ways', 'two ways', 'two ways', 'two ways', 'two ways', 'two ways', 'baptism', 'fasting, prayer', 'cup and bread', 'cup and bread', 'visitors', 'visitors', 'prophets', 'Sunday', 'bishops', 'the end'];
  const W = [
    ['The manuscript of 1056', '#18282c', k => 1, 'It has the whole book, from the first line to the end of what survives. One scribe, one book, nearly a thousand years after the words were written.'],
    ['Two leaves from Oxyrhynchus', '#c23a22', k => ({ 1: .25, 2: .2, 3: .15 })[k] || 0, 'Late fourth century, in Greek. A few verses of chapters 1, 2 and 3. They are tiny, and they are the oldest.'],
    ['A leaf in Coptic', '#b98324', k => ({ 10: .5, 11: 1, 12: .3 })[k] || 0, 'Fifth century, the language of Egypt. It has the prophets and the visitors, chapters 10 to 12.'],
    ['Apostolic Constitutions', '#1f4e8c', k => .7, 'Late fourth century, Greek. It takes in nearly the whole book, and rewrites it. So it is a witness that must be cross-examined.'],
    ['Epistle of Barnabas', '#2c7a69', k => k < 6 ? .5 : 0, 'Second century or earlier. It is another book, with much of the two ways in another order. A cousin rather than a copy.'],
  ];
  const thin = innerWidth < 600, X = thin ? 4 : 105, step = thin ? 22 : 32, cell = step - (thin ? 3 : 5), at = i => X + i * step, high = thin ? 62 : 52;
  const s = svg('svg', { viewBox: thin ? '0 0 360 380' : '0 0 640 330', role: 'img', 'aria-label': 'Which of the sixteen chapters each witness has' }), out = live('panel'), gs = [];
  C.forEach((c, i) => s.append(text(at(i) + cell / 2, 22, i + 1, 'tick')));
  [[0, 5, 'the two ways'], [6, 9, 'water, bread'], [10, 14, 'people'], [15, 15, 'end']].forEach(([a, b, t]) => s.append(svg('path', { d: `M${at(a)} 32 H${at(b) + cell}`, class: 'mark' }), text((at(a) + at(b) + cell) / 2, 48, t, 'tick')));
  W.forEach(([n, c, f, d], j) => {
    const y = (thin ? 84 : 66) + j * high, g = svg('g', { class: 'wrow' }); g.append(svg('rect', { x: 0, y: y - 18, width: 640, height: high, class: 'hit' }));
    const words = n.split(' '), half = Math.ceil(words.length / 2);
    if (thin) g.append(text(4, y - 5, n, 'side')); else g.append(text(4, y + 14, words.slice(0, half).join(' '), 'side'), text(4, y + 28, words.slice(half).join(' '), 'side'));
    C.forEach((_, i) => { const v = f(i + 1); g.append(svg('rect', { x: at(i), y, width: cell, height: 34, class: 'cell' })); if (v) g.append(svg('rect', { x: at(i), y: y + 34 * (1 - v), width: cell, height: 34 * v, fill: c })); });
    g.addEventListener('click', () => row.go(j)); s.append(g); gs.push(g);
  });
  const row = tabs(W.map(w => w[0]), j => { gs.forEach((g, k) => g.classList.toggle('dim', k !== j)); out.innerHTML = '<p><b>' + W[j][0] + '.</b> ' + W[j][3] + '</p>'; });
  root.append(s, row, out, caption('How high a box is filled is a rough picture of how much of the chapter is there, and not a measurement.')); row.start();
};
SCENES.gate = root => {
  const s = svg('svg', { viewBox: '0 0 640 240', role: 'img', 'aria-label': 'Dusk. A traveller with a staff stands at the door of a house in which a lamp is burning.' });
  s.append(svg('defs', {}, svg('linearGradient', { id: 'dusk', x1: 0, y1: 0, x2: 0, y2: 1 }, svg('stop', { offset: 0, 'stop-color': '#33507a' }), svg('stop', { offset: .7, 'stop-color': '#c98a6a' }), svg('stop', { offset: 1, 'stop-color': '#e7c69a' }))),
    svg('rect', { width: 640, height: 240, fill: 'url(#dusk)' }), svg('path', { d: 'M0 170 Q120 120 250 160 T640 140 V240 H0Z', fill: '#4b5a4c' }), svg('path', { d: 'M0 200 Q200 184 640 206 V240 H0Z', fill: '#8b7a58' }),
    svg('path', { d: 'M390 206 V84 H600 V210Z', fill: '#cdb48a' }), svg('path', { d: 'M380 84 H610 L596 68 H394Z', fill: '#8a5a3c' }), svg('path', { d: 'M440 208 V126 Q466 104 492 126 V209Z', fill: '#ffd98a' }), svg('rect', { x: 540, y: 112, width: 26, height: 30, fill: '#ffd98a' }),
    svg('path', { d: 'M470 209 q-4 -44 10 -52 a9 9 0 1 1 6 -1 q12 10 8 53Z', fill: '#7a3b2c' }),
    svg('path', { d: 'M296 212 q-4 -52 14 -62 a10 10 0 1 1 8 0 q16 12 14 62Z', fill: '#24343c' }), svg('path', { d: 'M346 212 L338 132', stroke: '#24343c', 'stroke-width': 4 }), svg('path', { d: 'M322 168 L342 164', stroke: '#24343c', 'stroke-width': 6 }),
    svg('path', { d: 'M150 60 a16 16 0 1 0 14 22 a13 13 0 0 1 -14 -22Z', fill: '#f4e9c8' }));
  root.append(s);
};
SCENES.hands = root => {
  const P = [['hatred', 'did-foe', 'apcon-foe'], ['killing', 'did-kill', 'apcon-kill']], out = live('two-hands'); let i = 0, on = false;
  const words = t => t.replace(/ Abstain.*$/, '').split(' '), key = w => w.toLowerCase().replace(/[^a-z]/g, '');
  /* The longest common run of words, so that what the later book adds can be coloured. */
  function added(a, b) {
    const L = Array.from({ length: a.length + 1 }, () => Array(b.length + 1).fill(0));
    for (let x = a.length - 1; x >= 0; x--) for (let y = b.length - 1; y >= 0; y--) L[x][y] = key(a[x]) === key(b[y]) ? 1 + L[x + 1][y + 1] : Math.max(L[x + 1][y], L[x][y + 1]);
    const r = []; let x = 0, y = 0;
    while (y < b.length) {
      if (x < a.length && key(a[x]) === key(b[y])) { r.push([b[y++], false]); x++; }
      else if (x < a.length && L[x + 1][y] >= L[x][y + 1]) x++;
      else r.push([b[y++], true]);
    }
    return r;
  }
  function show() {
    const a = rec(P[i][1]), b = rec(P[i][2]), p = make('p', 'big');
    /* murder and kill are two English words for one Greek verb here */
    const from = words(a.english).map(w => w.replace('commit', 'kill').replace('murder,', '')).filter(Boolean);
    if (on) added(from, b.english.split(' ')).forEach(([w, n]) => p.append(says('span', n ? 'new' : '', w), ' ')); else p.textContent = words(a.english).join(' ').replace(/,$/, '');
    const c = make('p', 'small'), l = says('a', '', 'See the source'); l.href = (on ? b : a).url; c.append((on ? 'Apostolic Constitutions, ' : 'The Didache, ') + (on ? b : a).work.replace(/^.*?(?=\d)/, '') + '. ', l);
    out.replaceChildren(p, c);
  }
  const row = tabs(P.map(p => p[0]), k => { i = k; show(); }), when = tabs(['the older book', 'about 380'], k => { on = !!k; show(); });
  root.append(row, when, out, caption('Both in the English of older translators, word for word. The Constitutions also change small things that the red cannot show.')); row.start(); when.start();
};

/* ---- Pliny ---- */
SCENES.council = root => {
  const K = [
    ['A man says that he is a Christian. He is asked again, with a threat of death. He says it a second time, and a third.', ['pl-three'], 'He had them led away, which means to death. Look at the reason. He did not know what the crime was, and he was sure of the obstinacy.', 'one man'],
    ['Another says the same. He is a Roman citizen.', ['pl-citizens'], 'He did not judge them himself. A citizen could not simply be put to death in a province.', 'a man in a toga'],
    ['A woman’s name is on the paper without a signature. She denies that she is or ever was a Christian.', ['pl-deny'], 'It took a test, and she would have had to pass it in front of everybody.', 'a woman'],
    ['A man says: Yes, I was one. I stopped twenty years ago.', ['pl-past'], 'These too worshipped the image of the emperor and cursed Christ. Should they go free? He was not sure. He put the matter off and wrote to the emperor, most of all, he says, because so many people were in danger.', 'an old man'],
  ];
  const A = ['Punish', 'Let go', 'Send to Rome', 'Ask the emperor']; let i = 0; const mine = [];
  const s = svg('svg', { viewBox: '0 0 640 250', role: 'img', 'aria-label': 'The governor on his platform, a brazier, small statues, and before him the accused.' });
  s.append(svg('rect', { width: 640, height: 250, fill: '#dbe2dc' }));
  for (let x = 20; x < 640; x += 100) s.append(svg('path', { d: `M${x} 30 h34 v8 h-6 v150 h-22 v-150 h-6z`, fill: '#c6cfc7' }));
  s.append(svg('path', { d: 'M0 14 H640 V30 H0Z', fill: '#c6cfc7' }), svg('path', { d: 'M0 206 H640 V250 H0Z', fill: '#b7ab8c' }), svg('path', { d: 'M40 160 H250 V206 H40Z', fill: '#8a4b38' }), svg('path', { d: 'M250 176 h22 v15 h20 v15 h-42z', fill: '#9b5a45' }));
  const person = (x, y, c, k = 1) => svg('g', { transform: `translate(${x} ${y}) scale(${k})` }, svg('path', { d: 'M-22 0 C-24 -46 -16 -66 0 -68 C16 -66 24 -46 22 0Z', fill: c }), svg('circle', { cx: 0, cy: -80, r: 12, fill: '#a8775a' }));
  s.append(svg('path', { d: 'M98 160 v-34 h44 v34', fill: 'none', stroke: '#18282c', 'stroke-width': 5 }), person(120, 158, '#f3f1ea', .95), svg('path', { d: 'M104 98 q22 24 30 58', stroke: '#6b2c4f', 'stroke-width': 5, fill: 'none' }), person(62, 158, '#5b6b6c', .8), person(186, 158, '#5b6b6c', .8), text(186, 78, 'you', 'lab', { 'text-anchor': 'middle' }));
  s.append(svg('path', { d: 'M330 206 l8 -44 h28 l8 44', fill: 'none', stroke: '#18282c', 'stroke-width': 4 }), svg('path', { d: 'M326 162 h52 l-8 12 h-36z', fill: '#18282c' }), svg('path', { d: 'M352 160 q-16 -14 -2 -32 q2 10 8 12 q8 8 -6 20z', class: 'fire' }));
  for (const x of [398, 422, 446]) s.append(svg('path', { d: `M${x - 8} 206 v-22 h16 v22z M${x - 5} 184 q-2 -24 5 -26 q7 2 5 26z M${x} 157 a5 5 0 1 0 .1 0`, fill: '#8f9a92' }));
  const who = svg('g', { class: 'accused' }); s.append(who);
  const card = live('case');
  function scene() {
    who.replaceChildren(person(540, 212, ['#7a5a3a', '#f0eee6', '#2c7a69', '#6d6a78'][i], 1.12));
    if (i === 2) who.append(svg('path', { d: 'M523 122 q17 -26 34 0 l4 40 h-10 l-4 -30 h-14 l-4 30 h-10z', fill: '#2c7a69' }));
    if (i === 3) who.append(svg('path', { d: 'M531 128 q9 22 18 0z', fill: '#eee' }), svg('path', { d: 'M570 212 V140', stroke: '#18282c', 'stroke-width': 4 }));
    who.classList.remove('in'); void who.getBoundingClientRect(); who.classList.add('in');
  }
  function show() {
    scene(); const row = make('div', 'row'), [t, q, more] = K[i];
    A.forEach((a, k) => row.append(button(a, () => {
      mine[i] = k; const next = button(i < 3 ? 'The next one' : 'What rule did you follow?', () => { i++; if (i < 4) { show(); $('button', card).focus({ preventScroll: true }); } else rule(); }, 'go');
      card.replaceChildren(make('p', 'count', 'Case ' + (i + 1) + ' of 4'), make('p', '', t), make('p', '', 'You said: <b>' + a + '.</b> Pliny wrote:'), ...q.map(quoted), make('p', '', more), next); next.focus({ preventScroll: true });
    })));
    card.replaceChildren(make('p', 'count', 'Case ' + (i + 1) + ' of 4'), make('p', 'big', t), row);
  }
  function rule() {
    const [a, b, c, d] = mine, r = [];
    if (a === 0 && (d === 1)) r.push('You punished the one who said yes, and let the one go who had left. So for you the crime was <b>being</b> a Christian now, the name. Trajan will say nearly the same.');
    else if (a === 0 && d === 0) r.push('You punished the one who said yes, and also the one who had left. So perhaps for you it was something that they <b>had done</b>, and that does not go away. Then you should be able to say what it was. Or do you think that it is enough to have borne the name once? Pliny asks that too.');
    else if (a === 1 && d === 1) r.push('You let both go. Perhaps you would want a <b>deed</b> first, and proof of it. A Christian named Justin asks for just that, some forty years later: “By the mere application of a name, nothing is decided.”');
    else if (a === 0) r.push('You punished the one who said yes, and did not decide about the one who had left. That is where Pliny stood when he wrote.');
    else if (a === 1 && d === 0) r.push('You let the one go who said yes, and punished the one who had left. That is the reverse of what Trajan will say. What had the second one done that the first had not?');
    else if (a === 1) r.push('You let the first one go. Pliny did not, although he says himself that he did not know what is usually punished.');
    else r.push('With the first you passed the decision on. Pliny did not, although he says himself that he did not know what is usually punished.');
    if (b !== a && b === 2) r.push('A citizen got another treatment from you, as from him. The crime was then the same, and the person not.');
    if (c === 0) r.push('You punished somebody for a name on a paper. Trajan will find that beneath his age.');
    if (c === 3) r.push('In the third case you asked the emperor. There Pliny decided alone.');
    card.replaceChildren(make('p', 'count', 'What you advised'), make('ol', '', mine.map((m, k) => '<li>' + K[k][3] + ': ' + ['punish', 'let go', 'send to Rome', 'ask the emperor'][m] + '</li>').join('')), ...r.map(x => make('p', '', x)), button('Begin again', () => { i = 0; show(); }));
  }
  root.append(s, card, caption('Our drawing. That there were statues of the gods, an image of the emperor, incense and wine, Pliny says himself.')); show();
};
SCENES.whisper = root => {
  /* the word, then what each of the three has, then what one can say about it */
  const T = [
    ['before daybreak', 'before light', 'before daybreak', 'early in the morning', 'It goes through all three.'],
    ['a song to Christ', 'as to a god', 'as to a god', 'as to a god', 'It goes through all three.'],
    ['adultery', 'adultery', 'adultery', 'adultery', 'It goes through all three.'],
    ['murder', '', 'murder', 'murder', 'Pliny does not have it. It comes in with Tertullian, and Eusebius takes it from him.'],
    ['theft', 'theft and robbery', '', '', 'Tertullian does not name it, though “the other crimes” may cover it. Eusebius has a robbery in the older English, but it stands where Tertullian has treachery.'],
    ['cheating', 'breaking one’s word, keeping a deposit', 'fraud, treachery', 'avarice, robbery', 'Pliny is exact, like a lawyer. Tertullian may be summing him up in two words. In the same two places the English Eusebius has avarice and robbery.'],
    ['harmless food', 'ordinary and harmless food', '', '', 'It is lost at the first telling.'],
    ['the two women', 'two slaves, tortured', '', '', 'They are lost at the first telling.'],
  ];
  const N = [['Pliny', 'about 112'], ['Tertullian', 'about 197, in Latin'], ['Eusebius', 'early 4th century, in Greek']], g = make('div', 'three mouths'), out = live('panel');
  const col = N.map(([n, d]) => { const e = make('div', 'mouth'); e.append(make('b', '', n), make('span', 'small', d), make('p', 'has')); g.append(e); return e; });
  const row = tabs(T.map(t => t[0]), i => {
    const t = T[i]; col.forEach((c, k) => { c.classList.toggle('on', !!t[k + 1]); $('.has', c).textContent = t[k + 1] || 'nothing'; });
    out.innerHTML = '<p>' + t[4] + '</p>';
  }, 3);
  const q = make('details'); q.append(make('summary', '', 'The three passages'), ...['pl-guilt', 'tert-found', 'eus-found', 'eus-pliny'].map(quoted));
  root.append(row, g, out, q); row.start();
};

/* ---- The list of books ---- */
const NT = 'Matthew Mark Luke John Acts Romans 1_Corinthians 2_Corinthians Galatians Ephesians Philippians Colossians 1_Thessalonians 2_Thessalonians 1_Timothy 2_Timothy Titus Philemon Hebrews James 1_Peter 2_Peter 1_John 2_John 3_John Jude Revelation'.split(' ').map(x => x.replace('_', ' '));
const FEW = { Hebrews: 1, James: 1, '1 Peter': 1, '2 Peter': 1, '1 John': 1, '2 John': 1, '3 John': 1, Jude: 1, Revelation: 1 };
/* no: not named. doubt: named with a doubt, or unclear. lost: the page is lost. extra: [name, how it is treated] */
const LISTS = [
  { n: 'Muratorian fragment', d: 'date disputed', no: ['Hebrews', 'James', '1 Peter', '2 Peter'], doubt: ['1 John', '2 John', '3 John'], lost: ['Matthew', 'Mark'], extra: [['Wisdom of Solomon', 'received'], ['Apocalypse of Peter', 'some do not want it read in church'], ['The Shepherd', 'to be read, but not in church']], t: 'The beginning is lost. It calls Luke the third Gospel, so two stood before it. Of John it counts two letters, and it is not clear which.' },
  { n: 'Eusebius', d: 'early 4th century', no: [], doubt: ['James', '2 Peter', '2 John', '3 John', 'Jude', 'Revelation'], extra: [['Acts of Paul', 'not accepted'], ['The Shepherd', 'not accepted'], ['Apocalypse of Peter', 'not accepted'], ['Barnabas', 'not accepted'], ['Didache', 'not accepted']], t: 'He sorts by what the churches do. Revelation he puts under “accepted” and again under “not accepted”, each time “if it seem proper”. He counts Hebrews among Paul’s letters, and knows that some reject it.' },
  { n: 'Cyril of Jerusalem', d: 'about 350', no: ['Revelation'], doubt: [], extra: [], t: 'Twenty-six, for people who were about to be baptised.' },
  { n: 'Codex Sinaiticus', d: '4th century', no: [], doubt: [], extra: [['Barnabas', 'after Revelation'], ['The Shepherd', 'after it, in part']], t: 'Not a list but a book. All twenty-seven are in it, and two more follow, without a word to say whether they count.' },
  { n: 'Athanasius', d: '367', no: [], doubt: [], extra: [['Didache', 'for beginners'], ['The Shepherd', 'for beginners'], ['Wisdom of Solomon', 'for beginners']], t: 'The first list we have with exactly these twenty-seven. For beginners he also names Sirach, Esther, Judith and Tobit, which belong to the Old Testament side.' },
  { n: 'Codex Alexandrinus', d: '5th century', no: [], doubt: [], extra: [['1 Clement', 'after Revelation'], ['2 Clement', 'after it, in part']], t: 'Another great Bible, with two letters under the name of Clement of Rome behind Revelation.' },
  { n: 'Carthage', d: '419, and older', no: [], doubt: [], extra: [], t: 'A meeting of African bishops. The same twenty-seven.' },
  { n: 'The old Syriac Bible', d: 'from the 5th century', no: ['2 Peter', '2 John', '3 John', 'Jude', 'Revelation'], doubt: [], extra: [], t: 'The Peshitta, read by Christians from Syria to India. Twenty-two books.' },
];
const stateOf = (l, b) => l.lost?.includes(b) ? 'lost' : l.no.includes(b) ? 'no' : l.doubt.includes(b) ? 'doubt' : 'yes';
SCENES.guess = root => {
  const l = make('label', 'slide', 'Your year: '), o = make('output'), i = make('input'); i.type = 'range'; i.min = 50; i.max = 700; i.step = 5; i.value = store.get('guess') || 300;
  const show = () => { o.textContent = i.value; }; i.addEventListener('input', () => { store.set('guess', i.value); show(); root.dispatchEvent(new CustomEvent('guess', { bubbles: true })); });
  l.append(o, i); root.append(l); show();
};
SCENES.cupboard = root => {
  const thin = innerWidth < 600, W = thin ? 372 : 700, rows = thin ? [NT.slice(0, 5), NT.slice(5, 12), NT.slice(12, 19), NT.slice(19)] : [NT.slice(0, 5), NT.slice(5, 19), NT.slice(19)], H = 72 + (rows.length + 1) * 112;
  const s = svg('svg', { viewBox: `0 0 ${W} ${H}`, role: 'img', class: 'cup' }), out = live('panel');
  const COL = b => { const k = NT.indexOf(b); return k < 4 ? '#c23a22' : k === 4 ? '#18282c' : k < 18 ? '#1f4e8c' : k === 18 ? '#5a6fa8' : k < 26 ? '#2c7a69' : '#b98324'; };
  function draw(l) {
    s.replaceChildren(svg('path', { d: `M8 40 L${W / 2} 6 L${W - 8} 40 V${H - 4} H8Z`, class: 'wood' }), svg('path', { d: `M22 50 H${W - 22} V${H - 22} H22Z`, class: 'hollow' }));
    s.setAttribute('aria-label', 'A cupboard with the books of the list: ' + l.n);
    rows.concat([l.extra.map(x => x[0])]).forEach((r, j) => {
      const low = j === rows.length, y = 158 + j * 112; s.append(svg('rect', { x: 16, y, width: W - 32, height: 10, class: low ? 'plank low' : 'plank' }));
      const w = thin ? (r.length > 7 ? 37 : 42) : r.length > 8 ? 42.5 : 58;
      r.forEach((b, i) => {
        const st = low ? 'extra' : stateOf(l, b), x = 30 + i * (w + 2.5), h = 90 - (i * 7) % 8;
        const g = svg('g', { class: 'spine ' + st }, svg('rect', { x, y: y - h, width: w, height: h, rx: 2, fill: low ? '#8b7a58' : COL(b) }));
        g.append(text(0, 0, b, b.length > 12 ? 'long' : '', { transform: `translate(${x + w / 2 + 5} ${y - 5}) rotate(-90)` }));
        if (st === 'doubt') g.append(text(x + w / 2, y - h - 4, '?', 'q')); s.append(g);
      });
    });
    const n = NT.filter(b => stateOf(l, b) === 'yes').length, d = l.doubt.length, m = l.lost?.length || 0;
    out.innerHTML = `<p><b>${l.n}</b>, ${l.d}. ${n} of the twenty-seven${d ? `, and ${d} more in doubt` : ''}${m ? `, and ${m} on the lost page` : ''}. ${l.t}</p>` + (l.extra.length ? '<p class="small">On the lower shelf: ' + l.extra.map(x => x[0] + ' (' + x[1] + ')').join('; ') + '.</p>' : '<p class="small">Nothing on the lower shelf.</p>');
  }
  const row = tabs(LISTS.map(l => l.n), i => draw(LISTS[i])); root.append(row, out, s, caption('Our drawing. A pale outline is a book that is not named, a dotted one stood on a page that is lost, and a question mark is a doubt in the list or in our reading of it.')); row.start();
};
SCENES.matrix = root => {
  const t = make('table', 'matrix'), h = make('tr'); h.append(make('th', '', '')); LISTS.forEach(l => h.append(make('th', '', '<span>' + l.n + '</span>'))); t.append(h);
  const W = { yes: ['●', 'named'], no: ['', 'not named'], doubt: ['?', 'in doubt'], lost: ['–', 'page lost'] };
  for (const b of NT.filter(b => LISTS.some(l => stateOf(l, b) !== 'yes'))) { const r = make('tr'); r.append(make('th', '', b)); LISTS.forEach(l => { const v = stateOf(l, b), c = make('td', v, W[v][0]); c.title = W[v][1]; c.setAttribute('aria-label', W[v][1]); r.append(c); }); t.append(r); }
  const firm = NT.filter(b => LISTS.every(l => ['yes', 'lost'].includes(stateOf(l, b)))).length;
  const wrap = make('div', 'scroll'); wrap.append(t);
  root.append(make('p', '', `Of the twenty-seven, ${firm} stand in all eight without a doubt, if we allow for the lost page. Here are the others.`), wrap, caption('Eight lists that happen to survive. They are not a survey of what Christians read.'));
};
SCENES.had = root => {
  const A = [
    ['a list names exactly these', '367', 367, 'Athanasius, in his Easter letter. It is the first that <i>we have</i>. An older one may have been lost.'],
    ['a meeting of bishops says so', '419 or before', 419, 'Carthage, for Africa, repeating what an older meeting had said. No meeting for all churches is among our lists.'],
    ['a Bible contains them', '4th century', 350, 'The Codex Sinaiticus. It has the twenty-seven, and two more besides. So it has them all, and it does not have only them.'],
    ['every church agrees', 'no year', null, 'The old Syriac Bible has twenty-two. For churches that kept to it, the question had another answer for a long time.'],
    ['most were in use', 'early', null, 'Eighteen of the twenty-seven stand without a doubt in all eight lists of our cupboard, if we allow for the lost page. Other old lists have other gaps. But most of the quarrel is about the edge.'],
  ];
  const out = live('panel'), draw = i => {
    const g = +store.get('guess'), a = A[i]; out.innerHTML = `<p class="big-year">${a[1]}</p><p>${a[3]}</p>`;
    if (g) out.append(make('p', 'small', a[2] === null ? `You said ${g}. In this sense there is no year to compare.` : `You said ${g}. ${Math.abs(g - a[2]) <= 15 ? 'That is close, in this sense.' : 'That is ' + Math.abs(g - a[2]) + ' years ' + (g < a[2] ? 'earlier.' : 'later.')}`));
  };
  let now = 0; const row = tabs(A.map(a => a[0]), i => { now = i; draw(i); }); root.append(row, out); row.start();
  root.closest('.page').addEventListener('guess', () => draw(now));
};
