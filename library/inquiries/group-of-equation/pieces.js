// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused, inline } from "../draw.js";
import * as X from "./math.js";

const range = (n) => Array.from({ length: n }, (_, i) => i);
const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, [p, q], cls) => S("line", { x1: p[0].toFixed(1), y1: p[1].toFixed(1), x2: q[0].toFixed(1), y2: q[1].toFixed(1), class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const say = (node, words) => (node.innerHTML = inline(words));
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const round = (n, i, r, start = -90) => { const a = ((start + (360 * i) / n) * Math.PI) / 180; return [r * Math.cos(a), r * Math.sin(a)]; };
/** An arrow between two discs. */
const arrow = (parent, [a, b], [c, d], gap, cls, shift = 0) => {
  const l = Math.hypot(c - a, d - b), [u, v] = [(c - a) / l, (d - b) / l], [x, y] = [-v * shift, u * shift], p = [a + u * gap + x, b + v * gap + y], q = [c - u * gap + x, d - v * gap + y];
  seg(parent, [p, [q[0] - 9 * u, q[1] - 9 * v]], cls);
  S("path", { d: `M${q[0].toFixed(1)} ${q[1].toFixed(1)}L${(q[0] - 15 * u - 7 * v).toFixed(1)} ${(q[1] - 15 * v + 7 * u).toFixed(1)}L${(q[0] - 15 * u + 7 * v).toFixed(1)} ${(q[1] - 15 * v - 7 * u).toFixed(1)}Z`, class: `${cls}-tip` }, parent);
};
/** A shuffle of four cups: cups above, places below, a thread from each cup to its new place. */
const threads = (parent, p, [x, y], w, h, small) => {
  const at = (i) => x + (w * (i + 0.5)) / 4;
  p.forEach((t, i) => seg(parent, [[at(i), y], [at(t), y + h]], `cup__thread cup--${i}`));
  if (!small) return;
  p.forEach((t, i) => (dot(parent, [at(i), y], 3.5, `cup--${i}`), dot(parent, [at(t), y + h], 3.5, `cup--${i}`)));
};

export const pieces = {
  box(box) {
    let G = X.boxes[0], turn = 0, total = 0, seen = new Map(), last, open = false;
    const svg = picture(box, "-200 -190 400 420", "Four cups, their places after the press, and the shuffles seen so far"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const at = (i) => -200 + 100 * (i + 0.5), p = last ?? [0, 1, 2, 3];
      threads(svg, p, [-200, -132], 400, 104);
      range(4).forEach((i) => { S("rect", { x: at(i) - 24, y: -178, width: 48, height: 46, rx: 9, class: `cup cup--${i}` }, svg); text(svg, [at(i), -148], "cup__num", i + 1); });
      p.forEach((t, i) => { S("rect", { x: at(t) - 24, y: -28, width: 48, height: 46, rx: 9, class: `cup cup--${i}` }, svg); text(svg, [at(t), 2], "cup__num", i + 1); });
      const all = open ? G : [...seen.values()];
      all.forEach((q, k) => { const c = k % 8, l = Math.floor(k / 8), n = seen.has(q.join()); const g = S("g", { class: n ? "" : "box__unseen" }, svg); threads(g, q, [-196 + 50 * c, 56 + 58 * l], 40, 34, true); });
    };
    const go = (n) => {
      if (open) return;
      for (const _ of range(n)) (last = X.press(G, Math.random())), total++, seen.set(last.join(), last);
      draw(), say(says, X.saysPress(seen, total, last));
    };
    const fresh = () => { (G = X.boxes[turn++ % X.boxes.length]), (total = 0), (seen = new Map()), (last = undefined), (open = false), draw(), say(says, "A closed box. Nothing has been pressed."); };
    box.append(side(buttons([["Press", () => go(1)], ["Ten presses", () => go(10)]]), says, buttons([["That is the whole list", () => { if (!total) say(says, "Press at least once."); else if (!open) (open = true), draw(), say(says, X.saysOpen(seen, G)); }], ["Another box", fresh]])));
    fresh();
  },

  drawing(box) {
    let arrows = [], first, reached = new Set();
    const svg = picture(box, "-170 -170 340 340", "Four places and the arrows between them"), says = line(), quiet = el('<p class="quiet" aria-live="polite"></p>'), done = el('<p class="drawing__done"></p>');
    const draw = () => {
      svg.replaceChildren();
      const at = (i) => round(4, i, 122, -135), n = X.kept(arrows).length;
      if (arrows.length) reached.add(n);
      arrows.forEach(([i, j]) => arrow(svg, at(i), at(j), 34, "drawing__arrow", arrows.some(([k, l]) => k === j && l === i) ? 9 : 0));
      for (const i of range(4)) { const g = S("g", {}, svg), [x, y] = at(i); dot(g, [x, y], 28, `drawing__place${first === i ? " drawing__place--first" : ""}`), text(g, [x, y + 7], "drawing__num", i + 1); press(g, `Place ${i + 1}`, () => { if (first === undefined) first = i; else { if (first !== i) { const k = arrows.findIndex(([a, b]) => a === first && b === i); k < 0 ? arrows.push([first, i]) : arrows.splice(k, 1); } first = undefined; } keep(svg, draw); }); }
      say(says, X.saysDrawing(arrows));
      say(quiet, first === undefined ? "Press the place where an arrow begins." : `From $${first + 1}$ to which place?`);
      done.replaceChildren(...[8, 6, 4, 3].map((k) => { const s = el(`<span>${k}</span>`); s.classList.toggle("drawing__got", reached.has(k)); return s; }));
    };
    box.append(side(says, quiet, el('<p class="quiet">Reached so far</p>'), done, buttons([["Clear the drawing", () => ((arrows = []), (first = undefined), draw())]])));
    draw();
  },

  lines(box) {
    let q = X.quartics[0], t = 1;
    const svg = picture(box, "0 0 440 420", "The curves through the four points"), says = line(), shown = el('<p class="number"></p>');
    const at = ([x, y]) => [220 + 62 * x, 330 - 27 * y], w = [[-3.5, 3.5], [-3.2, 12]];
    const draw = () => {
      svg.replaceChildren();
      seg(svg, [at([-3.5, 0]), at([3.5, 0])], "lines__axis"), seg(svg, [at([0, -3.2]), at([0, 12])], "lines__axis");
      const d = (F) => X.contour(F, ...w).map(([a, b]) => `M${at(a).map((z) => z.toFixed(1)).join(" ")}L${at(b).map((z) => z.toFixed(1)).join(" ")}`).join("");
      S("path", { d: d((x, y) => y - x * x), class: "lines__given" }, svg), S("path", { d: d(X.curve(q, 0)), class: "lines__given" }, svg);
      const s = X.caught(q, t), r = X.rootsOf(q);
      if (s === undefined) S("path", { d: d(X.curve(q, t)), class: "lines__curve" }, svg);
      else X.pairing(q, s).forEach(([a, b], k) => { const [m, n] = X.lineThrough(r[a], r[b]); S("path", { d: d((x, y) => y - m * x - n), class: `lines__pair lines__pair--${k}` }, svg); });
      r.forEach((x) => dot(svg, at([x, x * x]), 8, "lines__root"));
      say(says, X.saysCurve(q, t));
      say(shown, X.saysValue(q, t));
    };
    const s = slider("$t$", -16, 4, 0.1, t, (v) => ((t = +v.toFixed(1)), draw()));
    box.append(side(says, shown, s, choice(X.quartics.map((e) => [e, `$${e.name}$`]), q, (e) => ((q = e), draw()))));
    draw();
  },

  rows(box) {
    let e = X.known[0], T = X.table(e), k;
    const says = line(), shown = el('<p class="number"></p>'), row = el('<div class="rows__row"></div>'), grid = el('<div class="rows__grid"></div>'), names = el('<div class="rows__row rows__row--names"></div>');
    const near = (x) => T.roots.findIndex((r) => Math.abs(r - x) < 1e-4);
    const draw = () => {
      grid.replaceChildren(...T.list.map((v, i) => { const b = el(`<button type="button" aria-label="V is about ${v.V.toFixed(3)}" aria-pressed="${k === i}">${X.short(v.V)}</button>`); b.addEventListener("click", () => ((k = i), keep(grid, draw))); return b; }));
      names.replaceChildren(...T.roots.map((r, i) => { const s = el(`<span class="root--${i}">${inline(`$\\alpha_${i + 1}$`)}<small>${X.short(r)}</small></span>`); return s; }));
      const out = k === undefined ? T.roots.map(() => undefined) : X.formulas(e, T, T.list[k].V);
      row.replaceChildren(...out.map((x) => el(`<span class="${x === undefined || near(x) < 0 ? "root--none" : `root--${near(x)}`}">${x === undefined ? "?" : X.short(x)}</span>`)));
      say(shown, k === undefined ? "Press a number." : `$V \\approx ${X.short(T.list[k].V).replace("−", "-")}$. The formulas use more digits.`);
      say(says, k === undefined ? "Here is what the formulas give." : X.saysRow(e, T, k));
    };
    box.append(side(choice(X.known.map((v) => [v, `$${v.name}$`]), e, (v) => ((e = v), (T = X.table(v)), (k = undefined), draw())), el('<p class="quiet">The roots</p>'), names, shown, row, says, el('<p class="quiet">The possible numbers</p>'), grid));
    draw();
  },

  clock(box) {
    let e = X.clocks[0], p = 0, d = [], t = new Map(), k = 0, wanted = 0;
    const svg = picture(box, "-200 -70 400 140", "The rounds that this prime shows"), says = line(), list = el('<ul class="clock__list"></ul>');
    const draw = () => {
      svg.replaceChildren();
      const n = e.f.length - 1, slot = 390 / Math.max(3, d.length);
      d.forEach((l, k) => {
        const mid = [-195 + slot * (k + 0.5) + (d.length < 3 ? (195 * (3 - d.length)) / 3 : 0), 0], r = l === 1 ? 0 : 16 + 7 * l;
        const at = (i) => { const [x, y] = round(l, i, r); return [mid[0] + x, mid[1] + y]; };
        if (l > 1) for (const i of range(l)) l === 2 ? arrow(svg, at(i), at(1 - i), 11, "clock__arrow", 5) : arrow(svg, at(i), at((i + 1) % l), 11, "clock__arrow");
        for (const i of range(l)) dot(svg, at(i), 9, "clock__root");
      });
      if (!d.length) text(svg, [0, 6], "clock__wait", `${n} roots, not yet moved`);
      const total = [...t.values()].reduce((a, b) => a + b, 0);
      list.replaceChildren(...[...t].sort((a, b) => b[1] - a[1]).map(([z, m]) => { const li = el(`<li><b>${z.split(",").join(" + ")}</b><i></i><span>${m}</span></li>`); li.querySelector("i").style.setProperty("--w", `${(100 * m) / total}%`); return li; }));
      say(says, X.saysClock(p, d, k, wanted));
    };
    const go = (n) => { (k = 0), (wanted = n); for (const _ of range(n)) { const q = X.nextPrime(e.f, p); if (!q) break; k++, (p = q), (d = X.degrees(e.f, p)), t.set(d.join(), (t.get(d.join()) ?? 0) + 1); } draw(); };
    box.append(side(choice(X.clocks.map((v) => [v, `$${v.name}$`]), e, (v) => ((e = v), (p = 0), (d = []), (t = new Map()), (k = wanted = 0), draw())), buttons([["Next prime", () => go(1)], ["Fifty primes", () => go(50)]]), says, el('<p class="quiet">How often each pattern has come</p>'), list));
    draw();
  },

  stars(box) {
    let p = [0, 1, 2, 3, 4], first;
    const wheel = picture(box, "-150 -150 300 300", "Five places"), says = line(), quiet = el('<p class="quiet" aria-live="polite"></p>'), cards = picture(box, "0 0 600 250", "The six double stars and what becomes of them");
    cards.classList.add("stars__cards");
    const draw = () => {
      wheel.replaceChildren();
      const at = (i) => round(5, i, 108);
      p.forEach((t, i) => t !== i && arrow(wheel, at(i), at(t), 28, "stars__move", p[t] === i ? 6 : 0));
      for (const i of range(5)) { const g = S("g", {}, wheel), [x, y] = at(i); dot(g, [x, y], 24, `stars__place${first === i ? " stars__place--first" : ""}`), text(g, [x, y + 7], "stars__num", i); press(g, `Place ${i}`, () => { if (first === undefined) first = i; else { if (first !== i) { const s = [0, 1, 2, 3, 4]; [s[first], s[i]] = [i, first], (p = X.after(s, p)); } first = undefined; } keep(wheel, draw); }); }
      cards.replaceChildren();
      range(6).forEach((k) => {
        const to = X.starTo(k, p), c = X.stars[k].c, mid = [50 + 100 * k, 62], pt = (i) => { const [x, y] = round(5, i, 38); return [mid[0] + x, mid[1] + y]; };
        S("rect", { x: 100 * k + 4, y: 4, width: 92, height: 150, rx: 10, class: `stars__card${to === k ? " stars__card--kept" : ""}` }, cards);
        for (const i of range(5)) seg(cards, [pt(c[i]), pt(c[(i + 1) % 5])], "stars__one"), seg(cards, [pt(c[i]), pt(c[(i + 2) % 5])], "stars__two");
        for (const i of range(5)) dot(cards, pt(i), 3.5, "stars__point");
        text(cards, [mid[0], 142], "stars__name", k + 1);
        arrow(cards, [mid[0], 158], [50 + 100 * to, 222], 4, to === k ? "stars__stay" : "stars__go");
        text(cards, [mid[0], 246], "stars__name", k + 1);
      });
      say(says, X.saysStars(p));
      say(quiet, first === undefined ? "Press two places to exchange what is on them." : `$${first}$ and which other place?`);
    };
    box.append(side(says, quiet, buttons([["All go on by one place", () => ((p = X.after([1, 2, 3, 4, 0], p)), draw())], ["Undo everything", () => ((p = [0, 1, 2, 3, 4]), (first = undefined), draw())]])));
    draw();
  },

  map(box) {
    let a = -4, b = 2, k = -1;
    const svg = picture(box, "0 0 610 520", "One small square for each equation"), says = line(), it = el('<p class="number"></p>'), rare = X.rare(), dark = rare.filter((v) => v[2]).sort((v, w) => !v[0] - !w[0] || v[1] - w[1]);
    S("rect", { x: 2, y: 8, width: 606, height: 502, class: "map__frame" }, svg);
    const at = (a, b) => [2.5 + 5 * (a + X.A), 508 - 5 * b], put = (l, cls) => S("path", { d: l.map(([a, b]) => { const [x, y] = at(a, b); return `M${x} ${y - 2.5}h5v5h-5z`; }).join(""), class: cls }, svg);
    put(rare.filter((v) => !v[2]), "map__product"), put(dark, "map__dark");
    const v = S("line", { y1: 8, y2: 510, class: "map__cross" }, svg), h = S("line", { x1: 2, x2: 608, class: "map__cross" }, svg), ring = S("circle", { r: 11, class: "map__here" }, svg);
    const draw = () => {
      const [x, y] = at(a, b), m = [x + 2.5, y];
      v.setAttribute("x1", m[0]), v.setAttribute("x2", m[0]), h.setAttribute("y1", m[1]), h.setAttribute("y2", m[1]), ring.setAttribute("cx", m[0]), ring.setAttribute("cy", m[1]);
      say(it, `$${X.nameOf(a, b)} = 0$`), say(says, X.saysBoxOf(a, b));
    };
    const one = slider("$a$", -X.A, X.A, 1, a, (x) => ((a = x), draw())), two = slider("$b$", 1, X.B, 1, b, (x) => ((b = x), draw()));
    const move = (s, x) => { const i = s.querySelector("input"); i.value = x; i.dispatchEvent(new Event("input", { bubbles: true })); };
    box.append(side(it, says, one, two, buttons([["Next dark square", () => { k = (k + 1) % dark.length; const [x, y] = dark[k]; move(one, x), move(two, y); }]])));
    draw();
  },
};
