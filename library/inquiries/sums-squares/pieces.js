// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip, focused, inline } from "../draw.js";
import * as X from "./math.js";

const { range } = X;
const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, p, q, cls) => S("line", { x1: p[0].toFixed(1), y1: p[1].toFixed(1), x2: q[0].toFixed(1), y2: q[1].toFixed(1), class: cls }, parent);
const spot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const area = (parent, list, cls) => S("polygon", { points: list.map((p) => p.map((x) => x.toFixed(1)).join()).join(" "), class: cls }, parent);
const say = (node, words) => (node.innerHTML = inline(words));
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
/** A dotted sheet from -R to R, 600 units wide. */
const sheet = (box, R, label) => {
  const svg = picture(box, "-300 -300 600 600", label), u = 290 / R, at = ([x, y]) => [x * u, -y * u], under = S("g", {}, svg), dots = S("g", {}, svg), over = S("g", {}, svg);
  for (const x of range(2 * R + 1, -R)) for (const y of range(2 * R + 1, -R)) spot(dots, at([x, y]), R > 9 ? 2.6 : 3.6, "sheet__dot");
  return { svg, u, at, under, over };
};
const cell = (words, label, cls, act) => { const b = el(`<button type="button" class="${cls}" aria-label="${label}">${inline(words)}</button>`); b.addEventListener("click", act); return b; };

export const pieces = {
  board(box) {
    let v = [2, 0], found = new Set([4]);
    const { svg, u, at, under } = sheet(box, 8, "A dotted sheet with a square"), says = line(), list = el('<div class="board__list"></div>');
    const g = grip(svg, {
      cls: "board__grip", step: u, at: () => at(v), label: () => `The corner of the square, at ${v[0]}, ${v[1]}`,
      to: ([x, y]) => { const w = [x / u, -y / u].map((t) => Math.max(-4, Math.min(4, Math.round(t)))); if ((w[0] || w[1]) && w.join() !== v.join()) { (v = w); const n = v[0] ** 2 + v[1] ** 2; if (n <= 20) found.add(n); draw(); } },
    });
    const draw = () => {
      under.replaceChildren();
      const c = X.corners(v).map(at);
      area(under, c, "sheet__square"), c.forEach((p) => spot(under, p, 9, "sheet__corner"));
      g.draw();
      list.replaceChildren(...range(20, 1).map((n) => el(`<span class="${found.has(n) ? "board__got" : ""}">${n}</span>`)));
      say(says, X.saysBoard(v, found));
    };
    box.append(side(says, list));
    draw();
  },

  pattern(box) {
    let p = 7, n = 1;
    const { at, under, over } = sheet(box, 9, "A dotted sheet with a pattern of coloured dots"), says = line(), R = 9;
    const many = el('<div></div>');
    const draw = () => {
      under.replaceChildren(), over.replaceChildren();
      const good = X.survives(p, n), all = range(2 * R + 1, -R).flatMap((x) => range(2 * R + 1, -R).map((y) => [x, y])).filter((d) => X.coloured(p, n, d));
      if (good) {
        const [a, b] = X.nearest(p, n);
        for (const [x, y] of all) for (const [s, t] of [[a, b], [-b, a]]) if (Math.abs(x + s) <= R && Math.abs(y + t) <= R) seg(under, at([x, y]), at([x + s, y + t]), "sheet__line");
      }
      for (const [x, y] of all) spot(over, at([-y, x]), 14, `pattern__ring${X.coloured(p, n, [-y, x]) ? "" : " pattern__ring--off"}`);
      for (const d of all) spot(over, at(d), 8, "pattern__dot");
      say(says, X.saysPattern(p, n));
    };
    const load = () => { many.replaceChildren(slider("The number $n$", 0, p - 1, 1, n, (v) => ((n = v), draw()))); draw(); };
    box.append(side(choice(X.moduli.map((v) => [v, `$p = ${v}$`]), p, (v) => ((p = v), (n = 1), load())), many, says));
    load();
  },

  nest(box) {
    let c = X.cells[0], v = [2, 0], found = new Set();
    const { svg, u, at, under } = sheet(box, 12, "A dotted sheet with askew cells and a square on their corners"), says = line();
    const g = grip(svg, {
      cls: "nest__grip", step: u, at: () => at(X.on(c, v)), label: () => `The corner of the square, at ${X.on(c, v).join(", ")}`,
      to: ([x, y]) => {
        const s = x / u, t = -y / u, m = c[0] ** 2 + c[1] ** 2, w = [(c[0] * s + c[1] * t) / m, (c[0] * t - c[1] * s) / m];
        let q = w.map(Math.round);
        const near = X.on(c, q), now = X.on(c, v);
        // an arrow key moves by one dot, which may be less than half a cell: then go to the neighbour in this direction
        if (q.join() === v.join() && Math.abs(Math.hypot(s - now[0], t - now[1]) - 1) < 1e-6 && !svg.querySelector(".held")) q = [[1, 0], [-1, 0], [0, 1], [0, -1]].map((e) => [v[0] + e[0], v[1] + e[1]]).sort((e, f) => Math.hypot(...X.on(c, e).map((z, i) => z - now[i] - 9 * ([s, t][i] - now[i]))) - Math.hypot(...X.on(c, f).map((z, i) => z - now[i] - 9 * ([s, t][i] - now[i]))))[0];
        if ((!q[0] && !q[1]) || q.join() === v.join() || Math.hypot(...X.on(c, q)) > 8.7 || !near) return;
        v = q;
        const e = X.on(c, v);
        if (e[0] ** 2 + e[1] ** 2 === 65) found.add(X.position(e));
        draw();
      },
    });
    const draw = () => {
      under.replaceChildren();
      const K = 14, L = 26;
      for (const k of range(2 * L + 1, -L)) seg(under, at(X.on(c, [k, -L])), at(X.on(c, [k, L])), "nest__paper"), seg(under, at(X.on(c, [-L, k])), at(X.on(c, [L, k])), "nest__paper");
      const q = X.corners(X.on(c, v)).map(at);
      area(under, q, "sheet__square"), q.forEach((p) => spot(under, p, 9, "sheet__corner"));
      g.draw(), say(says, X.saysNest(c, v, found)), void K;
    };
    const pick = choice(X.cells.map((w) => [w, `Cell $(${w[0]}, ${w[1]})$`]), c, (w) => ((c = w), (v = [1, 0]), draw()));
    box.append(side(pick, says));
    draw();
  },

  crate(box) {
    let k = 0, sign = range(3).map(() => [1, 1, 1]), view = 25;
    const svg = picture(box, "-300 -300 600 600", "A box with three edges"), says = line(), table = el('<div class="table table--3"></div>');
    const A = () => X.crates[k].sizes.map((r, i) => r.map((x, j) => x * sign[i][j]));
    const flat = ([x, y, z]) => { const t = (view * Math.PI) / 180, a = x * Math.cos(t) - y * Math.sin(t), b = x * Math.sin(t) + y * Math.cos(t); return [a, -z * 0.9 + b * 0.42]; };
    const draw = () => {
      svg.replaceChildren();
      const B = A(), e = X.crates[k].edge, u = 106 / e, sum = (s) => range(3).map((j) => B.reduce((t, r, i) => t + (s[i] - 0.5) * r[j], 0)), P = (s) => flat(sum(s)).map((x) => x * u);
      const good = X.cube(B), all = range(8).map((n) => [n & 1, (n >> 1) & 1, n >> 2]);
      for (const s of all) for (const i of range(3)) if (!s[i]) { const t = s.map((x, j) => (j === i ? 1 : x)); seg(svg, P(s).map((x) => x * 1.7), P(t).map((x) => x * 1.7), `crate__edge${s.every((x) => !x) ? ` crate__edge--${i}` : ""}${good ? " crate__edge--good" : ""}`); }
      for (const s of all) spot(svg, P(s).map((x) => x * 1.7), 8, "crate__corner");
      table.replaceChildren(...B.flatMap((r, i) => r.map((x, j) => cell(`$${x}$`, `Edge ${i + 1}, number ${j + 1}`, `table__cell table__row--${i}`, () => ((sign[i][j] *= -1), keep(table, draw))))));
      say(says, X.saysCrate(B));
    };
    box.append(side(choice(X.crates.map((c, i) => [i, `Length $${c.edge}$`]), 0, (i) => ((k = i), (sign = range(3).map(() => [1, 1, 1])), draw())), says, table, slider("Walk around it", 0, 180, 1, view, (v) => ((view = v), draw()))));
    draw();
  },

  turned(box) {
    let p = 1, q = 4;
    const R = 10, { u, at, over } = sheet(box, R, "Two dotted sheets, one turned"), says = line();
    const draw = () => {
      over.replaceChildren();
      const [a, b, c] = X.turnBy(p, q);
      for (const x of range(29, -14)) for (const y of range(29, -14)) {
        const e = [(a * x - b * y) / c, (b * x + a * y) / c];
        if (Math.max(...e.map(Math.abs)) > R + 0.2) continue;
        const hit = X.meets([a, b, c], [x, y]);
        spot(over, at(e), hit ? 9 : 4, hit ? "turned__hit" : "turned__dot");
      }
      say(says, X.saysTurned(p, q)), void u;
    };
    box.append(side(slider("The number $p$", 1, 6, 1, p, (v) => ((p = v), draw())), slider("The number $q$", 1, 6, 1, q, (v) => ((q = v), draw())), says));
    draw();
  },

  signs(box) {
    let s = range(4).map(() => [1, 1, 1, 1]);
    const says = line(), table = el('<div class="table table--4"></div>');
    const draw = () => {
      table.replaceChildren(...X.letters.flatMap((r, i) => [...r].map((x, j) => cell(`$${s[i][j] < 0 ? "-" : ""}${x}$`, `Row ${i + 1}, place ${j + 1}`, `table__cell table__letter--${x}${s[i][j] < 0 ? " table__cell--minus" : ""}`, () => ((s[i][j] *= -1), keep(table, draw))))));
      say(says, X.saysSigns(s));
    };
    box.append(side(says, table, buttons([["Begin again", () => ((s = range(4).map(() => [1, 1, 1, 1])), draw())]])));
    draw();
  },

  exchange(box) {
    let k = 0, Y = X.begin(X.sixes[0]), done = 0, sums = new Map();
    const table = el('<div class="exchange__cube"></div>'), left = el('<div class="exchange__row"></div>'), right = el('<div class="exchange__row"></div>'), says = line(), got = el('<div class="exchange__got"></div>'), now = el('<div class="exchange__now"></div>');
    const load = (i) => ((k = i), (Y = X.begin(X.sixes[k])), (done = 0), (sums = new Map()), draw());
    const go = (sign) => () => { Y = X.exchange(Y, done, sign), done++; if (done === 4) { const t = X.sumOf(X.sixes[k].n, X.last(Y)); sums.set(t, 1); } draw(); };
    const act = buttons([["$y = z$", go(1)], ["$y = -z$", go(-1)], ["Begin again", () => ((Y = X.begin(X.sixes[k])), (done = 0), draw())]]);
    const draw = () => {
      const { n, A } = X.sixes[k];
      table.replaceChildren(...A.flat().map((x) => el(`<span>${inline(`$${x}$`)}</span>`)));
      const term = (t, off) => el(`<span class="${off ? "exchange__off" : ""}">${inline(`$${t}$`)}</span>`);
      left.replaceChildren(...range(6).map((i) => term(`y_${i + 1}^2`, i < done)));
      right.replaceChildren(...range(6).map((i) => term(i < 4 ? `z_${i + 1}^2` : `${n}\\,x_${i + 1}^2`, i < done)));
      act.children[0].disabled = done === 4 || !X.allowed(Y, done, 1), act.children[1].disabled = done === 4 || !X.allowed(Y, done, -1);
      now.replaceChildren(...(done === 4 ? [4, 5] : [done]).map((j) => { const row = el('<div class="exchange__line"></div>'); row.append(...X.terms(n, Y, j).map((t, i) => el(`<span>${inline(`$${i ? "" : `y_${j + 1} = `}${t}$`)}</span>`))); return row; }));
      say(says, X.saysExchange(X.sixes[k], Y, done));
      got.replaceChildren(el(`<p class="quiet">${sums.size ? "Found so far, in the order in which the two squares came" : "The sums that you find are kept here."}</p>`), ...[...sums.keys()].map((t) => el(`<span>${inline(`$${t}$`)}</span>`)));
    };
    box.append(side(choice(X.sixes.map((c, i) => [i, `$n = ${c.n}$`]), 0, load), table), side(left, el('<p class="exchange__is">is equal to</p>'), right, now, act, says, got));
    draw();
  },

  pack(box) {
    let A = [...X.ready, ...range(3).map(() => range(7).map(() => 0))];
    const says = line(), table = el('<div class="pack__table"></div>');
    const draw = () => {
      table.replaceChildren(...A.flatMap((r, i) => [el(`<i>${i + 1}</i>`), ...r.map((x, j) => { if (i < 4) return el(`<span class="${x ? "pack__on" : ""}">${x}</span>`); return cell(`${x}`, `Card ${i + 1}, picture ${j + 1}`, x ? "pack__on" : "", () => ((A = A.map((s, l) => (l === i ? s.map((y, m) => (m === j ? 1 - y : y)) : s))), keep(table, draw))); })]));
      say(says, X.saysPack(A));
    };
    box.append(side(says, table, buttons([["Begin again", () => ((A = [...X.ready, ...range(3).map(() => range(7).map(() => 0))]), draw())]])));
    draw();
  },

  weigh(box) {
    let k = 4, A = range(4).map((i) => range(4).map((j) => (i === j ? 1 : 0)));
    const says = line(), table = el('<div class="weigh__table"></div>'), next = { 0: 1, 1: -1, "-1": 0 }, word = { 0: "beside", 1: "left", "-1": "right" }, thing = "ABCD";
    const draw = () => {
      table.style.setProperty("--n", k);
      const v = X.variances(A);
      table.replaceChildren(el("<i></i>"), ...range(k).map((j) => el(`<b>${thing[j]}</b>`)),
        ...A.flatMap((r, i) => [el(`<i>${i + 1}</i>`), ...r.map((x, j) => cell(word[x], `Weighing ${i + 1}, thing ${thing[j]}: ${word[x]}`, `weigh__cell weigh__cell--${word[x]}`, () => { A[i][j] = next[x]; draw(); table.querySelectorAll("button")[i * k + j].focus({ preventScroll: true }); }))]),
        el("<i></i>"), ...range(k).map((j) => el(`<span class="weigh__var${v && X.same(v[j], X.F(1, k)) ? " weigh__var--best" : ""}">${inline(v ? `$${X.tex(v[j])}$` : "$?$")}</span>`)));
      say(says, X.saysWeigh(A));
    };
    const alone = (n) => ((k = n), (A = range(n).map((i) => range(n).map((j) => (i === j ? 1 : 0)))), draw());
    box.append(side(choice([[2, "Two things"], [3, "Three things"], [4, "Four things"]], 4, alone), says, table));
    draw();
  },
};
