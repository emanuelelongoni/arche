import { inline, el, S, picture, line, buttons, choice, slider } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const note = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  survey(box) {
    let n = 12, d = 4;
    const says = line(), art = picture(box, "0 0 640 190", "All shares that are possible, near the printed one");
    const X = (x) => ((x - 0.4) / 0.1) * 640, Y = 110;
    const draw = () => {
      const [, lo, hi] = m.PRINT[d], a = X(lo / 20000), b = X(hi / 20000), good = m.fits(n, d);
      art.replaceChildren();
      S("rect", { x: a - Math.max(0, (4 - (b - a)) / 2), y: 30, width: Math.max(4, b - a), height: 110, class: "survey__band" }, art);
      S("line", { x1: 0, x2: 640, y1: Y, y2: Y, class: "survey__line" }, art);
      for (const t of [41, 43, 45, 47, 49]) note({ x: X(t / 100), y: 176, class: "survey__name" }, `${t} %`, art);
      for (let k = Math.ceil(0.4 * n); k <= 0.5 * n; k++) S("line", { x1: X(k / n), x2: X(k / n), y1: Y - 52, y2: Y + 16, class: `survey__mark${good.includes(k) ? " survey__mark--in" : ""}` }, art);
      say(says, m.surveySay(n, d));
    };
    box.prepend(choice([2, 3, 4].map((v) => [v, `$${m.PRINT[v][0]}$ per cent`]), d, (v) => ((d = v), draw())), slider("People", 1, 100, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  cone(box) {
    let lo = 62, gap = 3;
    const says = line(), art = picture(box, "0 0 640 560", "Points with whole coordinates, and a beam of light from the corner"), U = 29, X = (q) => 50 + U * q, Y = (p) => 520 - U * p;
    const draw = () => {
      const hi = lo + gap, [p, q] = m.simplest(lo, hi);
      art.replaceChildren();
      S("polygon", { points: [[0, 0], [30, (30 * lo) / 100], [30, (30 * hi) / 100]].map(([a, b]) => `${X(a)},${Y(b)}`).join(" "), class: "cone__beam" }, art);
      const inside = new Set(m.lit(lo, hi, 20, 17).map(String));
      for (let a = 1; a <= 20; a++) for (let b = 1; b <= 17; b++) { const on = inside.has(`${b},${a}`), first = a === q && b === p; S("circle", { cx: X(a), cy: Y(b), r: first ? 10 : on ? 7 : 3, class: `cone__dot${first ? " cone__dot--first" : on ? " cone__dot--lit" : ""}` }, art); }
      S("line", { x1: X(0), x2: 640, y1: Y(0), y2: Y(0), class: "cone__axis" }, art), S("line", { x1: X(0), x2: X(0), y1: Y(0), y2: 0, class: "cone__axis" }, art);
      for (const t of [5, 10, 15]) note({ x: X(t), y: Y(0) + 30, class: "cone__name" }, t, art), note({ x: X(0) - 24, y: Y(t) + 7, class: "cone__name" }, t, art);
      say(says, m.coneSay(lo, hi));
    };
    box.prepend(slider("Lower edge", 10, 190, 1, lo, (v) => ((lo = v), draw())), slider("Width", 1, 30, 1, gap, (v) => ((gap = v), draw())), says);
    draw();
  },

  clock(box) {
    let r = m.HIDDEN[0], b = 1;
    const says = line(), art = picture(box, "0 0 560 440", "A clock with 1009 hours and a hand that jumps"), R = 180;
    const at = (x, s) => [280 + s * Math.sin((2 * Math.PI * x) / m.M), 220 - s * Math.cos((2 * Math.PI * x) / m.M)];
    const jumps = slider("Jumps", 1, m.N, 1, b, (v) => ((b = v), draw()));
    const draw = () => {
      art.replaceChildren();
      const [x1, y1] = at(-m.N, R), [x2, y2] = at(m.N, R);
      S("path", { d: `M280 220 L${x1} ${y1} A${R} ${R} 0 0 1 ${x2} ${y2} Z`, class: "clock__top" }, art);
      S("circle", { cx: 280, cy: 220, r: R, class: "clock__ring" }, art);
      note({ x: 280, y: 26, class: "clock__name" }, "0", art);
      for (let i = 1; i < b; i++) { const [x, y] = at(r * i, R); S("circle", { cx: x, cy: y, r: 5, class: "clock__old" }, art); note({ x: at(r * i, R + 22)[0], y: at(r * i, R + 22)[1] + 6, class: "clock__small" }, i, art); }
      const near = Math.abs(m.hand(r, b)) <= m.N, [x, y] = at(r * b, R);
      S("line", { x1: 280, y1: 220, x2: x, y2: y, class: `clock__hand${near ? " clock__hand--near" : ""}` }, art), S("circle", { cx: x, cy: y, r: 10, class: `clock__dot${near ? " clock__dot--near" : ""}` }, art);
      say(says, m.clockSay(r, b));
    };
    box.prepend(choice(m.HIDDEN.map((v) => [v, `$r = ${v}$`]), r, (v) => ((r = v), draw())), jumps, says);
    draw();
  },

  inverse(box) {
    let a = 7, i = 0;
    const says = line(), out = el('<div class="inverse__out"></div>');
    const draw = () => {
      const last = m.lastSteps(a), first = m.firstSteps(a);
      const row = (words, cells) => `<div class="inverse__row"><p>${words}</p>${cells.map((c, j) => `<div class="inverse__cell${j > i ? " inverse__cell--not" : ""}">${j > i ? "" : c}</div>`).join("")}</div>`;
      out.innerHTML = row("Digits from the right", last.map(([x, k]) => `…<b>${`${x}`.padStart(k, "0")}</b>`)) + row("Digits from the left", first.map((x) => { const n = m.agree(x, a), s = x.toFixed(9).replace(/0+$/, ""); return `0.<b>${s.slice(2, 2 + n)}</b>${s.slice(2 + n)}${s.length > 10 ? "…" : ""}`; }));
      say(says, m.inverseSay(a, i));
    };
    box.append(choice([3, 7, 9, 11, 13].map((v) => [v, `$\\frac1{${v}}$`]), a, (v) => ((a = v), (i = 0), draw())), buttons([["One step", () => ((i = Math.min(3, i + 1)), draw())], ["From the beginning", () => ((i = 0), draw())]]), says, out);
    draw();
  },

  two(box) {
    let n = 1;
    const says = line(), art = picture(box, "0 0 640 300", "The distance from four thirds, and the number of sevens");
    const draw = () => {
      art.replaceChildren();
      const X = (x) => 20 + ((x - 0.95) / 0.5) * 280;
      S("line", { x1: 10, x2: 310, y1: 250, y2: 250, class: "two__line" }, art);
      S("line", { x1: X(4 / 3), x2: X(4 / 3), y1: 20, y2: 260, class: "two__home" }, art);
      note({ x: X(4 / 3), y: 288, class: "two__name" }, "4/3", art), note({ x: X(1), y: 288, class: "two__name" }, "1", art), note({ x: 490, y: 288, class: "two__name" }, "sevens in S + 4/3", art);
      for (let i = 0; i <= n; i++) {
        const h = m.home(i), y = 240 - i * 21;
        S("circle", { cx: X(h.value), cy: y, r: i === n ? 9 : 5, class: `two__dot${i === n ? " two__dot--now" : ""}` }, art);
        for (let j = 0; j < h.plus; j++) S("rect", { x: 350 + j * 22, y: y - 8, width: 18, height: 16, class: `two__seven${i === n ? " two__seven--now" : ""}` }, art);
      }
      say(says, m.twoSay(n));
    };
    box.prepend(slider("Terms after the $1$", 0, 10, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  guess(box) {
    let w = 0, d = 2;
    const says = line(), out = el('<div class="guess__out"></div>');
    const draw = () => {
      const p = m.pass(w, d);
      out.replaceChildren(...p.slice(0, 8).map((e) => el(`<div>${inline(`$${m.equation(e)}$`)}</div>`)));
      if (p.length > 8) out.append(el(`<div class="guess__more">and ${p.length - 8} more</div>`));
      say(says, m.guessSay(w, d));
    };
    box.append(choice([[0, "First number"], [1, "Second"], [2, "Third"]], w, (v) => ((w = v), draw())), slider("Digits shown", 2, 9, 1, d, (v) => ((d = v), draw())), says, out);
    draw();
  },

  carry(box) {
    let i = 0, k = 1;
    const says = line(), out = el('<div class="carry__out"></div>');
    const sign = (x) => (x < 0 ? `$\\bar{${-x}}$` : `$${x}$`);
    const draw = () => {
      const row = (words, before, cells, cls = "") => `<div class="carry__row${cls}"><p>${words}</p><div class="carry__whole">${before === null ? "" : inline(sign(before))}.</div>${Array.from({ length: m.PLACES }, (_, j) => `<div class="carry__cell">${j < cells.length ? inline(sign(cells[j])) : ""}</div>`).join("")}</div>`;
      const [x, y] = [m.usual(m.PAIRS[i][0], k), m.usual(m.PAIRS[i][1], k)], c = [...m.certain(i, k)].map(Number), s = m.signedKnown(i, k);
      out.innerHTML = row("Usual", 0, x) + row("", 0, y) + row("Sum", c.length ? c[0] : null, c.slice(1), " carry__row--sum") + row("Signed", 0, m.signed(m.PAIRS[i][0], k)) + row("", 0, m.signed(m.PAIRS[i][1], k)) + row("Sum", s[0], s.slice(1), " carry__row--sum");
      say(says, m.carrySay(i, k));
    };
    box.append(choice(m.PAIRS.map((p, j) => [j, `$${p[2]}$`]), i, (v) => ((i = v), draw())), slider("Digits read", 1, m.PLACES, 1, k, (v) => ((k = v), draw())), says, out);
    draw();
  },
};
