import { inline, S, picture, line, choice, slider } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const note = (at, words, parent) => (S("text", at, parent).textContent = words);
const neg = (x) => `${x}`.replace("-", "−");

export const pieces = {
  powers(box) {
    let i = 0, n = 2;
    const says = line(), art = picture(box, "0 0 640 300", "The distance of each power from the nearest whole number");
    const draw = () => {
      art.replaceChildren();
      const X = (k) => 40 + (k - 1) * 30, Y = (e) => 140 - e * 220;
      S("line", { x1: 20, y1: 140, x2: 630, y2: 140, class: "powers__line" }, art);
      for (const e of [0.5, -0.5]) S("line", { x1: 20, y1: Y(e), x2: 630, y2: Y(e), class: "powers__edge" }, art);
      for (let k = 1; k <= 20; k++) { const { rest } = m.power(m.BASES[i][1], k); S("line", { x1: X(k), y1: 140, x2: X(k), y2: Y(rest), class: "powers__stem" }, art); S("circle", { cx: X(k), cy: Y(rest), r: k === n ? 10 : 6, class: `powers__dot${k === n ? " powers__dot--now" : ""}` }, art); if (k % 5 === 0 || k === 1) note({ x: X(k), y: 286, class: "powers__name" }, k, art); }
      say(says, m.powerSay(i, n));
    };
    box.prepend(choice(m.BASES.map(([name], j) => [j, `$${name}$`]), i, (v) => ((i = v), draw())), slider("Exponent", 1, 20, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  disc(box) {
    let i = 2, n = 1;
    const says = line(), art = picture(box, "0 0 460 400", "The circle with the radius 1 and the powers of the companions");
    const draw = () => {
      const K = 115, P = ([a, b]) => [230 + K * a, 200 - K * b], rest = m.solutions(m.EQUATIONS[i]).slice(1);
      art.replaceChildren();
      S("line", { x1: 10, y1: 200, x2: 450, y2: 200, class: "disc__axis" }, art); S("line", { x1: 230, y1: 10, x2: 230, y2: 390, class: "disc__axis" }, art);
      S("circle", { cx: 230, cy: 200, r: K, class: "disc__circle" }, art); note({ x: 230 + K + 8, y: 222, class: "disc__name" }, 1, art);
      const inside = ([x, y]) => x > 6 && x < 454 && y > 6 && y < 394;
      for (const z of rest) { const path = Array.from({ length: n }, (_, k) => P(m.cpow(z, k + 1))).filter(inside); path.forEach(([x, y], k) => S("circle", { cx: x, cy: y, r: 4, class: "disc__past" }, art)); const now = P(m.cpow(z, n)); if (inside(now)) S("circle", { cx: now[0], cy: now[1], r: 9, class: "disc__now" }, art); }
      say(says, m.discSay(i, n));
    };
    box.prepend(choice(m.EQUATIONS.map((c, j) => [j, `$${m.tex(c)}$`]), i, (v) => ((i = v), draw())), slider("Exponent", 1, 20, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  golden(box) {
    let N = 6;
    const says = line(), art = picture(box, "0 0 640 150", "The places of the golden base with beads"), top = 8, low = -8, X = (k) => 24 + (top - k) * 37;
    const draw = () => {
      const { list } = m.greedy(N);
      art.replaceChildren();
      S("circle", { cx: X(0) + 18.5, cy: 70, r: 4, class: "golden__point" }, art);
      for (let k = top; k >= low; k--) { const on = list.includes(k); S("circle", { cx: X(k), cy: 50, r: 15, class: `golden__place${on ? " golden__place--on" : ""}` }, art); note({ x: X(k), y: 57, class: `golden__digit${on ? " golden__digit--on" : ""}` }, on ? 1 : 0, art); if (k % 2 === 0) { const t = S("text", { x: X(k), y: 110, class: "golden__name" }, art); t.append("φ"); const u = S("tspan", { dy: -8, class: "golden__up" }, t); u.textContent = neg(k); } }
      say(says, m.goldenSay(N));
    };
    box.prepend(slider("Number", 1, 50, 1, N, (v) => ((N = v), draw())), says);
    draw();
  },

  room(box) {
    let left = -15, len = 15;
    const says = line(), art = picture(box, "0 0 640 420", "The families that lie completely in the interval"), X = (x) => 320 + x * 118;
    const draw = () => {
      const a = left / 10, L = len / 10, f = m.inRoom(a, L);
      art.replaceChildren();
      S("rect", { x: X(a), y: 8, width: 118 * L, height: 378, class: "room__room" }, art);
      for (let x = -2; x <= 2; x++) { S("line", { x1: X(x), y1: 8, x2: X(x), y2: 386, class: "room__tick" }, art); note({ x: X(x), y: 410, class: "room__name" }, neg(x), art); }
      f.forEach((r, i) => { const y = 24 + i * 20.5; if (r.length > 1) S("line", { x1: X(r[0]), y1: y, x2: X(r.at(-1)), y2: y, class: "room__string" }, art); for (const x of r) S("circle", { cx: X(x), cy: y, r: 7, class: "room__member" }, art); });
      say(says, m.roomSay(a, L));
    };
    const one = (name, from, to, v, text, set) => { const s = slider(text(v), from, to, 1, v, (w) => { set(w); say(s.querySelector("span"), text(w)); draw(); }); return s; };
    box.prepend(one("left", -25, -15, left, (v) => `Left end $${m.show(v / 10)}$`, (v) => (left = v)), one("length", 10, 40, len, (v) => `Length $${m.show(v / 10)}$`, (v) => (len = v)), says);
    draw();
  },

  halves(box) {
    let i = 6;
    const says = line(), art = picture(box, "0 0 640 420", "The parts after the point of the powers");
    const draw = () => {
      art.replaceChildren();
      S("rect", { x: 50, y: 10, width: 560, height: 380, class: "halves__field" }, art); S("line", { x1: 330, y1: 10, x2: 330, y2: 390, class: "halves__middle" }, art);
      for (const [x, w] of [[50, 0], [330, "1/2"], [610, 1]]) note({ x, y: 412, class: "halves__name" }, w, art);
      for (let n = 1; n <= m.ROWS; n++) { const y = 10 + (n - 0.5) * 9.5; S("circle", { cx: 50 + 560 * m.part(i, n), cy: y, r: 5, class: "halves__dot" }, art); if (n % 10 === 0) note({ x: 28, y: y + 6, class: "halves__name" }, n, art); }
      say(says, m.halvesSay(i));
    };
    box.prepend(choice(m.HALVES.map((j) => [j, `$${m.BASES[j][0]}$`]), i, (v) => ((i = v), draw())), says);
    draw();
  },
};
