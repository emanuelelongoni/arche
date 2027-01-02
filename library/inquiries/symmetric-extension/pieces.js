import { inline, el, S, picture, line, buttons, choice, slider } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const note = (at, words, parent) => (S("text", at, parent).textContent = words);
const short = (x) => m.show(x, 2).replace("-", "−");

export const pieces = {
  roots(box) {
    let s = 2, at = 1;
    const says = line(), art = picture(box, "0 0 640 230", "The number line with the three roots and arrows from each to the next"), X = (x) => 260 + 46 * x, Y = 150;
    const draw = () => {
      const r = m.rootsOf(s);
      art.replaceChildren();
      S("line", { x1: 0, x2: 640, y1: Y, y2: Y, class: "roots__line" }, art);
      for (let i = -5; i <= 8; i++) { S("line", { x1: X(i), x2: X(i), y1: Y - 6, y2: Y + 6, class: "roots__line" }, art); note({ x: X(i), y: Y + 36, class: `roots__name${i % 2 ? " roots__name--odd" : ""}` }, `${i}`.replace("-", "−"), art); }
      r.forEach((x, i) => {
        const to = X(r[(i + 2) % 3]), from = X(x), high = Math.min(125, 22 + Math.abs(to - from) * 0.42), way = Math.sign(to - from);
        S("path", { d: `M${from} ${Y - 13} C${from + (to - from) * 0.15} ${Y - 13 - high}, ${to - (to - from) * 0.15} ${Y - 13 - high}, ${to} ${Y - 15}`, class: "roots__arrow" }, art);
        S("path", { d: `M${to - 7} ${Y - 26} L${to} ${Y - 14} L${to + 7} ${Y - 26}`, class: "roots__arrow", "data-way": way }, art);
      });
      r.forEach((x, i) => S("circle", { cx: X(x), cy: Y, r: i === at ? 12 : 8, class: `roots__dot${i === at ? " roots__dot--here" : ""}` }, art));
      say(says, m.rootsSay(s, r[at]));
    };
    box.prepend(slider("$s$", -4, 7, 1, s, (v) => ((s = v), draw())), buttons([["Press the button", () => ((at = (at + 2) % 3), draw())]]), says);
    draw();
  },

  press(box) {
    const k = [1, 1, 1, 0], says = line(), word = el('<p class="press__word"></p>'), row = el('<div class="press__row"></div>'), out = el('<div class="press__out"></div>');
    const draw = () => {
      const r = m.run(k);
      say(word, r.dead ? "No button" : `The button is $\\displaystyle x \\mapsto ${m.button(k)}$.`);
      say(says, m.pressSay(k));
      out.replaceChildren(...Array.from({ length: 8 }, (_, i) => {
        const home = !r.dead && r.home && i % r.home === 0;
        const c = el(`<div class="press__cell${home ? " press__cell--home" : ""}"><small>${i}</small><p></p></div>`);
        if (!r.dead) say(c.querySelector("p"), `$${m.fraction(r.row[i] ?? r.row[i % r.home])}$`);
        return c;
      }));
    };
    ["a", "b", "c", "d"].forEach((n, i) => {
      const one = slider(`$${n} = ${k[i]}$`, -4, 4, 1, k[i], (v) => { k[i] = v; say(one.querySelector("span"), `$${n} = ${v}$`); draw(); });
      row.append(one);
    });
    box.append(row, word, says, out);
    draw();
  },

  star(box) {
    let n = 3, deg = 11;
    const says = line(), art = picture(box, "0 0 640 330", "Lines through a point above the number line"), U = 105, Y = 270;
    const draw = () => {
      const { p, h } = m.STARS[n], X = (x) => 320 + U * (x - p), top = Y - U * h;
      art.replaceChildren();
      S("line", { x1: 0, x2: 640, y1: Y, y2: Y, class: "star__line" }, art);
      for (let i = -3; i <= 3; i++) { S("line", { x1: X(i), x2: X(i), y1: Y - 6, y2: Y + 6, class: "star__line" }, art); note({ x: X(i), y: Y + 44, class: "star__name" }, `${i}`.replace("-", "−"), art); }
      for (let i = n - 1; i >= 0; i--) {
        const a = ((deg + (i * 180) / n) * Math.PI) / 180, dx = 900 * Math.sin(a), dy = 900 * Math.cos(a);
        S("line", { x1: 320 - dx, y1: top - dy, x2: 320 + dx, y2: top + dy, class: `star__ray${i ? "" : " star__ray--first"}` }, art);
      }
      for (const x of m.met(n, deg)) if (Math.abs(X(x) - 320) < 330) S("circle", { cx: X(x), cy: Y, r: 8, class: "star__hit" }, art);
      S("circle", { cx: 320, cy: top, r: 9, class: "star__centre" }, art), note({ x: 342, y: top - 12, class: "star__name star__name--p" }, "P", art);
      say(says, m.starSay(n, deg));
    };
    box.prepend(choice([2, 3, 4, 6].map((v) => [v, `$${v}$ lines`]), n, (v) => ((n = v), draw())), slider("Turn", -90, 90, 1, deg, (v) => ((deg = v), draw())), says);
    draw();
  },

  six(box) {
    let deg = 33;
    const says = line(), art = picture(box, "0 0 640 420", "The number line bent into a circle, with six numbers on it"), R = 150;
    const at = (x, r = R) => [320 + r * Math.sin(m.angle(x)), 210 + r * Math.cos(m.angle(x))];
    const draw = () => {
      const x = m.fromAngle(deg), [a, b] = m.six(x);
      art.replaceChildren();
      S("circle", { cx: 320, cy: 210, r: R, class: "six__ring" }, art);
      for (const [v, w] of [[0, "0"], [1, "1"], [Infinity, "∞"], [0.5, "½"], [2, "2"], [-1, "−1"]]) { const [p, q] = at(v, R + 9), [u, t] = at(v, R - 9), [c, d] = at(v, R + 34); S("line", { x1: p, y1: q, x2: u, y2: t, class: "six__tick" }, art); note({ x: c, y: d + 8, class: "six__name" }, w, art); }
      for (const [tri, cls] of [[a, "one"], [b, "two"]]) S("polygon", { points: tri.map((v) => at(v).join()).join(" "), class: `six__tri six__tri--${cls}` }, art);
      for (const [tri, cls] of [[b, "two"], [a, "one"]]) tri.forEach((v, i) => { const [p, q] = at(v); S("circle", { cx: p, cy: q, r: cls === "one" && !i ? 12 : 8, class: `six__dot six__dot--${cls}` }, art); });
      say(says, m.sixSay(x));
    };
    box.prepend(slider("$x$", -117, 177, 3, deg, (v) => ((deg = v % 120 === 60 || v % 120 === -60 ? v + 1 : v), draw())), says);
    draw();
  },

  primes(box) {
    let s = 1, w = 10;
    const says = line(), art = picture(box, "0 0 640 560", "A table of the whole numbers with the primes marked");
    const draw = () => {
      const W = 640 / 16, H = 560 / 17;
      art.replaceChildren();
      for (let n = 1; n <= m.TOP; n++) {
        const x = ((n - 1) % w) * W + (640 - w * W) / 2, y = Math.floor((n - 1) / w) * H, prime = m.isPrime(n), cls = !prime ? "" : ` primes__cell--${m.comes(s, n) ? "comes" : "never"}${m.bad(s) % n === 0 ? " primes__cell--own" : ""}`;
        const g = S("g", {}, art);
        S("rect", { x: x + 2, y: y + 2, width: W - 4, height: H - 4, class: `primes__cell${cls}` }, g);
        if (prime) note({ x: x + W / 2, y: y + H / 2 + 7, class: `primes__name${m.comes(s, n) ? " primes__name--on" : ""}` }, n, g);
      }
      say(says, m.primesSay(s, w));
    };
    box.prepend(choice([1, 0, -1].map((v) => [v, `$s = ${v}$`]), s, (v) => ((s = v), draw())), slider("Width of the table", 6, 16, 1, w, (v) => ((w = v), draw())), says);
    draw();
  },

  square(box) {
    let k = 0;
    const says = line(), art = picture(box, "0 0 560 560", "The curve, the slanted line and the path between them"), U = 80, X = (x) => 280 + U * x, Y = (y) => 280 - U * y;
    const draw = () => {
      const { c, roots } = m.round3(k);
      art.replaceChildren();
      S("line", { x1: 0, x2: 560, y1: 280, y2: 280, class: "square__axis" }, art), S("line", { x1: 280, x2: 280, y1: 0, y2: 560, class: "square__axis" }, art);
      S("line", { x1: 0, y1: 560, x2: 560, y2: 0, class: "square__slant" }, art);
      const pts = [];
      for (let x = -3.5; x <= 3.5001; x += 0.05) pts.push([X(x), Y(x * x + c)]);
      S("polyline", { points: pts.map((p) => p.map((v) => v.toFixed(1)).join()).join(" "), class: "square__curve" }, art);
      const way = roots.flatMap((a, i) => { const b = roots[(i + 1) % 3]; return [[X(a), Y(a)], [X(a), Y(b)], [X(b), Y(b)]]; });
      S("polygon", { points: way.map((p) => p.join()).join(" "), class: "square__path" }, art);
      for (const a of roots) S("circle", { cx: X(a), cy: Y(a), r: 9, class: "square__dot" }, art);
      say(says, m.squareSay(k));
    };
    box.prepend(slider("$t$", -10, 6, 1, k, (v) => ((k = v), draw())), says);
    draw();
  },
};
