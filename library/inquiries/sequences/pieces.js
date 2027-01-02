import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  receipt(box) {
    let t = m.ZERO.map((r) => [...r]), by = 1;
    const says = line(), art = picture(box, "0 0 640 400", "A table with the sums of its rows and columns");
    const W = 110, H = 84, X = (j) => 20 + W * j, Y = (i) => 20 + H * i;
    const draw = () => {
      const had = focused(box)?.dataset?.key, [r, c] = m.edge(t);
      art.replaceChildren();
      t.forEach((row, i) => row.forEach((v, j) => {
        const g = S("g", { "data-key": `${i} ${j}` }, art);
        S("rect", { x: X(j), y: Y(i), width: W - 6, height: H - 6, rx: 6, class: "receipt__cell" }, g);
        text({ x: X(j) + W / 2 - 3, y: Y(i) + 50, class: "receipt__n" }, m.minus(v), g);
        press(g, `Row ${i + 1}, column ${j + 1}: ${v}`, () => ((t[i][j] = Math.max(-99, Math.min(99, v + by))), draw()));
        if (had === `${i} ${j}`) g.focus();
      }));
      const sum = (x, y, old, now) => {
        S("rect", { x, y, width: W - 6, height: H - 6, rx: 6, class: old === now ? "receipt__sum" : "receipt__sum receipt__sum--off" }, art);
        text({ x: x + W / 2 - 3, y: y + 38, class: "receipt__n" }, old, art);
        text({ x: x + W / 2 - 3, y: y + 64, class: "receipt__now" }, old === now ? "" : `now ${m.minus(now)}`, art);
      };
      r.forEach((v, i) => sum(X(4) + 20, Y(i), m.OLD[0][i], v));
      c.forEach((v, j) => sum(X(j), Y(3) + 20, m.OLD[1][j], v));
      say(says, m.receiptSays(t));
    };
    box.prepend(choice([[1, "Add one"], [-1, "Take one away"]], 1, (v) => (by = v)), buttons([["Empty the table", () => ((t = m.ZERO.map((r) => [...r])), draw())]]), says);
    draw();
  },

  block(box) {
    let x = Array(8).fill(0), by = 1;
    const says = line(), art = picture(box, "0 0 760 500", "Two layers of four cells, and three tables of sums");
    const draw = () => {
      const had = focused(box)?.dataset?.key, F = m.faces(x);
      art.replaceChildren();
      for (const k of [0, 1]) {
        text({ x: 190 + 380 * k, y: 26, class: "block__name" }, `layer k = ${k + 1}`, art);
        for (const i of [0, 1]) for (const j of [0, 1]) {
          const at = m.cell(i, j, k), g = S("g", { "data-key": at }, art), X = 75 + 380 * k + 116 * j, Y = 42 + 100 * i;
          S("rect", { x: X, y: Y, width: 110, height: 94, rx: 6, class: "receipt__cell" }, g);
          text({ x: X + 55, y: Y + 58, class: "receipt__n" }, m.minus(x[at]), g);
          press(g, `i = ${i + 1}, j = ${j + 1}, k = ${k + 1}: ${x[at]}`, () => ((x[at] = Math.max(-9, Math.min(9, x[at] + by))), draw()));
          if (had === String(at)) g.focus();
        }
      }
      F.forEach((f, n) => {
        const X0 = 50 + 245 * n, [name, a, b] = [["X", "i", "j"], ["Y", "j", "k"], ["Z", "i", "k"]][n];
        text({ x: X0 + 85, y: 300, class: "block__name" }, `${name}(${a}, ${b})`, art);
        f.forEach((row, p) => row.forEach((v, q) => {
          const want = m.WANTED[n][p][q], X = X0 + 86 * q, Y = 314 + 86 * p;
          S("rect", { x: X, y: Y, width: 80, height: 80, rx: 6, class: v === want ? "receipt__sum" : "receipt__sum receipt__sum--off" }, art);
          text({ x: X + 40, y: Y + 42, class: "receipt__n" }, want, art);
          text({ x: X + 40, y: Y + 68, class: "receipt__now" }, v === want ? "" : `now ${m.minus(v)}`, art);
        }));
      });
      say(says, m.blockSays(x));
    };
    box.prepend(choice([[1, "Add one"], [-1, "Take one away"]], 1, (v) => (by = v)), buttons([["Empty the block", () => ((x = Array(8).fill(0)), draw())]]), says);
    draw();
  },

  gears(box) {
    let a = 6, b = 4, N = 0;
    const says = line(), art = picture(box, "0 0 760 400", "Two gears, and the pairs of positions that have occurred");
    const gear = (cx, cy, n, R, cls) => {
      const g = S("g", { transform: `translate(${cx} ${cy}) rotate(${((cls === "a" ? 1 : -1) * 360 * (N % n)) / n})` }, art);
      let d = "";
      for (let k = 0; k < n; k++) for (const [s, r] of [[-0.25, R], [-0.13, R + 15], [0.13, R + 15], [0.25, R]]) { const w = (2 * Math.PI * (k + s)) / n; d += `${d ? "L" : "M"}${(r * Math.sin(w)).toFixed(1)} ${(-r * Math.cos(w)).toFixed(1)}`; }
      S("path", { d: `${d}Z`, class: `gears__wheel gears__wheel--${cls}` }, g);
      S("circle", { cx: 0, cy: -R + 14, r: 8, class: "gears__mark" }, g);
      S("circle", { r: 9, class: "gears__axle" }, g);
    };
    const draw = () => {
      art.replaceChildren();
      const Ra = 8 * a, Rb = 8 * b, top = 200 - Rb - 12;
      gear(185, top, a, Ra, "a");
      gear(185, top + Ra + Rb + 24, b, Rb, "b");
      const seen = m.pairs(a, b, N), w = Math.min(36, 400 / a, 330 / b), x0 = 350, y0 = 40;
      for (let j = 0; j < b; j++) text({ x: x0 - 20, y: y0 + w * (j + 0.5) + 6, class: "gears__n" }, j, art);
      for (let i = 0; i < a; i++) {
        text({ x: x0 + w * (i + 0.5), y: y0 - 10, class: "gears__n" }, i, art);
        for (let j = 0; j < b; j++) S("rect", { x: x0 + w * i, y: y0 + w * j, width: w - 2, height: w - 2, class: `gears__pair${seen.has(`${i} ${j}`) ? " gears__pair--on" : ""}${N % a === i && N % b === j ? " gears__pair--now" : ""}` }, art);
      }
      say(says, m.gearsSay(a, b, N));
    };
    const turn = (k) => () => ((N = Math.min(999, N + k)), draw());
    box.prepend(slider("$m$, the teeth above", 3, 10, 1, a, (v) => ((a = v), (N = 0), draw())), slider("$n$, the teeth below", 3, 9, 1, b, (v) => ((b = v), (N = 0), draw())), buttons([["One step", turn(1)], ["Ten steps", turn(10)], ["From the beginning", () => ((N = 0), draw())]]), says);
    draw();
  },

  rule(box) {
    let r = [6, 0, 3], c = [5, 1, 3], rule = m.RULES[0];
    const says = line(), art = picture(box, "0 0 560 400", "An edge, and the table that the rule makes of it"), W = 120, H = 88;
    const draw = () => {
      const t = rule[1](r, c);
      art.replaceChildren();
      t.forEach((row, i) => row.forEach((v, j) => {
        S("rect", { x: 20 + W * j, y: 14 + H * i, width: W - 6, height: H - 6, rx: 6, class: "rule__cell" }, art);
        text({ x: 17 + W * (j + 0.5), y: 64 + H * i, class: "receipt__n" }, m.show(v), art);
      }));
      r.forEach((v, i) => { S("rect", { x: 410, y: 14 + H * i, width: W - 6, height: H - 6, rx: 6, class: "receipt__sum" }, art); text({ x: 467, y: 64 + H * i, class: "receipt__n" }, v, art); });
      c.forEach((v, j) => { S("rect", { x: 20 + W * j, y: 300, width: W - 6, height: H - 6, rx: 6, class: "receipt__sum" }, art); text({ x: 17 + W * (j + 0.5), y: 350, class: "receipt__n" }, v, art); });
      say(says, m.ruleSays(t));
    };
    box.prepend(choice(m.RULES.map((x) => [x, x[0]]), rule, (v) => ((rule = v), draw())), buttons([["Exchange the first two rows", () => ((r = m.swap(r)), draw())], ["Exchange the first two columns", () => ((c = m.swap(c)), draw())]]), says);
    draw();
  },

  nine(box) {
    let lines = [], from = null;
    const says = line(), art = picture(box, "0 0 520 440", "Nine points and up to three lines"), X = (k) => 130 + 130 * m.NINE[k][0], Y = (k) => 350 - 130 * m.NINE[k][1];
    const draw = () => {
      const had = focused(box)?.dataset?.key, on = m.caught(lines).map(String);
      art.replaceChildren();
      for (const [a, b] of lines) { const dx = X(b) - X(a), dy = Y(b) - Y(a), f = 900 / Math.hypot(dx, dy); S("line", { x1: X(a) - f * dx, y1: Y(a) - f * dy, x2: X(a) + f * dx, y2: Y(a) + f * dy, class: "nine__line" }, art); }
      m.NINE.forEach((p, k) => {
        const g = S("g", { "data-key": k }, art);
        S("circle", { cx: X(k), cy: Y(k), r: 44, class: "nine__far" }, g);
        S("circle", { cx: X(k), cy: Y(k), r: 15, class: `nine__dot${on.includes(String(p)) ? " nine__dot--on" : ""}${from === k ? " nine__dot--from" : ""}` }, g);
        press(g, `Point ${p[0]}, ${p[1]}`, () => {
          if (from === null) from = k;
          else { if (from !== k) { const l = m.name(from, k); if (!lines.some((o) => String(o) === String(l))) lines = [...lines, l].slice(-3); } from = null; }
          draw();
        });
        if (had === String(k)) g.focus();
      });
      say(says, m.nineSays(lines));
    };
    box.prepend(buttons([["Take all lines away", () => ((lines = []), (from = null), draw())]]), says);
    draw();
  },

  rooms(box) {
    let kinds = Array(8).fill(0);
    const says = line(), rows = el('<div class="rooms"></div>');
    const draw = () => {
      rows.querySelectorAll("button").forEach((b, n) => {
        b.className = `rooms__link rooms__link--${kinds[n]}`;
        b.setAttribute("aria-label", `Between room ${n} and room ${n + 1}: ${m.LINKS[kinds[n]][2]}`);
        b.innerHTML = inline([`$a_{${n + 1}} - a_{${n}} = b_{${n}}$`, `$-a_{${n}} = b_{${n}}$`, `$a_{${n + 1}} = b_{${n}}$`, `$0 = b_{${n}}$`][kinds[n]]);
      });
      say(says, m.roomsSay(kinds));
    };
    for (let n = 0; n < 8; n++) {
      const b = el('<button type="button"></button>');
      b.addEventListener("click", () => ((kinds[n] = (kinds[n] + 1) % 4), draw()));
      rows.append(b);
    }
    box.append(buttons([["Begin again", () => ((kinds = kinds.map(() => 0)), draw())]]), says, rows);
    draw();
  },
};
