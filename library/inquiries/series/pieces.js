// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, group, focused } from "../draw.js";
import * as X from "./math.js";

const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: `se-word ${cls}` }, svg).textContent = text);
const PURSES = [["halves", "$\\frac12, \\frac14, \\frac18, \\dots$"], ["harmonic", "$1, \\frac12, \\frac13, \\dots$"], ["thirds", "$\\frac13, \\frac19, \\frac1{27}, \\dots$"]];
const NAME = { halves: (n) => `\\frac1{${2 ** n}}`, harmonic: (n) => (n === 1 ? "1" : `\\frac1{${n}}`), thirds: (n) => `\\frac1{${3 ** n}}` };

export const pieces = {
  pay(box) {
    let which = "halves", part = 0.7;
    const svg = picture(box, "0 0 640 150", "The coins taken, laid end to end, and the amount to be paid"), layer = group(svg), says = line(), END = { halves: 1, harmonic: 3, thirds: 0.5 };
    const draw = () => {
      const end = END[which], x = part * end, { taken, rest } = X.pay(X.purses[which].coin, x, which === "harmonic" ? 3000 : 40), px = (v) => 20 + (600 * v) / end;
      layer.replaceChildren();
      S("rect", { x: 20, y: 50, width: 600, height: 44, class: "se-empty" }, layer);
      let at = 0;
      taken.forEach((n) => {
        const a = X.purses[which].coin(n), w = px(at + a) - px(at);
        S("rect", { x: px(at), y: 50, width: Math.max(0.2, w), height: 44, class: w > 5 ? "se-coin" : "se-coin se-small" }, layer);
        at += a;
      });
      S("path", { d: `M${px(x)} 46l-9 -20h18z`, class: "se-mark" }, layer);
      S("line", { x1: px(x), x2: px(x), y1: 46, y2: 98, class: "se-goal" }, layer);
      word(layer, 20, 128, "0", "se-start");
      word(layer, 620, 128, `${end}`.replace("0.5", "1/2"), "se-end");
      const names = taken.slice(0, 6).map((n) => `$${NAME[which](n)}$`).join(", ");
      says.innerHTML = inline(`To pay: $${x.toFixed(3)}$. ${taken.length ? `Coins taken: ${names}${taken.length > 6 ? ", …" : ""}` : "No coin fits."} ${rest < 4e-4 ? "**Less than any amount one could see here is left over**, and the later coins go on." : `**About $${rest.toFixed(3)}$ is left over**, and no later coin helps.`}`);
    };
    box.append(slider("Amount", 0.02, 0.98, 0.01, part, (v) => ((part = v), draw())), says, choice(PURSES, which, (v) => ((which = v), draw())));
    draw();
  },

  patience(box) {
    const says = line(), say = (m) => (says.innerHTML = inline(`To get more than $${m}$ one needs ${m === 100 ? "about " : ""}$${X.patience[m]}$ coins, if one takes the largest ones.${m === 100 ? " Since the beginning of the world fewer than $10^{18}$ seconds have passed." : ""}`));
    box.append(choice(Object.keys(X.patience).map((m) => [+m, `More than $${m}$`]).sort((a, b) => a[0] - b[0]), 2, say), says);
    say(2);
  },

  holes(box) {
    let which = "thirds", n = 3;
    const MOST = 8, svg = picture(box, "0 0 640 350", "Rows of stretches, one row for each number of decisions"), layer = group(svg), says = line();
    const draw = () => {
      const p = X.purses[which], x = (v) => 20 + (600 * v) / p.all;
      layer.replaceChildren();
      for (let k = 0; k <= n; k++) for (const [a, b] of X.stretches(p, k)) S("rect", { x: x(a), y: 10 + 34 * k, width: Math.max(0.6, x(b) - x(a)), height: 24, class: k === n ? "se-now" : "se-row" }, layer);
      word(layer, 20, 342, "0", "se-start");
      word(layer, 620, 342, "everything", "se-end");
      const s = X.stretches(p, n), long = s.reduce((t, [a, b]) => t + b - a, 0) / p.all;
      says.innerHTML = inline(`After $${n}$ ${n === 1 ? "decision" : "decisions"}: $${s.length}$ ${s.length === 1 ? "stretch" : "stretches"}, together ${long > 0.9995 ? "all" : `$${(100 * long).toFixed(1)}$ per cent`} of the length.`);
    };
    box.append(slider("Decisions", 0, MOST, 1, n, (v) => ((n = v), draw())), says, choice([["thirds", "$\\frac13, \\frac19, \\frac1{27}, \\dots$"], ["halves", "$\\frac12, \\frac14, \\frac18, \\dots$"], ["squares", "$1, \\frac14, \\frac19, \\dots$"], ["mixed", "$\\frac34, \\frac24, \\frac3{16}, \\frac2{16}, \\dots$"]], which, (v) => ((which = v), draw())));
    draw();
  },

  throws(box) {
    let which = "one", seed = 1;
    const WALKS = 8, places = Array.from({ length: 81 }, (_, i) => Math.round(10 ** (i / 20))), KIND = { one: (n) => 1 / n, root: (n) => 1 / Math.sqrt(n), half: (n) => 0.5 ** n };
    const svg = picture(box, "0 0 640 330", "Eight random sums, from one coin to ten thousand"), layer = group(svg), says = line();
    [1, 10, 100, 1000, 10000].forEach((v, i) => (S("line", { x1: 40 + 140 * i, x2: 40 + 140 * i, y1: 10, y2: 290, class: "se-grid" }, svg), word(svg, 40 + 140 * i, 320, v === 10000 ? "10 000" : `${v}`, v === 10000 ? "se-end" : "")));
    S("line", { x1: 40, x2: 600, y1: 150, y2: 150, class: "se-axis" }, svg);
    const draw = () => {
      const rnd = X.random(seed * 77 + which.length), all = Array.from({ length: WALKS }, () => X.throws(KIND[which], places, rnd)), top = which === "root" ? 9 : which === "one" ? 3.5 : 1.05;
      layer.replaceChildren();
      all.forEach((w) => S("path", { d: w.map((v, i) => `${i ? "L" : "M"}${40 + 7 * i} ${(150 - (138 * v) / top).toFixed(1)}`).join(""), class: "se-path" }, layer));
      const moved = Math.max(...all.map((w) => Math.max(...w.slice(40).map((v) => Math.abs(v - w[40])))));
      says.innerHTML = inline(`Eight times $10\\,000$ throws. After the first $100$ coins the sums moved by at most ${moved < 1e-3 ? "less than $0.001$" : `$${moved.toFixed(2)}$`}.`.replace("at most less", "less"));
    };
    box.append(says, choice([["one", "$1, \\frac12, \\frac13, \\dots$"], ["root", "$1, \\frac1{\\sqrt2}, \\frac1{\\sqrt3}, \\dots$"], ["half", "$\\frac12, \\frac14, \\frac18, \\dots$"]], which, (v) => ((which = v), draw())), buttons([["Throw again", () => (seed++, draw())]]));
    draw();
  },

  rhythm(box) {
    let p = 1, q = 1;
    const MOST = 160, svg = picture(box, "0 -14 640 344", "The sums after each payment, and the value that they approach"), layer = group(svg), says = line(), y = (v) => 215 - 105 * v;
    const draw = () => {
      layer.replaceChildren();
      const v = X.value(p, q), s = X.mixed(p, q, MOST);
      for (const t of [-1, 0, 1, 2]) S("line", { x1: 50, x2: 620, y1: y(t), y2: y(t), class: t ? "se-grid" : "se-axis" }, layer), word(layer, 40, y(t) + 6, `${t}`.replace("-", "−"), "se-end");
      S("line", { x1: 50, x2: 620, y1: y(v), y2: y(v), class: "se-aim" }, layer);
      S("path", { d: `M50 ${y(0)}` + s.map((t, i) => `L${(50 + (570 * (i + 1)) / MOST).toFixed(1)} ${y(t).toFixed(1)}`).join(""), class: "se-path" }, layer);
      says.innerHTML = inline(`${p === 1 ? "One gift" : `$${p}$ gifts`}, then ${q === 1 ? "one return" : `$${q}$ returns`}. After $${MOST}$ payments: $${s.at(-1).toFixed(3)}$. The value is ${p * 4 === q ? "exactly $0$" : `about $${v.toFixed(3)}$`}.`.replace("-0.000", "0.000"));
    };
    box.append(slider("Gifts", 1, 6, 1, p, (v) => ((p = v), draw())), slider("Returns", 1, 6, 1, q, (v) => ((q = v), draw())), says);
    draw();
  },

  arrows(box) {
    let order = [];
    const U = 58, svg = picture(box, "0 0 640 480", "Arrows laid end to end, and a circle with the radius 2 around the start"), layer = group(svg), says = line(), at = ([x, y]) => [320 + U * x, 240 - U * y];
    const arrow = (a, b, cls, parent) => {
      const [x, y] = at(a), [u, v] = at(b), t = Math.atan2(v - y, u - x), h = (s) => `${u - 13 * Math.cos(t + s)} ${v - 13 * Math.sin(t + s)}`;
      S("path", { d: `M${x} ${y}L${u} ${v}M${h(0.45)}L${u} ${v}L${h(-0.45)}`, class: cls }, parent);
    };
    const draw = (keep) => {
      const had = keep && focused(box)?.closest?.("svg");
      layer.replaceChildren();
      S("circle", { cx: 320, cy: 240, r: 2 * U, class: "se-ring" }, layer);
      const w = [[0, 0], ...X.walk(order)], tip = w.at(-1);
      w.slice(1).forEach((b, i) => arrow(w[i], b, "se-done", layer));
      X.arrows.forEach(([x, y], i) => {
        if (order.includes(i)) return;
        const g = group(layer), b = [tip[0] + x, tip[1] + y], [u, v] = at(b);
        arrow(tip, b, "se-may", g);
        const [s, t] = at(tip);
        S("line", { x1: s, y1: t, x2: u, y2: v, class: "se-far" }, g);
        S("circle", { cx: u, cy: v, r: 17, class: "se-hit" }, g);
        press(g, `Arrow ${i + 1}, to a place ${Math.hypot(...b).toFixed(2)} from the start`, () => (order.push(i), draw(true)));
      });
      S("circle", { cx: 320, cy: 240, r: 7, class: "se-start-dot" }, layer);
      if (had) layer.querySelector(".press")?.focus({ preventScroll: true });
      const far = X.far(order);
      says.innerHTML = inline(!order.length ? "Ten arrows are waiting. The circle has the radius $2$." : `${order.length === 10 ? (far <= 2 + 1e-9 ? "**Back at the start, and never outside.** " : "Back at the start, but not without leaving the circle. ") : ""}${order.length === 10 ? "All ten" : `$${order.length}$ of $10$`}. The farthest point so far was $${far.toFixed(2)}$ away.`);
      row.children[0].disabled = !order.length;
    };
    const row = buttons([["One back", () => (order.pop(), draw())], ["Begin again", () => ((order = []), draw())], ["In the given order", () => ((order = X.arrows.map((_, i) => i)), draw())]]);
    box.append(says, row);
    draw();
  },
};
