// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "word") => (S("text", { x, y, class: cls }, svg).textContent = text);
const fix = (v, d = 2) => (Math.abs(v) < 0.5 * 10 ** -d ? 0 : v).toFixed(d).replace(/^-/, "-");
const complex = ([a, b]) => { const p = (v) => +fix(v), x = p(a), y = p(b), i = Math.abs(y) === 1 ? "i" : `${Math.abs(y)}i`; return y === 0 ? `${x}` : x === 0 ? `${y < 0 ? "-" : ""}${i}` : `${x} ${y < 0 ? "-" : "+"} ${i}`; };
const head = (x, y, a, s = 11) => `M${x + s * Math.cos(a)} ${y + s * Math.sin(a)}L${x - s * Math.cos(a) - s * 0.9 * Math.sin(a)} ${y - s * Math.sin(a) + s * 0.9 * Math.cos(a)}L${x - s * Math.cos(a) + s * 0.9 * Math.sin(a)} ${y - s * Math.sin(a) - s * 0.9 * Math.cos(a)}Z`;
const turns = (n) => (n === 0 ? "$0$ times" : `$${n}$ ${Math.abs(n) === 1 ? "time" : "times"}`);

/** A picture that hangs on a string round two nails. */
const hang = (box, start, accounts) => {
  const MOST = 10, nail = { l: [-125, 0], r: [125, 0] }, B = [0, 195];
  let w = start, out = "";
  const svg = picture(box, "-290 -160 580 560", "A picture on a string round two nails"), says = line();
  const petal = (c, i) => {
    const [x, y] = nail[c.toLowerCase()], r = 26 + 12 * i, dx = B[0] - x, dy = B[1] - y, d = Math.hypot(dx, dy), a = Math.atan2(dy, dx), b = Math.acos(r / d), p = (t) => [x + r * Math.cos(t), y + r * Math.sin(t)];
    const ccw = c === c.toLowerCase(), [s, e] = ccw ? [a - b, a + b - 2 * Math.PI] : [a + b, a - b + 2 * Math.PI], n = 40, arc = Array.from({ length: n + 1 }, (_, j) => p(s + ((e - s) * j) / n)), m = -Math.PI / 2 - (x < 0 ? 0.35 : -0.35), [hx, hy] = p(m);
    S("polyline", { points: pts([B, ...arc, B]), class: "string" }, svg);
    S("path", { d: head(hx, hy, m + (ccw ? -Math.PI / 2 : Math.PI / 2)), class: "arrow" }, svg);
  };
  const draw = () => {
    svg.replaceChildren();
    const now = out ? X.pull(w, out) : w, falls = now === "";
    [...now].forEach(petal);
    for (const k of ["l", "r"]) if (k !== out) S("circle", { cx: nail[k][0], cy: nail[k][1], r: 10, class: "nail" }, svg);
    const g = S("g", { transform: falls ? "translate(0 325) rotate(14)" : `translate(0 ${B[1] + 62})` }, svg);
    if (!falls) S("polyline", { points: "-38,-38 0,-62 38,-38", class: "string" }, g);
    S("rect", { x: -58, y: -38, width: 116, height: 84, class: "frame" }, g), S("path", { d: "M-46 34L-14 -6L6 16L20 0L46 34Z", class: "hill" }, g), S("circle", { cx: 24, cy: -16, r: 9, class: "sun" }, g);
    S("line", { x1: -290, x2: 290, y1: 382, y2: 382, class: "floor" }, svg);
    const len = w.length, L = X.count(w, "l"), R = X.count(w, "r");
    says.innerHTML = inline(
      accounts ? `Round the left nail: $${L}$. Round the right nail: $${R}$. With memory: $${X.memory(w)}$.`
      : !len ? "The string goes round no nail."
      : `${len === 1 ? "One turn" : `$${len}$ turns`}. ${out ? `Without the ${out === "l" ? "left" : "right"} nail ${falls ? "the picture falls" : "it still hangs"}.` : `The string runs round the left nail ${turns(L)}, round the right nail ${turns(R)}.`}`);
  };
  const add = (c) => () => { if (out) pulls.set(""); if (w.length < MOST || w.at(-1) === X.back(c)) w = X.tight(w + c); draw(); };
  const pulls = choice([["", "Both nails"], ["l", "Without the left"], ["r", "Without the right"]], "", (v) => ((out = v), draw()));
  box.append(says, buttons([["Left $\\circlearrowleft$", add("l")], ["Left $\\circlearrowright$", add("L")], ["Right $\\circlearrowleft$", add("r")], ["Right $\\circlearrowright$", add("R")], ["Take the last turn back", () => ((w = w.slice(0, -1)), draw())]]));
  if (!accounts) box.append(pulls);
  draw();
};

export const pieces = {
  nails(box) { hang(box, "lr", false); },
  memory(box) { hang(box, "lr", true); },

  climb(box) {
    let k = -1, t = 0.35;
    const svg = picture(box, "0 0 760 400", "A walk round the circle, and what has been paid so far"), says = line(), c = [185, 205], R = 135, o = [520, 335], U = 48;
    const draw = () => {
      svg.replaceChildren();
      const T = 2 * Math.PI * t, n = 200, way = Array.from({ length: n + 1 }, (_, i) => (T * i) / n), a = (s) => [c[0] + R * Math.cos(s), c[1] - R * Math.sin(s)], b = (s) => { const [x, y] = X.cost(k, s); return [o[0] + U * x, o[1] - U * y]; };
      word(svg, c[0], 24, "the walk", "word word--mid"), word(svg, 650, 24, "paid so far", "word word--mid");
      S("circle", { cx: c[0], cy: c[1], r: R, class: "ring" }, svg), S("circle", { cx: c[0], cy: c[1], r: 7, class: "nail" }, svg);
      S("line", { x1: 400, x2: 750, y1: o[1], y2: o[1], class: "axis" }, svg), S("line", { x1: o[0], x2: o[0], y1: 40, y2: 395, class: "axis" }, svg);
      S("polyline", { points: pts(way.map(a)), class: "way" }, svg), S("polyline", { points: pts(way.map(b)), class: "way" }, svg);
      for (const p of [a(T), b(T)]) S("circle", { cx: p[0], cy: p[1], r: 9, class: "me" }, svg);
      S("circle", { cx: o[0], cy: o[1], r: 5, class: "nail" }, svg);
      const v = X.cost(k, T);
      says.innerHTML = inline(`Paid for $z^{${k}}$ after $${Math.round(100 * t)}\\%$ of the circle: $${complex(v)}$.`);
    };
    box.append(says, slider("How far round, in per cent", 0, 100, 1, 35, (v) => ((t = v / 100), draw())), choice([-3, -2, -1, 0, 1, 2].map((v) => [v, `$z^{${v}}$`]), k, (v) => ((k = v), draw())));
    draw();
  },

  slopes(box) {
    const first = { 2: [2, 6], 3: [1.5, 4, 7.5], 4: [1, 3, 5.5, 8] }, U = 76, V = 84, y0 = 250, LOW = 440;
    let roots = [...first[3]];
    const svg = picture(box, "0 0 760 620", "A curve, its tangents at the roots, and the way sideways"), under = group(svg, {}), says = line();
    let grips = [];
    const at = (x) => 38 + U * x, arrow = (g, x1, x2, y, i) => { S("line", { x1, x2, y1: y, y2: y, class: `run run--${i % 4}` }, g); if (Math.abs(x2 - x1) > 6) S("path", { d: head(x2 - 10 * Math.sign(x2 - x1), y, x2 > x1 ? 0 : Math.PI, 10), class: `tip tip--${i % 4}` }, g); };
    const draw = () => {
      under.replaceChildren();
      const c = Math.max(...roots.map((_, i) => 1 / Math.abs(X.slope(1, roots, i)))) / 2, runs = roots.map((_, i) => 1 / X.slope(c, roots, i));
      S("line", { x1: 0, x2: 760, y1: y0, y2: y0, class: "axis" }, under), S("line", { x1: 0, x2: 760, y1: y0 - V, y2: y0 - V, class: "dash" }, under), word(under, 4, y0 - V - 24, "one up", "word word--name");
      let p = [];
      for (let x = -0.5; x <= 9.5; x += 0.02) { const y = y0 - V * X.poly(c, roots, x); if (y > 0 && y < LOW - 40) p.push([at(x), y]); else { if (p.length > 1) S("polyline", { points: pts(p), class: "curve" }, under); p = []; } }
      if (p.length > 1) S("polyline", { points: pts(p), class: "curve" }, under);
      const total = []; let s = 0;
      runs.forEach((r, i) => { total.push([s, s + r]), (s += r); });
      const lo = Math.min(...total.flat()), hi = Math.max(...total.flat()), x0 = 380 - (U * (lo + hi)) / 2;
      roots.forEach((a, i) => { S("line", { x1: at(a - 0.35 * runs[i]), y1: y0 + 0.35 * V, x2: at(a + 1.15 * runs[i]), y2: y0 - 1.15 * V, class: "tangent" }, under), arrow(under, at(a), at(a + runs[i]), y0 - V, i), S("line", { x1: at(a), x2: at(a), y1: y0, y2: y0 - V, class: "dash" }, under); });
      S("line", { x1: x0, x2: x0, y1: LOW - 20, y2: LOW + 42 * roots.length, class: "start" }, under);
      total.forEach(([a, b], i) => arrow(under, x0 + U * a, x0 + U * b, LOW + 42 * i, i));
      grips.forEach((g) => g.draw());
      says.innerHTML = inline(`The ways sideways are $${runs.map((r) => fix(r)).join("$, $")}$. One after the other they lead back to the start.`);
    };
    const fresh = (n) => {
      roots = [...first[n]], grips.forEach((g) => g.remove());
      grips = roots.map((_, i) => grip(svg, { label: () => `Root ${i + 1} at ${roots[i].toFixed(1)}`, cls: "hand", step: 8, at: () => [at(roots[i]), y0], to: ([x]) => { const v = (x - 38) / U; roots[i] = Math.max((roots[i - 1] ?? -0.8) + 0.8, Math.min((roots[i + 1] ?? 9.8) - 0.8, v)); draw(); } }));
      draw();
    };
    box.append(says, choice([[2, "Two roots"], [3, "Three roots"], [4, "Four roots"]], 3, fresh));
    fresh(3);
  },

  ties(box) {
    let n = 5, pairs = 0;
    const svg = picture(box, "0 0 760 380", "The poles, and the numbers they give"), says = line(), names = ["the nearest pole", "the nearest three", "the nearest five", "the nearest seven"];
    const draw = () => {
      svg.replaceChildren();
      const x0 = 70, y0 = 190, U = 7.6;
      S("line", { x1: 0, x2: 200, y1: y0, y2: y0, class: "axis" }, svg), S("line", { x1: x0, x2: x0, y1: 0, y2: 380, class: "axis" }, svg);
      for (let k = -3; k <= 3; k++) S("circle", { cx: x0 + U * Math.log(2) * 2.2, cy: y0 - U * 2 * Math.PI * k, r: Math.abs(k) <= pairs ? 11 : 7, class: Math.abs(k) <= pairs ? "pole pole--on" : "pole" }, svg);
      S("circle", { cx: x0, cy: y0, r: 4, class: "nail" }, svg);
      const digits = (y, name, text) => { word(svg, 240, y, name, "word word--name"); word(svg, 240, y + 44, text, "digits"); };
      const cut = (s) => s.replace(/\B(?=(\d{3})+(?!\d))/g, "\u202f"), g = X.guess(n, pairs).toFixed(4).split(".");
      digits(95, `results for ${n} ${n === 1 ? "horse" : "horses"}`, cut(X.races(n).toString()));
      digits(215, names[pairs], `${cut(g[0])}.${g[1]}`);
      says.innerHTML = inline(`The error is $${Math.abs(X.guess(n, pairs) - Number(X.races(n))) < 5e-5 ? "0.0000" : fix(Math.abs(X.guess(n, pairs) - Number(X.races(n))), 4)}$, rounded to four digits.`);
    };
    box.append(says, slider("Horses", 1, 12, 1, n, (v) => ((n = v), draw())), choice([[0, "One pole"], [1, "Three"], [2, "Five"], [3, "Seven"]], 0, (v) => ((pairs = v), draw())));
    draw();
  },

  shower(box) {
    let k = 1;
    const pair = el('<div class="pair"></div>'), says = line();
    box.append(pair);
    const time = picture(pair, "0 -160 520 320", "How much too warm the water is, over time"), plane = picture(pair, "-160 -160 320 320", "A curve in the plane, and the point 0");
    const draw = () => {
      time.replaceChildren(), plane.replaceChildren();
      S("line", { x1: 0, x2: 520, y1: 0, y2: 0, class: "axis" }, time);
      for (let s = 5; s <= 20; s += 5) S("line", { x1: 20 + 24 * s, x2: 20 + 24 * s, y1: -6, y2: 6, class: "axis" }, time), word(time, 20 + 24 * s, 28, `${s}`, "word word--mid word--name");
      let p = [[0, -60], [20, -60]];
      for (let s = 0; s <= 20.5; s += 0.05) { const y = -60 * X.shower(k, s); if (Math.abs(y) < 158) p.push([20 + 24 * s, y]); else { S("polyline", { points: pts(p), class: "curve" }, time); p = []; } }
      if (p.length > 1) S("polyline", { points: pts(p), class: "curve" }, time);
      const U = 24; p = [];
      for (let y = -9; y <= 9; y += 0.03) { const [a, b] = X.border(k, y); p.push([U * a, -U * b]); }
      S("line", { x1: -160, x2: 160, y1: 0, y2: 0, class: "axis" }, plane), S("line", { x1: 0, x2: 0, y1: -160, y2: 160, class: "axis" }, plane);
      S("polyline", { points: pts(p), class: "curve" }, plane), S("circle", { r: 9, class: "pole pole--on" }, plane);
      says.innerHTML = inline(`$k = ${k.toFixed(2)}$. ${k < 1.57 ? "The water calms down." : k < 1.58 ? "The water swings on and on." : "The swings grow."}`);
    };
    box.append(says, slider("Speed of the hand $k$", 0.1, 2.2, 0.01, k, (v) => ((k = v), draw())));
    draw();
  },

  dots(box) {
    const W = 9, H = 6, U = 74;
    let P = [[1, 1], [6, 0], [8, 4], [5, 3], [2, 6]];
    const svg = picture(box, `-40 -40 ${W * U + 80} ${H * U + 80}`, "A polygon with its corners on dots"), under = group(svg, {}), says = line(), at = ([x, y]) => [U * x, U * (H - y)];
    const draw = () => {
      under.replaceChildren();
      const ok = X.simple(P), Q = X.area(P) < 0 ? [...P].reverse() : P;
      S("polygon", { points: pts(P.map(at)), class: "land" }, under);
      for (let x = 0; x <= W; x++) for (let y = 0; y <= H; y++) S("circle", { cx: U * x, cy: U * (H - y), r: 3.5, class: "dot" }, under);
      if (ok) {
        const s = X.survey(Q, W, H), R = 27;
        for (const d of s.dots) {
          const [x, y] = at([d.x, d.y]);
          if (d.part === 1) { S("circle", { cx: x, cy: y, r: R, class: "slice" }, under); continue; }
          const a = d.from, b = a + 2 * Math.PI * d.part;
          S("path", { d: `M${x} ${y}L${x + R * Math.cos(a)} ${y - R * Math.sin(a)}A${R} ${R} 0 ${d.part > 0.5 ? 1 : 0} 0 ${x + R * Math.cos(b)} ${y - R * Math.sin(b)}Z`, class: "slice" }, under);
        }
        says.innerHTML = inline(`Dots inside: $${s.inside}$, on the edge: $${s.border}$. All slices together: $${fix(s.sum, 1)}$ discs. Area: $${fix(X.area(Q), 1)}$.`);
      } else says.innerHTML = "The edge touches or crosses itself. Pull a corner away.";
      grips.forEach((g) => g.draw());
    };
    const grips = P.map((_, i) => grip(svg, { label: () => `Corner ${i + 1} at ${P[i].join(", ")}`, cls: "hand", step: U, at: () => at(P[i]), to: ([x, y]) => { const q = [Math.max(0, Math.min(W, Math.round(x / U))), Math.max(0, Math.min(H, Math.round(H - y / U)))]; if (q[0] !== P[i][0] || q[1] !== P[i][1]) { P[i] = q; draw(); } } }));
    box.append(says);
    draw();
  },
};
