// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: `ct-word ${cls}` }, svg).textContent = text);
const way = (points) => points.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");
const signed = (x, d) => (Math.abs(x) < 0.5 * 10 ** -d ? (0).toFixed(d) : x.toFixed(d));

export const pieces = {
  count(box) {
    const TOP = 6, h = [5, 3, 1, 2, 4, 5], svg = picture(box, "0 0 640 400", "A graph of straight pieces, and on the right how often it is at each height"), layer = group(svg), says = line();
    const x = (i) => 40 + 88 * i, y = (v) => 370 - 56 * v;
    const draw = () => {
      layer.replaceChildren();
      const { on, between } = X.counts(h, TOP), name = (c) => (c === Infinity ? "∞" : `${c}`);
      for (let k = 0; k <= TOP; k++) S("line", { x1: 30, x2: 490, y1: y(k), y2: y(k), class: "ct-grid" }, layer);
      between.forEach((c, k) => {
        S("rect", { x: 504, y: y(k + 1) + 8, width: 56, height: 40, class: c === 2 ? "ct-good" : c ? "ct-bad" : "ct-none" }, layer);
        if (c) word(layer, 532, y(k) - 20, name(c), c === 2 ? "ct-white" : "");
      });
      on.forEach((c, k) => {
        S("line", { x1: 490, x2: 580, y1: y(k), y2: y(k), class: "ct-grid" }, layer);
        if (c) S("rect", { x: 582, y: y(k) - 16, width: 44, height: 32, class: c === 2 ? "ct-good" : "ct-bad" }, layer), word(layer, 604, y(k) + 8, name(c), c === 2 ? "ct-white" : "");
      });
      S("path", { d: way(h.map((v, i) => [x(i), y(v)])), class: "ct-graph" }, layer);
      grips.forEach((g) => g.draw());
      const met = [...on, ...between].filter(Boolean), bad = met.filter((c) => c !== 2).length;
      says.innerHTML = inline(`The right column counts at the lines, the wide one between them. ${bad ? `**Not two:** $${bad}$ of $${met.length}$ numbers.` : "All are two."}`);
    };
    const grips = h.map((_, i) => grip(svg, { label: () => `Point ${i + 1}, height ${h[i]}`, cls: "ct-grip", step: 56, at: () => [x(i), y(h[i])], to: ([, v]) => ((h[i] = Math.max(0, Math.min(TOP, Math.round((370 - v) / 56)))), draw()) }));
    box.append(says);
    draw();
  },

  turn(box) {
    let d = 0, alpha = 90;
    const svg = picture(box, "0 0 640 330", "The table from above, and the gap for each position"), layer = group(svg), says = line(), at = (t, r) => [160 + r * Math.cos((t * Math.PI) / 180), 165 - r * Math.sin((t * Math.PI) / 180)], x = (t) => 345 + 1.45 * t, y = (v) => 165 - 14 * v;
    const draw = () => {
      layer.replaceChildren();
      const ring = Array.from({ length: 181 }, (_, i) => 2 * i);
      S("path", { d: way([...ring.map((t) => at(t, 141 + 2.4 * X.ground(t))), ...ring.reverse().map((t) => at(t, 127))]) + "Z", class: "ct-ground" }, layer);
      const feet = [d, d + alpha, d + 180, d + alpha + 180].map((t) => at(t, 116));
      S("path", { d: way(feet) + "Z", class: "ct-table" }, layer);
      S("path", { d: way([feet[0], feet[2]]), class: "ct-one" }, layer);
      S("path", { d: way([feet[1], feet[3]]), class: "ct-two" }, layer);
      feet.forEach(([a, b], i) => S("circle", { cx: a, cy: b, r: 10, class: i % 2 ? "ct-foot2" : "ct-foot1" }, layer));
      S("line", { x1: x(0), x2: x(180), y1: y(0), y2: y(0), class: "ct-axis" }, layer);
      for (const t of [0, 90, 180]) S("line", { x1: x(t), x2: x(t), y1: 40, y2: 285, class: "ct-grid" }, layer), word(layer, x(t), 318, `${t}°`);
      S("path", { d: way(Array.from({ length: 91 }, (_, i) => [x(2 * i), y(X.gap(2 * i, alpha))])), class: "ct-graph" }, layer);
      const g = X.gap(d, alpha);
      S("circle", { cx: x(d), cy: y(g), r: 9, class: "ct-dot" }, layer);
      says.innerHTML = inline(`Turned by $${d}°$. The gap is about $${signed(g, 1)}$ cm. ${Math.abs(g) < 0.05 ? "**Almost no gap: it stands.**" : g > 0 ? "The ground is higher under the feet of the first pair." : "The ground is higher under the feet of the second pair."}`);
    };
    box.append(slider("Turn", 0, 180, 1, d, (v) => ((d = v), draw())), says, choice([[90, "Square table"], [55, "Long table"]], alpha, (v) => ((alpha = v), draw())));
    draw();
  },

  beads(box) {
    let which = 0, from = 0, seed = 1, beads = X.necklaces[0];
    const svg = picture(box, "0 0 640 110", "Sixteen beads on a thread, and a window over eight of them"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      S("line", { x1: 4, x2: 636, y1: 55, y2: 55, class: "ct-axis" }, layer);
      S("rect", { x: 20 + 37.5 * from, y: 14, width: 300, height: 82, rx: 8, class: "ct-window" }, layer);
      [...beads].forEach((b, i) => S("circle", { cx: 38.75 + 37.5 * i, cy: 55, r: 15, class: b === "1" ? "ct-dark" : "ct-light" }, layer));
      const all = [...beads].filter((b) => b === "1").length, n = X.inWindow(beads, from);
      says.innerHTML = inline(`$${n}$ of the $${all}$ dark beads are in the window. ${2 * n === all ? "**That is half.** Cut at the ends of the window." : `Half would be $${all / 2}$.`}`);
    };
    const s = slider("Window", 0, 8, 1, 0, (v) => ((from = v), draw()));
    const next = () => {
      which++;
      beads = X.necklaces[which] ?? X.mixed(X.random(seed++));
      s.querySelector("input").value = from = 0;
      draw();
    };
    box.append(s, says, buttons([["Another necklace", next]]));
    draw();
  },

  climbers(box) {
    let u = 0;
    const svg = picture(box, "0 0 640 330", "Two climbers on a mountain, and their two places as one point in a square"), says = line(), path = X.walk(X.ways), Q = (p) => [390 + 230 * p[0], 270 - 230 * p[1]], left = (s) => [15 + 165 * s, 270 - 220 * X.height(X.ways[0], s)], right = (t) => [345 - 165 * t, 270 - 220 * X.height(X.ways[1], t)];
    S("path", { d: way([[15, 270], ...X.ways[0].map((_, i) => left(i / 5)), ...X.ways[1].map((_, i) => right(1 - i / 5)), [345, 270]]) + "Z", class: "ct-hill" }, svg);
    S("rect", { x: 390, y: 40, width: 230, height: 230, class: "ct-square" }, svg);
    X.net(X.ways).forEach((p) => S("path", { d: way(p.map(Q)), class: "ct-net" }, svg));
    word(svg, 180, 312, "west and east");
    word(svg, 505, 312, "first climber");
    const layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      const { point, passed } = X.along(path, u / 100), [s, t] = point, a = left(s), b = right(t);
      S("line", { x1: 8, x2: 352, y1: a[1], y2: a[1], class: "ct-level" }, layer);
      S("path", { d: way([...path.slice(0, passed + 1), point].map(Q)), class: "ct-graph" }, layer);
      for (const [p, c] of [[a, "ct-foot1"], [b, "ct-foot2"], [Q(point), "ct-dot"]]) S("circle", { cx: p[0], cy: p[1], r: 10, class: c }, layer);
      says.innerHTML = inline(u === 0 ? "Both stand at the foot." : u === 100 ? "**Both are at the summit.**" : `Both are at $${(100 * X.height(X.ways[0], s)).toFixed(0)}$ per cent of the height of the summit.`);
    };
    box.append(slider("Walk", 0, 100, 1, u, (v) => ((u = v), draw())), says);
    draw();
  },

  cycle(box) {
    let n = 3;
    const svg = picture(box, "0 0 640 440", "The graph of the function, the diagonal, and the path of a number that comes back"), layer = group(svg), says = line(), P = (x, y) => [130 + 380 * x, 400 - 380 * y];
    const draw = () => {
      layer.replaceChildren();
      S("rect", { x: 130, y: 20, width: 380, height: 380, class: "ct-square" }, layer);
      S("path", { d: way([P(0, 0), P(1, 1)]), class: "ct-axis" }, layer);
      S("path", { d: way([P(0, 0), P(0.5, 1), P(1, 0)]), class: "ct-one" }, layer);
      const o = X.orbit(n), v = o.map(([p, q]) => p / q), pts = v.flatMap((x, i) => [P(x, x), P(x, v[(i + 1) % n])]);
      S("path", { d: way(pts) + "Z", class: "ct-graph" }, layer);
      v.forEach((x, i) => S("circle", { cx: P(x, 0)[0], cy: P(0, v[(i + 1) % n])[1], r: n > 7 ? 6 : 9, class: "ct-dot" }, layer));
      word(layer, 118, 408, "0", "ct-end");
      word(layer, 522, 408, "1", "ct-start");
      const names = o.slice(0, 4).map(([p, q]) => `$\\frac{${p}}{${q}}$`).join(" → ");
      says.innerHTML = inline(n === 1 ? "$\\frac23$ stays where it is." : `${names}${n > 4 ? " → …" : ""}, and after $${n}$ steps it is back.`);
    };
    box.append(slider("Period", 1, 10, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  bounce(box) {
    let us = [0.9, 2.5, 4.3];
    const svg = picture(box, "0 0 640 440", "An egg-shaped table with a triangle whose three corners lie on the rim"), layer = group(svg), says = line(), P = ([x, y]) => [320 + 170 * x, 220 - 170 * y], NAME = "ABC";
    S("path", { d: way(Array.from({ length: 181 }, (_, i) => P(X.rim((i * Math.PI) / 90)))) + "Z", class: "ct-egg" }, svg);
    svg.append(layer);
    const draw = () => {
      layer.replaceChildren();
      S("path", { d: way(us.map((u) => P(X.rim(u)))) + "Z", class: "ct-graph" }, layer);
      us.forEach((u, i) => {
        const [x, y] = P(X.rim(u)), r = Math.hypot(x - 320, y - 220);
        word(layer, 320 + ((x - 320) * (r + 32)) / r, 228 + ((y - 220) * (r + 26)) / r, NAME[i]);
      });
      grips.forEach((g) => g.draw());
      const a = us.map((_, i) => X.angles(us, i)), ok = a.every(([p, q]) => Math.abs(p - q) < 0.5);
      says.innerHTML = inline(`The way is about $${X.length(us).toFixed(3)}$ long. Angles with the rim: ${a.map(([p, q], i) => `at $${NAME[i]}$ $${Math.round(p)}°$ and $${Math.round(q)}°$`).join(", ")}. ${ok ? "**It closes, as far as one can see.**" : ""}`);
    };
    const near = ([x, y]) => {
      let best = 0, far = Infinity;
      for (let i = 0; i < 1440; i++) {
        const u = (i * Math.PI) / 720, [a, b] = P(X.rim(u)), d = Math.hypot(a - x, b - y);
        if (d < far) [best, far] = [u, d];
      }
      return best;
    };
    const free = (u, i) => us.every((v, j) => j === i || Math.hypot(...X.rim(u).map((c, k) => c - X.rim(v)[k])) > 0.25);
    const grips = us.map((_, i) => {
      const g = grip(svg, { label: () => `Corner ${NAME[i]}`, cls: "ct-grip", step: 5, at: () => P(X.rim(us[i])), to: (p) => { const u = near(p); if (free(u, i)) us[i] = u; draw(); } });
      return g;
    });
    box.append(says, buttons([["The longest triangle", () => ((us = X.longest(us)), draw())]]));
    draw();
  },

  mesh(box) {
    let which = "square", k = 2;
    const svg = picture(box, "0 0 640 330", "A graph, and the step in which it changes most"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      const { f, end, top, worst } = X.graphs[which], d = 2 ** -k, x = (v) => 60 + (540 * v) / end, y = (v) => 280 - (250 * v) / top, w = worst(d);
      const from = which === "over" ? 1 / top : 0, [a, b] = w ?? [0, d];
      S("rect", { x: x(a), y: y(top), width: Math.max(2, x(b) - x(a)), height: y(0) - y(top), class: "ct-strip" }, layer);
      if (w) S("rect", { x: x(0), y: y(f(b)), width: x(end) - x(0), height: Math.max(1.5, y(f(a)) - y(f(b))), class: "ct-strip" }, layer);
      S("path", { d: `M${x(0)} ${y(top)}V${y(0)}H${x(end)}`, class: "ct-line" }, layer);
      S("path", { d: way(Array.from({ length: 401 }, (_, i) => from + ((end - from) * (i / 400) ** 2)).map((v) => [x(v), y(f(v))])), class: "ct-graph" }, layer);
      word(layer, x(0), 318, "0");
      word(layer, x(end), 318, `${end}`);
      word(layer, 50, y(top) + 14, `${top}`, "ct-end");
      const step = `Steps of $\\frac1{${2 ** k}}$. `;
      says.innerHTML = inline(step + (w ? `Within one step the function changes by at most ${((c) => `${c * 1000 === Math.round(c * 1000) ? "" : "about "}$${+c.toFixed(3)}$`)(f(b) - f(a))}.` : `**There is no bound:** between $\\frac1{${2 ** (k + 1)}}$ and $\\frac1{${2 ** (k + 2)}}$ it changes by $${2 ** (k + 1)}$, and closer to $0$ by more.`));
    };
    box.append(slider("Finer", 1, 10, 1, k, (v) => ((k = v), draw())), says, choice([["square", "$x^2$ from $0$ to $2$"], ["root", "$\\sqrt x$ from $0$ to $1$"], ["over", "$\\frac1x$ up to $1$, without $0$"]], which, (v) => ((which = v), draw())));
    draw();
  },

  hilbert(box) {
    let n = 2, t = 30;
    const svg = picture(box, "0 0 640 440", "The squares of one stage, and the line that visits them in turn"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      const c = X.hilbert(n), m = 2 ** n, side = 400 / m, at = ([x, y]) => [120 + side * (x + 0.5), 420 - side * (y + 0.5)], now = Math.min(c.length - 1, Math.floor((t / 100) * c.length));
      S("rect", { x: 120, y: 20, width: 400, height: 400, class: "ct-square" }, layer);
      if (n < 6) for (let i = 1; i < m; i++) S("path", { d: `M${120 + side * i} 20v400M120 ${20 + side * i}h400`, class: "ct-grid" }, layer);
      const [x, y] = c[now];
      S("rect", { x: 120 + side * x, y: 420 - side * (y + 1), width: side, height: side, class: "ct-here" }, layer);
      S("path", { d: way(c.map(at)), class: "ct-net", "stroke-width": n > 4 ? 1.5 : 3 }, layer);
      if (now) S("path", { d: way(c.slice(0, now + 1).map(at)), class: "ct-graph", "stroke-width": n > 4 ? 2.5 : 5 }, layer);
      says.innerHTML = inline(`$${c.length}$ squares. After $${t}$ per cent of the time the curve is in square number $${now + 1}$.`);
    };
    box.append(slider("Finer", 1, 6, 1, n, (v) => ((n = v), draw())), slider("Time", 0, 100, 1, t, (v) => ((t = v), draw())), says);
    draw();
  },
};
