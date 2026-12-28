// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, group } from "../draw.js";
import * as X from "./math.js";

const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: `ri-word ${cls}` }, svg).textContent = text);
const way = (points) => points.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");
const area = (points) => way(points) + "Z";
const many = (n, f) => Array.from({ length: n + 1 }, (_, i) => f(i / n));

export const pieces = {
  pile(box) {
    let n = 12, far = 0.6, kind = "askew";
    const svg = picture(box, "0 0 640 330", "A pile of cards that is pushed aside"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      const H = 200, h = H / n;
      for (let i = 0; i < n; i++) {
        const x = 170 + 180 * far * X.push(kind, (i + 0.5) / n), y = 290 - i * h, W = 220, D = 60, E = 44;
        S("path", { d: area([[x + W, y], [x + W + D, y - E], [x + W + D, y - E - h], [x + W, y - h]]), class: "ri-side" }, layer);
        S("path", { d: area([[x, y], [x + W, y], [x + W, y - h], [x, y - h]]), class: "ri-front" }, layer);
        S("path", { d: area([[x, y - h], [x + W, y - h], [x + W + D, y - h - E], [x + D, y - h - E]]), class: "ri-top" }, layer);
      }
      says.innerHTML = inline(`$${n}$ cards, each as large as before. Together they always have the same volume.`);
    };
    box.append(slider("Push", -1, 1, 0.1, far, (v) => ((far = v), draw())), slider("Cards", 2, 50, 1, n, (v) => ((n = v), draw())), says, choice([["askew", "Straight"], ["wave", "In a wave"]], kind, (v) => ((kind = v), draw())));
    draw();
  },

  squeeze(box) {
    let n = 5, which = "square";
    const svg = picture(box, "0 0 640 400", "A graph with steps below and above it"), layer = group(svg), says = line(), P = (x, y) => [40 + 560 * x, 370 - 340 * y];
    const draw = () => {
      layer.replaceChildren();
      const { f, all } = X.curves[which], [low, high] = X.steps(f, n);
      for (let i = 0; i < n; i++) {
        const a = i / n, b = (i + 1) / n;
        S("path", { d: area([P(a, 0), P(b, 0), P(b, f(a)), P(a, f(a))]), class: "ri-low" }, layer);
        S("path", { d: area([P(a, f(a)), P(b, f(a)), P(b, f(b)), P(a, f(b))]), class: "ri-gap" }, layer);
      }
      S("path", { d: way(many(300, (t) => P(t, f(t)))), class: "ri-graph" }, layer);
      S("path", { d: way([P(0, 1), P(0, 0), P(1, 0)]), class: "ri-axis" }, layer);
      says.innerHTML = inline(`Lower steps: about $${low.toFixed(4)}$. Upper steps: about $${high.toFixed(4)}$. The area lies between them. It is about $${all.toFixed(4)}$.`);
    };
    box.append(slider("Pieces", 1, 60, 1, n, (v) => ((n = v), draw())), says, choice([["square", "$x^2$"], ["root", "$\\sqrt x$"], ["circle", "An arc of a circle"]], which, (v) => ((which = v), draw())));
    draw();
  },

  barrel(box) {
    let which = "ball";
    const svg = picture(box, "0 0 640 360", "A body from the side, with three cuts beside it"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      const b = X.bodies[which], S1 = 100, P = (r, z) => [220 + S1 * r, 180 - 130 * z], zs = many(100, (t) => 2 * t - 1);
      S("path", { d: area([...zs.map((z) => P(b.out(z), z)), ...zs.map((z) => P(-b.out(-z), -z))]), class: "ri-body" }, layer);
      if (b.hole(0)) S("path", { d: area([P(-b.hole(0), -1), P(b.hole(0), -1), P(b.hole(0), 1), P(-b.hole(0), 1)]), class: "ri-hole" }, layer);
      [[1, 60], [0, 180], [-1, 300]].forEach(([z, y]) => {
        const [x0, y0] = P(b.out(z), z);
        S("line", { x1: 40, x2: 390, y1: y0, y2: y0, class: "ri-cut" }, layer);
        S("line", { x1: 390, x2: 418, y1: y0, y2: y, class: "ri-cut" }, layer);
        const R = 34;
        if (b.out(z) > 1e-6 && X.cut(b, z) > 1e-9) {
          S("circle", { cx: 475, cy: y, r: R * b.out(z), class: "ri-disc" }, layer);
          if (b.hole(z)) S("circle", { cx: 475, cy: y, r: R * b.hole(z), class: "ri-white" }, layer);
        } else S("circle", { cx: 475, cy: y, r: 4, class: "ri-dot" }, layer);
        word(layer, 585, y + 7, z ? "once" : "4 times");
      });
      const t = X.three(b), exact = Math.abs(t - b.all) < 1e-9;
      says.innerHTML = inline(`Three cuts: about $${t.toFixed(3)}$. True volume: about $${b.all.toFixed(3)}$. ${exact ? "**The two are equal, exactly.**" : "The two are different."}`);
    };
    box.append(says, choice(Object.entries(X.bodies).map(([k, b]) => [k, b.name]), which, (v) => ((which = v), draw())));
    draw();
  },

  hyperbola(box) {
    let a = 2, b = 3;
    const svg = picture(box, "0 0 640 360", "The graph of one over x, with two areas under it"), layer = group(svg), says = line(), P = (x, y) => [20 + 60 * x, 330 - 290 * y];
    const draw = () => {
      layer.replaceChildren();
      const under = (u, v, cls) => S("path", { d: area([P(u, 0), ...many(80, (t) => ((x) => P(x, 1 / x))(u + (v - u) * t)), P(v, 0)]), class: cls }, layer);
      under(1, a, "ri-dark");
      under(b, a * b, "ri-light");
      S("path", { d: way(many(300, (t) => ((x) => P(x, 1 / x))(0.95 + 9.35 * t))), class: "ri-graph" }, layer);
      S("path", { d: way([P(0, 1.1), P(0, 0), P(10.3, 0)]), class: "ri-axis" }, layer);
      const L = Math.log(a);
      says.innerHTML = inline(`Dark: from $1$ to $${a}$. Light: from $${b}$ to $${+(a * b).toFixed(2)}$. Each of them has the area $L(${a})${a === 1 ? " = 0" : ` \\approx ${L.toFixed(3)}`}$.`);
    };
    box.append(slider("$a$", 1, 2.5, 0.1, a, (v) => ((a = v), draw())), slider("$b$", 1, 4, 0.1, b, (v) => ((b = v), draw())), says);
    draw();
  },

  sweep(box) {
    let which = "ring", t = 0.6;
    // how the picture of each is laid: scale, place of the origin, and place of the fixed point on the right
    const LAY = { ring: [100, 180, 180, 500, 180], dog: [130, 20, 245, 485, 115], arch: [62, 30, 250, 540, 240] };
    const svg = picture(box, "0 0 640 360", "A segment that runs along a curve, and the same segment turning around a point"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      const s = X.sweeps[which], [k, ox, oy, fx, fy] = LAY[which], P = ([x, y]) => [ox + k * x, oy - k * y];
      const turn = (u) => [fx + k * s.long(u) * Math.cos(s.angle(u)), fy - k * s.long(u) * Math.sin(s.angle(u))];
      const upto = many(160, (u) => u * t), whole = many(300, (u) => u);
      if (which === "dog") S("line", { x1: 5, x2: 455, y1: oy, y2: oy, class: "ri-axis" }, layer);
      if (which === "arch") for (const y of [0, 2]) S("line", { x1: 5, x2: 440, y1: oy - k * y, y2: oy - k * y, class: "ri-axis" }, layer);
      S("path", { d: area([...upto.map((u) => P(s.at(u))), ...upto.map((u) => P(X.tip(s, u))).reverse()]), class: "ri-swept" }, layer);
      S("path", { d: area([[fx, fy], ...upto.map(turn)]), class: "ri-swept" }, layer);
      S("path", { d: way(whole.map((u) => P(s.at(u)))), class: "ri-graph" }, layer);
      for (const [p, q] of [[P(s.at(t)), P(X.tip(s, t))], [[fx, fy], turn(t)]]) {
        S("path", { d: way([p, q]), class: "ri-seg" }, layer);
        S("circle", { cx: p[0], cy: p[1], r: 7, class: "ri-dot" }, layer);
      }
      const degrees = Math.round((Math.abs(s.angle(t) - s.angle(0)) * 180) / Math.PI);
      says.innerHTML = inline(`The segment has turned by about $${degrees}$ degrees. The two shaded areas are equal.`);
    };
    box.append(slider("Run", 0, 1, 0.01, t, (v) => ((t = v), draw())), says, choice([["ring", "Two circles"], ["dog", "The dog"], ["arch", "The arch"]], which, (v) => ((which = v), draw())));
    draw();
  },

  noodle(box) {
    let which = "needle", made = {}, next;
    const D = 110, svg = picture(box, "0 0 640 330", "Lined paper with some of the wires that were thrown"), layer = group(svg), says = line();
    const start = () => ((made = Object.fromEntries(Object.keys(X.wires).map((k) => [k, { n: 0, hits: 0 }]))), (next = X.random(12)));
    const NAME = { needle: "Needle", corner: "Corner", zigzag: "Zigzag", circle: "Circle" };
    let shown = [];
    const draw = () => {
      layer.replaceChildren();
      for (let i = 0; i <= 3; i++) S("line", { x1: 0, x2: 640, y1: D * i, y2: D * i, class: "ri-rule" }, layer);
      for (const w of shown) S("path", { d: way(w.map(([x, y]) => [x * D, y * D])), class: "ri-wire" }, layer);
      const { n, hits } = made[which];
      says.innerHTML = inline(n ? `${NAME[which]}: $${n}$ ${n === 1 ? "throw" : "throws"}, $${hits}$ ${hits === 1 ? "crossing" : "crossings"}. The average is about $${(hits / n).toFixed(3)}$.` : `${NAME[which]}: nothing has been thrown yet.`);
    };
    const toss = (n) => {
      const m = made[which];
      shown = [];
      for (let i = 0; i < n; i++) {
        const turn = 2 * Math.PI * next(), y = next(), x = 0.8 + 4.2 * next(), row = Math.floor(3 * next());
        m.n++;
        m.hits += X.crossed(which, turn, y);
        if (i >= n - 5) shown.push(X.place(X.wires[which], turn, x, y + row));
      }
      draw();
    };
    start();
    box.append(says, choice(Object.entries(NAME), which, (v) => ((which = v), (shown = []), draw())), buttons([["Throw once", () => toss(1)], ["$1\\,000$ times", () => toss(1000)], ["Start again", () => (start(), (shown = []), draw())]]));
    draw();
  },

  cube(box) {
    let a = 30, b = 40;
    const svg = picture(box, "0 0 640 330", "A cube, seen as the sun sees it"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      const faces = X.cube((a * Math.PI) / 180, (b * Math.PI) / 180), P = ([x, y]) => [320 + 175 * x, 165 - 175 * y];
      faces.forEach((f, i) => f.size > 1e-9 && S("path", { d: area(f.corners.map(P)), class: `ri-face${i}` }, layer));
      says.innerHTML = inline(`The shadow has about the area $${faces.reduce((s, f) => s + f.size, 0).toFixed(3)}$. The faces add about $${faces.map((f) => f.size.toFixed(3)).join("$, $")}$ to it.`);
    };
    box.append(slider("Turn", 0, 90, 1, a, (v) => ((a = v), draw())), slider("Tilt", 0, 90, 1, b, (v) => ((b = v), draw())), says);
    draw();
  },

  lantern(box) {
    let m = 8, n = 4;
    const svg = picture(box, "0 0 640 400", "A folded lantern made of triangles"), layer = group(svg), says = line();
    const P = ([x, y, z]) => [320 + 170 * x, 330 - 230 * z + 55 * y];
    const draw = () => {
      layer.replaceChildren();
      const all = [];
      for (let k = 0; k < n; k++) for (let i = 0; i < m; i++) {
        const o = k % 2, at = (r, j) => X.knot(m, n, r, j);
        all.push([0, at(k, i), at(k, i + 1), at(k + 1, i + o)], [1, at(k + 1, i), at(k + 1, i + 1), at(k, i + 1 - o)]);
      }
      const deep = (t) => t.slice(1).reduce((s, p) => s + p[1], 0);
      all.sort((p, q) => deep(p) - deep(q));
      for (const [up, ...t] of all) S("path", { d: area(t.map(P)), class: up ? "ri-tri1" : "ri-tri0" }, layer);
      says.innerHTML = inline(`$${2 * m * n}$ triangles with the area of about $${X.lantern(m, n).toFixed(3)}$ together. The cylinder has about $6.283$.`);
    };
    box.append(slider("Points", 3, 24, 1, m, (v) => ((m = v), draw())), slider("Rings", 1, 60, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },
};
