// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, group, inline } from "../draw.js";
import * as X from "./math.js";

const neat = (x, d = 2) => { const t = String(+(+x).toFixed(d)); return (t === "-0" ? "0" : t).replace("-", "−"); };
const word = (g, x, y, t, cls = "") => (S("text", { x, y, class: cls }, g).textContent = t);

export const pieces = {
  keypad(box) {
    let typed = [];
    const svg = picture(box, "0 0 560 400", "The keys of a telephone and how many numbers the knight can type"), says = line(), sums = X.counts(7);
    svg.removeAttribute("role");
    const nodes = {};
    for (const k of X.keys) {
      const [x, y] = X.where(k), g = group(svg);
      S("rect", { x: 20 + 96 * x, y: 10 + 96 * y, width: 86, height: 86, rx: 12, class: "an-key" }, g), word(g, 63 + 96 * x, 64 + 96 * y, k, "an-big");
      press(g, `Key ${k}`, () => go(k)), (nodes[k] = g);
    }
    word(svg, 372, 34, "digits"), word(svg, 480, 34, "numbers");
    const list = sums.map((s, i) => { const g = group(svg); S("rect", { x: 330, y: 46 + 48 * i, width: 210, height: 42, class: "an-row" }, g), word(g, 372, 75 + 48 * i, i + 1), word(g, 480, 75 + 48 * i, s); return g; });
    const draw = () => {
      const last = typed.at(-1), free = last === undefined ? X.keys : X.jumps(last);
      for (const k of X.keys) nodes[k].setAttribute("class", `press ${k === last ? "an-now" : free.includes(k) && typed.length < 7 ? "an-free" : ""}`);
      list.forEach((g, i) => g.setAttribute("class", i + 1 === typed.length ? "an-hit" : ""));
      says.innerHTML = inline(!typed.length ? "Press the key on which the knight begins." : `Typed: **${typed.join(" ")}**. ${typed.length === 7 ? "That is one of the $1256$ numbers with $7$ digits. Start again." : !free.length ? "From the $5$ the knight cannot go on. Start again." : `It can go on to ${free.map((k) => `$${k}$`).join(", ")}.`}`);
    };
    const go = (k) => { const last = typed.at(-1); if (typed.length === 7) return; if (last === undefined || X.jumps(last).includes(k)) typed.push(k), draw(); else says.innerHTML = inline(`From $${last}$ the knight cannot reach $${k}$.`); };
    box.append(says, buttons([["Start again", () => ((typed = []), draw())]]));
    draw();
  },

  listen(box) {
    const s = [1, 0, 0, 1, 1, 1, 0, 1];
    const svg = picture(box, "0 0 720 170", "Eight signs that were heard, and six that the shortest rule predicts"), says = line();
    svg.removeAttribute("role");
    const cell = (i, g, cls) => { const x = 8 + 50 * i + (i > 7 ? 12 : 0); S("rect", { x, y: 48, width: 46, height: 62, rx: 6, class: cls }, g); return S("text", { x: x + 23, y: 89, class: "an-big" }, g); };
    word(svg, 206, 32, "heard"), word(svg, 566, 32, "what the rule expects");
    const seen = s.map((_, i) => { const g = group(svg), t = cell(i, g, "an-heard"); press(g, `Sign ${i + 1}`, () => ((s[i] ^= 1), draw())); return t; });
    const next = [8, 9, 10, 11, 12, 13].map((i) => cell(i, group(svg), "an-next"));
    const bar = S("rect", { x: 8, y: 124, height: 12, class: "an-bar" }, svg);
    const draw = () => {
      const r = X.shortest(s);
      seen.forEach((t, i) => (t.textContent = s[i])), X.goOn(s, r, 6).forEach((x, i) => (next[i].textContent = x));
      bar.setAttribute("width", Math.max(0, 50 * r.L - 4));
      says.innerHTML = inline(X.spoken(r));
    };
    box.append(says, buttons([["Throw a coin eight times", () => (s.forEach((_, i) => (s[i] = Math.random() < 0.5 ? 0 : 1)), draw())]]));
    draw();
  },

  loops(box) {
    let k = 0, net = X.nets[0];
    const svg = picture(box, "0 0 520 460", "A net of points with a walk and loops"), says = line();
    svg.removeAttribute("role");
    const R = 158, at = (p) => { const a = (2 * Math.PI * p) / net.n; return [260 + R * Math.sin(a), 230 - R * Math.cos(a)]; };
    const arrow = (g, p, q, cls, bend) => {
      const [x, y] = at(p), [u, v] = at(q);
      if (p === q) {
        const a = (2 * Math.PI * p) / net.n, ox = Math.sin(a), oy = -Math.cos(a), px = -oy, py = ox, s = bend;
        const A = [x + 20 * ox + 14 * px, y + 20 * oy + 14 * py], B = [x + 24 * ox - 15 * px, y + 24 * oy - 15 * py];
        S("path", { d: `M${A}C${[x + s * ox + 40 * px, y + s * oy + 40 * py]} ${[x + s * ox - 40 * px, y + s * oy - 40 * py]} ${B}`, class: cls }, g);
        tip(g, B, [-ox * 0.8 + px * 0.6, -oy * 0.8 + py * 0.6], cls);
        return;
      }
      const L = Math.hypot(u - x, v - y), nx = (v - y) / L, ny = -(u - x) / L, c = [(x + u) / 2 + bend * nx, (y + v) / 2 + bend * ny];
      const cut = (P, r) => { const l = Math.hypot(c[0] - P[0], c[1] - P[1]); return [P[0] + (r * (c[0] - P[0])) / l, P[1] + (r * (c[1] - P[1])) / l]; };
      const A = cut([x, y], 26), B = cut([u, v], 32), l = Math.hypot(u - c[0], v - c[1]);
      S("path", { d: `M${A}Q${c} ${B}`, class: cls }, g), tip(g, B, [(u - c[0]) / l, (v - c[1]) / l], cls);
    };
    const tip = (g, [x, y], [a, b], cls) => S("path", { d: `M${[x + 9 * a, y + 9 * b]}L${[x - 9 * a - 8 * b, y - 9 * b + 8 * a]}L${[x - 9 * a + 8 * b, y - 9 * b - 8 * a]}Z`, class: `${cls}-tip` }, g);
    let layer, knobs = [];
    const build = () => {
      svg.replaceChildren(), (layer = group(svg)), (knobs = []);
      for (let p = 0; p < net.n; p++) {
        const g = group(svg), [cx, cy] = at(p);
        S("circle", { cx, cy, r: 22, class: "an-dot" }, g), word(g, cx, cy + 8, p + 1), press(g, `Point ${p + 1}`, () => hit(p)), knobs.push(g);
      }
    };
    const draw = () => {
      layer.replaceChildren();
      const seen = {}, bend = (p, q) => { const key = `${p},${q}`; seen[key] = (seen[key] || 0) + 1; return 22 + 26 * (seen[key] - 1); };
      for (const l of net.loops) l.forEach((p, i) => { const q = l[(i + 1) % l.length]; arrow(layer, p, q, "an-loop", p === q ? 78 : bend(p, q)); });
      net.walk.slice(1).forEach((q, i) => { const p = net.walk[i]; arrow(layer, p, q, "an-walk", p === q ? 78 : bend(p, q)); });
      const [x, y] = at(net.walk[0]);
      S("circle", { cx: x, cy: y, r: 30, class: "an-begin" }, layer);
      const s = net.loops.length, w = net.walk.length - 1;
      says.innerHTML = inline(`The walk goes ${net.walk.map((p) => p + 1).join(", ")}. It has $${w}$ ${w === 1 ? "step" : "steps"}, and there ${s === 1 ? "is $1$ loop" : `are $${s}$ loops`}, so the sign is ${s % 2 ? "minus" : "plus"}.`);
    };
    const hit = (p) => {
      const h = X.happens(net);
      if (p !== h.at) { says.innerHTML = inline(net.walk.includes(p) ? `Something happens before one comes to do anything at $${p + 1}$, or nothing happens there. Go along the walk ${net.walk.map((q) => q + 1).join(", ")} once more.` : `The walk ${net.walk.map((q) => q + 1).join(", ")} never comes to $${p + 1}$.`); return; }
      net = X.exchange(net), draw();
    };
    box.append(says, buttons([["Another net", () => ((k = (k + 1) % X.nets.length), (net = X.nets[k]), build(), draw())]]));
    build(), draw();
  },

  cube(box) {
    let v = [6, 0, 0, 0, 0, 0], n = 0;
    const svg = picture(box, "0 0 640 620", "The faces of a cube laid flat, and the three parts of the numbers on them"), says = line();
    svg.removeAttribute("role");
    const spot = [[1, 0], [0, 1], [1, 1], [2, 1], [3, 1], [1, 2]], main = [], small = [[], [], []];
    const net = (x0, y0, w, cls, list, live, to = svg) => spot.forEach(([a, b], i) => {
      const g = group(to), x = x0 + a * w, y = y0 + b * w;
      S("rect", { x, y, width: w, height: w, class: cls }, g);
      const t = S("text", { x: x + w / 2, y: y + w / 2 + 8, class: live ? "an-big" : "an-small" }, g);
      if (live) press(g, `Face ${i + 1}`, () => ((v = v.map((z, j) => z + (j === i))), (n = 0), draw()));
      list.push(t);
    });
    net(120, 10, 100, "an-face", main, true);
    const apart = group(svg, { style: "visibility:hidden" });
    [6, 220, 434].forEach((x, k) => (net(x, 396, 50, "an-part", small[k], false, apart), word(apart, x + 100, 584, ["a step leaves it", "a step makes it 0", "a step takes −½ of it"][k], "an-note")));
    word(apart, 320, 366, "The numbers above are the sum of these three:");
    const draw = () => {
      main.forEach((t, i) => (t.textContent = neat(v[i], 3)));
      X.partsCube(v).forEach((p, k) => p.forEach((x, i) => (small[k][i].textContent = neat(x))));
      const d = Math.max(...v) - Math.min(...v);
      says.innerHTML = inline(`${n ? `After $${n}$ ${n === 1 ? "step" : "steps"} the` : "The"} largest and the smallest number differ by $${+d.toFixed(4)}$.`);
    };
    box.append(says, buttons([["One step", () => ((v = X.stepCube(v)), n++, draw())], ["Only the top face", () => ((v = [6, 0, 0, 0, 0, 0]), (n = 0), draw())], ["Opposite numbers", () => ((v = [3, 1, -2, -1, 2, -3]), (n = 0), draw())], ["Equal opposites", () => ((v = [4, -1, -3, -1, -3, 4]), (n = 0), draw())], ["Take it apart", () => (apart.style.visibility = apart.style.visibility ? "" : "hidden")]]));
    draw();
  },

  orders(box) {
    let n = 2, k = 3, T = [];
    const svg = picture(box, "0 0 720 450", "Some tables of numbers and their signed sum over all orders"), says = line();
    const table = (A, x0, y0, w, h, cls, big) => {
      const m = A.length;
      A.forEach((r, i) => r.forEach((z, j) => word(svg, x0 + w * (j + 0.5), y0 + h * (i + 0.5) + 8, neat(z), big ? "an-big" : "")));
      for (const [a, s] of [[x0, 1], [x0 + w * m, -1]]) S("path", { d: `M${a + 7 * s} ${y0}H${a}V${y0 + h * m}H${a + 7 * s}`, class: cls }, svg);
    };
    const deal = () => (T = Array.from({ length: 6 }, () => Array.from({ length: n }, () => Array.from({ length: n }, () => Math.floor(Math.random() * 5) - 2))));
    const draw = () => {
      const l = T.slice(0, k), Z = X.allOrders(l), none = Z.flat().every((x) => x === 0), f = [0, 1, 2, 6, 24, 120, 720][k];
      svg.replaceChildren();
      l.forEach((A, i) => { const w = [0, 90, 76, 62][n]; table(A, 120 + 240 * (i % 3) - (w * n) / 2, 12 + 17 * (3 - n) + 128 * Math.floor(i / 3), w, 34, "an-bracket"); });
      word(svg, 360, 292, `The signed sum over all ${f} orders:`);
      const w = n === 1 ? 160 : 118;
      table(Z, 360 - (w * n) / 2, 314 + 20 * (3 - n), w, 40, `an-bracket${none ? " an-gold" : ""}`, true);
      says.innerHTML = inline(none ? "**The sum is zero.** Is that chance? Take other tables." : "The sum is not zero.");
    };
    box.append(says, choice([[1, "One row"], [2, "Two rows"], [3, "Three rows"]], n, (v) => ((n = v), deal(), draw())), slider("Number of tables", 2, 6, 1, k, (v) => ((k = v), draw())), buttons([["Other tables", () => (deal(), draw())]]));
    do deal(); while (X.allOrders(T.slice(0, k)).flat().every((x) => x === 0));
    draw();
  },

  differences(box) {
    const even = [1, 3, -2, 4];
    const svg = picture(box, "0 0 734 330", "A list of numbers and under it its differences, with a zero under each of the first places"), says = line();
    const draw = () => {
      const a = X.fill(even), t = X.rows(a, 4);
      svg.replaceChildren();
      a.forEach((_, i) => word(svg, 125 + 80 * i, 26, i, "an-note")), word(svg, 40, 26, "place", "an-note");
      t.forEach((r, i) => {
        word(svg, 40, 74 + 58 * i, i ? `row ${i}` : "list", "an-note");
        r.forEach((x, j) => {
          const z = i > 0 && j === i - 1, free = !i && j % 2 === 0;
          S("rect", { x: 88 + 80 * j, y: 42 + 58 * i, width: 74, height: 50, rx: 6, class: z ? "an-zero" : free ? "an-heard" : "an-next" }, svg), word(svg, 125 + 80 * j, 75 + 58 * i, neat(x));
        });
      });
      says.innerHTML = inline(`Under the places $0$, $1$, $2$, $3$ there is a zero in the rows $1$, $2$, $3$, $4$. The whole row $4$ ${t[4].every((x) => x === 0) ? "is zero, so this list belongs to a polynomial of degree at most $3$." : "is not zero."}`);
    };
    box.append(says, ...[0, 2, 4, 6].map((p, i) => slider(`Place $${p}$`, -5, 5, 1, even[i], (v) => ((even[i] = v), draw()))));
    draw();
  },
};
