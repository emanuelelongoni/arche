// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, grip, group, inline } from "../draw.js";
import * as X from "./math.js";

const word = (g, x, y, t, cls = "") => { const n = S("text", { x, y, class: cls }, g); n.textContent = t; return n; };
const sign = (x) => String(x).replace("-", "−");

export const pieces = {
  bowl(box) {
    const f = { a: 1, h: 1, c: 1.5 };
    const svg = picture(box, "0 0 500 500", "Lines of equal height round a level place"), says = line(), layer = group(svg);
    S("rect", { x: 2, y: 2, width: 496, height: 496, class: "qu-frame" }, svg);
    const draw = () => {
      layer.replaceChildren();
      const N = 720;
      for (let k = 1; k <= 6; k++) for (const s of [1, -1]) {
        let d = "", on = false;
        for (let i = 0; i <= N; i++) {
          const t = (2 * Math.PI * i) / N, x = Math.cos(t), y = Math.sin(t), q = s * (f.a * x * x + f.h * x * y + f.c * y * y), r = q > 0 ? 62 * Math.sqrt((k * 1.4) / q) : Infinity;
          if (r < 420) (d += `${on ? "L" : "M"}${(250 + r * x).toFixed(1)} ${(250 - r * y).toFixed(1)}`), (on = true); else on = false;
        }
        if (d) S("path", { d, class: s > 0 ? "qu-up" : "qu-down" }, layer);
      }
      S("circle", { cx: 250, cy: 250, r: 6, class: "qu-mid" }, layer);
      says.innerHTML = inline(`The height is $${f.a.toFixed(1)}\\,x^2 ${f.h < 0 ? "-" : "+"} ${Math.abs(f.h).toFixed(1)}\\,xy ${f.c < 0 ? "-" : "+"} ${Math.abs(f.c).toFixed(1)}\\,y^2$.`);
    };
    const one = (k, l) => slider(l, -2, 2, 0.1, f[k], (v) => ((f[k] = Math.round(10 * v) / 10), draw()));
    box.append(says, one("a", "Before $x^2$"), one("h", "Before $xy$"), one("c", "Before $y^2$"));
    draw();
  },

  towns(box) {
    const d = [[0, 3, 5, 8], [3, 0, 9, 6], [5, 9, 0, 4], [8, 6, 4, 0]], P = [[320, 270], [320, 40], [590, 450], [50, 450]];
    const svg = picture(box, "0 0 640 500", "Four villages and the six distances between them"), says = line();
    svg.removeAttribute("role");
    const nums = [];
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) S("path", { d: `M${P[i]}L${P[j]}`, class: "qu-road" }, svg);
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) {
      const g = group(svg), x = (P[i][0] + P[j][0]) / 2, y = (P[i][1] + P[j][1]) / 2;
      S("circle", { cx: x, cy: y, r: 27, class: "qu-knob" }, g), nums.push([word(g, x, y + 9, "", "qu-big"), i, j]);
      press(g, `Distance between ${i} and ${j}`, () => ((d[i][j] = d[j][i] = d[i][j] === 9 ? 3 : d[i][j] + 1), draw()));
    }
    P.forEach(([cx, cy], i) => (S("circle", { cx, cy, r: 20, class: "qu-town" }, svg), word(svg, cx, cy + 8, i, "qu-white")));
    const draw = () => {
      for (const [t, i, j] of nums) t.textContent = d[i][j];
      const bad = X.badTriangle(d), [p, m] = X.signs(X.distances(d));
      says.innerHTML = inline(bad ? `The triangle of the villages $${bad.join("$, $")}$ cannot be drawn: one side is too long.` : m ? "All four triangles can be drawn. And yet **there are no such places**, in no space." : p < 3 ? "**There is a flat map** with these distances." : "There is no flat map, but **there is a model in space**.");
    };
    box.append(says);
    draw();
  },

  trip(box) {
    let P = [4, 1.5];
    const svg = picture(box, "0 0 520 560", "The ways of two sisters through place and time"), says = line();
    svg.removeAttribute("role");
    const at = ([t, x]) => [260 + 48 * x, 520 - 48 * t];
    S("path", { d: `M${at([0, 0])}L${at([5, 5])}L${at([10, 0])}L${at([5, -5])}Z`, class: "qu-light" }, svg);
    S("path", { d: `M${at([0, 0])}L${at([10, 0])}`, class: "qu-home" }, svg);
    const way = S("path", { class: "qu-away" }, svg);
    word(svg, 430, 130, "light"), word(svg, 260, 30, "10 years"), word(svg, 260, 552, "0");
    const g = grip(svg, { label: () => `The event P after ${P[0].toFixed(1)} years at the distance ${Math.abs(P[1]).toFixed(1)}`, cls: "qu-grip", step: 12, at: () => at(P), to: ([x, y]) => {
      const t = Math.min(9.9, Math.max(0.1, (520 - y) / 48)), r = Math.min(t, 10 - t) * 0.995;
      P = [t, Math.min(r, Math.max(-r, (x - 260) / 48))], draw();
    } });
    const draw = () => {
      way.setAttribute("d", `M${at([0, 0])}L${at(P)}L${at([10, 0])}`), g.draw();
      const a = X.clock(P[0], P[1]), b = X.clock(10 - P[0], P[1]);
      says.innerHTML = inline(`At home $10$ years pass. On the journey it is $${a.toFixed(2)} + ${b.toFixed(2)} = ${(a + b).toFixed(2)}$ years.`);
    };
    box.append(says);
    draw();
  },

  roots(box) {
    let p = 1, q = -1;
    const svg = picture(box, "0 0 720 420", "The curve of a cubic, and three signs"), says = line();
    S("path", { d: "M20 210H460M240 10V410", class: "qu-axis" }, svg);
    const way = S("path", { class: "qu-curve" }, svg), zeros = group(svg), row = group(svg);
    word(svg, 595, 110, "the signs");
    const draw = () => {
      let d = "", on = false; zeros.replaceChildren(), row.replaceChildren();
      const f = (t) => t * t * t + p * t + q, px = (t) => 240 + 84 * t;
      for (let i = 0; i <= 260; i++) { const t = -2.6 + i / 50, y = 210 - 21 * f(t); if (y > 8 && y < 412) (d += `${on ? "L" : "M"}${px(t).toFixed(1)} ${y.toFixed(1)}`), (on = true); else on = false; }
      way.setAttribute("d", d);
      const [a, b, c] = X.signs(X.hermite(p, q));
      [...Array(a).fill("+"), ...Array(b).fill("−"), ...Array(c).fill("0")].forEach((s, i) => { S("rect", { x: 502 + 66 * i, y: 150, width: 56, height: 72, rx: 8, class: s === "+" ? "qu-plus" : s === "−" ? "qu-minus" : "qu-none" }, row), word(row, 530 + 66 * i, 199, s, "qu-sign"); });
      says.innerHTML = inline(`$t^3 ${p < 0 ? "-" : "+"} ${Math.abs(p).toFixed(2)}\\,t ${q < 0 ? "-" : "+"} ${Math.abs(q).toFixed(2)}$`);
    };
    box.append(says, slider("The number p", -4, 2, 0.25, p, (v) => ((p = v), draw())), slider("The number q", -4, 4, 0.25, q, (v) => ((q = v), draw())));
    draw();
  },

  guests(box) {
    let pairs = [[0, 1], [1, 2], [3, 4]], first = null;
    const svg = picture(box, "0 0 520 480", "Six guests and who knows whom"), says = line();
    svg.removeAttribute("role");
    const P = Array.from({ length: 6 }, (_, i) => [260 + 190 * Math.sin((i * Math.PI) / 3), 240 - 190 * Math.cos((i * Math.PI) / 3)]), layer = group(svg);
    const knobs = P.map(([cx, cy], i) => { const g = group(svg); S("circle", { cx, cy, r: 30, class: "qu-guest" }, g), word(g, cx, cy + 9, i + 1, "qu-big"); press(g, `Guest ${i + 1}`, () => hit(i)); return g; });
    const draw = () => {
      layer.replaceChildren();
      for (const [i, j] of pairs) S("path", { d: `M${P[i]}L${P[j]}`, class: "qu-know" }, layer);
      knobs.forEach((g, i) => g.setAttribute("class", `press ${i === first ? "qu-held" : ""}`));
      const n = X.even(6, pairs);
      says.innerHTML = inline(`Of the $64$ choices $${n}$ are even and $${64 - n}$ are odd.`);
    };
    const hit = (i) => {
      if (first === null) first = i;
      else if (first === i) first = null;
      else { const a = Math.min(first, i), b = Math.max(first, i), k = pairs.findIndex(([x, y]) => x === a && y === b); if (k < 0) pairs.push([a, b]); else pairs.splice(k, 1); first = null; }
      draw();
    };
    const all = P.flatMap((_, i) => P.map((_, j) => [i, j]).filter(([a, b]) => a < b));
    box.append(says, buttons([["By chance", () => ((pairs = all.filter(() => Math.random() < 0.5)), (first = null), draw())], ["Nobody knows anybody", () => ((pairs = []), (first = null), draw())]]));
    draw();
  },

  river(box) {
    const forms = { "x^2 + 5y^2": [1, 0, 5], "10x^2 + 14xy + 5y^2": [10, 14, 5], "x^2 - 7y^2": [1, 0, -7] };
    let name = "10x^2 + 14xy + 5y^2", b = [[1, 0], [0, 1]];
    const svg = picture(box, "0 0 640 400", "A border between two regions, and the four roads at its ends"), says = line();
    svg.removeAttribute("role");
    const land = group(svg);
    S("path", { d: "M200 200H440M200 200L70 50M200 200L70 350M440 200L570 50M440 200L570 350", class: "qu-river" }, svg);
    const text = group(svg);
    const road = (k, x, y, t) => { const g = group(svg); S("circle", { cx: x, cy: y, r: 30, class: "qu-knob" }, g), word(g, x, y + 10, t, "qu-big"); press(g, { ru: "Up on the right", rd: "Down on the right", lu: "Up on the left", ld: "Down on the left" }[k], () => ((b = X.roads[k](b)), draw())); };
    road("ru", 531, 95, "↗"), road("rd", 531, 305, "↘"), road("lu", 109, 95, "↖"), road("ld", 109, 305, "↙");
    const draw = () => {
      const q = forms[name], [u, w] = b, val = [[u, 320, 92], [w, 320, 312], [X.plus(u, w), 520, 208], [X.minus(u, w), 120, 208]];
      const area = ["70 50H570L440 200H200Z", "70 350H570L440 200H200Z", "570 50V350L440 200Z", "70 50V350L200 200Z"];
      land.replaceChildren(), text.replaceChildren();
      val.forEach(([v, x, y], i) => {
        const [c, d] = v[0] < 0 || (v[0] === 0 && v[1] < 0) ? [-v[0], -v[1]] : v, z = X.at(q, v);
        S("path", { d: `M${area[i]}`, class: z > 0 ? "qu-land" : "qu-sea" }, land);
        word(text, x, y, sign(z), "qu-sign"), word(text, x, y + 30, `(${sign(c + 0)}, ${sign(d + 0)})`);
      });
      says.innerHTML = inline(`The form is $${name}$. In each region stands its value, and below it the pair of whole numbers.`);
    };
    const go = (k) => ((name = k), (b = [[1, 0], [0, 1]]), draw());
    const pick = choice([["10x^2 + 14xy + 5y^2", "10x² + 14xy + 5y²"], ["x^2 + 5y^2", "x² + 5y²"], ["x^2 - 7y^2", "x² − 7y²"]], name, go);
    box.append(says, pick);
    draw();
  },
};
