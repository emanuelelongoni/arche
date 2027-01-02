// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as X from "./math.js";

const { PI, log } = Math;
const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "word") => (S("text", { x, y, class: cls }, svg).textContent = text);
const names = (o) => Object.entries(o).map(([k, v]) => [k, v.name]);
/** A curve over the width of the picture; y is given in units of the picture, and what lies outside is left out. */
const curve = (svg, f, x0, x1, y0, y1, cls, n = 500) => { let p = []; const end = () => (p.length > 1 && S("polyline", { points: pts(p), class: cls }, svg), (p = [])); for (let i = 0; i <= n; i++) { const [x, y] = f(i / n); if (x >= x0 && x <= x1 && y >= y0 && y <= y1) p.push([x, y]); else end(); } end(); };

export const pieces = {
  sums(box) {
    let n = 3, kind = "sin";
    const svg = picture(box, "0 0 760 380", "A sum of waves between 0 and pi"), says = line(), W = 720;
    const draw = () => {
      svg.replaceChildren();
      const f = kind === "sin" ? X.sines : X.cosines, U = kind === "sin" ? 150 : 62, y0 = kind === "sin" ? 320 : 310;
      S("line", { x1: 0, x2: 760, y1: y0, y2: y0, class: "axis" }, svg), word(svg, 20, y0 + 32, "0", "word word--mid word--name"), word(svg, 20 + W, y0 + 32, "π", "word word--mid word--name");
      if (kind === "sin") S("line", { x1: 20, y1: y0 - (U * PI) / 2, x2: 20 + W, y2: y0, class: "aim" }, svg);
      let lo = Infinity, hi = -Infinity;
      for (let i = 1; i < 800; i++) { const v = f(n, (PI * i) / 800); lo = Math.min(lo, v), (hi = Math.max(hi, v)); }
      curve(svg, (t) => [20 + W * t, y0 - U * f(n, PI * t)], 0, 760, 0, 380, "curve", 700);
      if (kind === "cos") hi = X.cosines(n, 0);
      says.innerHTML = inline(kind === "sin" ? `$${n}$ ${n === 1 ? "wave" : "waves"}. The highest point is at about $${hi.toFixed(2)}$.` : `$${n}$ ${n === 1 ? "wave" : "waves"}. The highest point is at $${hi.toFixed(2)}$, the lowest at about $${lo.toFixed(2)}$.`);
    };
    box.append(says, slider("Number of waves", 1, 40, 1, n, (v) => ((n = v), draw())), choice([["sin", "Sines"], ["cos", "Cosines"]], kind, (v) => ((kind = v), draw())));
    draw();
  },

  ellipse(box) {
    let n = 8, b = 0.5;
    const svg = picture(box, "0 0 760 420", "An ellipse with points on it, and its perimeter"), says = line();
    const draw = () => {
      svg.replaceChildren();
      S("ellipse", { cx: 380, cy: 125, rx: 230, ry: 230 * b * 0.5 + 0, class: "ring" }, svg).setAttribute("ry", 230 * b);
      for (let j = 0; j < n; j++) { const t = (2 * PI * j) / n; S("circle", { cx: 380 + 230 * Math.cos(t), cy: 125 - 230 * b * Math.sin(t), r: 8, class: "me" }, svg); }
      const T = X.around(b, 4096), v = X.around(b, n), a = v.toFixed(10), w = T.toFixed(10);
      word(svg, 150, 285, `from ${n} points`, "word word--name"), word(svg, 150, 365, "the true value", "word word--name");
      const t = S("text", { x: 150, y: 325, class: "digits" }, svg);
      let good = true;
      [...a].forEach((c, i) => { good &&= c === w[i]; S("tspan", { class: good ? "good" : "bad" }, t).textContent = c; });
      word(svg, 150, 405, w, "digits");
      says.innerHTML = inline(`Correct digits after the point: $${Math.min(10, X.right(v, T))}$.`);
    };
    box.append(says, slider("Number of points", 2, 48, 2, n, (v) => ((n = v), draw())), choice([[0.5, "Half as high as wide"], [0.2, "Flatter"], [0.05, "Very flat"]], b, (v) => ((b = v), draw())));
    draw();
  },

  means(box) {
    let N = 6, kind = "hills", how = "sum";
    const svg = picture(box, "0 0 760 360", "A function and what the waves make of it"), says = line(), at = (u, v) => [760 * u, 285 - 205 * v], all = {};
    const draw = () => {
      svg.replaceChildren();
      const p = X.shapes[kind].p, c = (all[kind] ??= Array.from({ length: 130 }, (_, n) => X.share(p, n)));
      S("polyline", { points: pts(p.map(([u, v]) => at(u, v))), class: "aim" }, svg);
      curve(svg, (u) => at(u, X.build(c, X.weights[how], N, 2 * PI * u)), 0, 760, 0, 360, "curve", 600);
      let worst = 0;
      for (let j = 0; j < 400; j++) worst = Math.max(worst, Math.abs(X.build(c, X.weights[how], N, (2 * PI * j) / 400) - X.height(p, j / 400)));
      const what = { sum: `The sum up to $N = ${N}$.`, mean: `The average of the first $${N}$ sums.`, late: `The average of the sums from $${N}$ to $${2 * N - 1}$.` }[how];
      says.innerHTML = inline(kind === "jump" ? `${what} At a jump no sum of waves can be near to both sides.` : `${what} The largest distance is about $${worst.toFixed(3)}$.`);
    };
    box.append(says, slider("$N$", 1, 60, 1, N, (v) => ((N = v), draw())), choice([["sum", "The sum"], ["mean", "Average from the start"], ["late", "Late average"]], how, (v) => ((how = v), draw())), choice(names(X.shapes), kind, (v) => ((kind = v), draw())));
    draw();
  },

  signs(box) {
    const n = 16, ours = Array.from({ length: n }, (_, k) => X.sign(k));
    let a = Array(n).fill(1);
    const svg = picture(box, "0 0 760 440", "Sixteen signs and the size of the sum"), says = line();
    const draw = (hold) => {
      svg.replaceChildren();
      const U = 19, y0 = 340, cells = [];
      for (const [v, t] of [[4, "4"], [Math.sqrt(32), "5.66"]]) S("line", { x1: 46, x2: 760, y1: y0 - U * v, y2: y0 - U * v, class: "dash" }, svg), word(svg, 0, y0 - U * v + 7, t, "word word--name");
      S("line", { x1: 0, x2: 760, y1: y0, y2: y0, class: "axis" }, svg);
      curve(svg, (t) => [46 + 714 * t, y0 - U * X.size(a, PI * t)], 0, 760, 0, 440, "curve", 400);
      a.forEach((v, k) => {
        const g = S("g", {}, svg), x = 2 + 47.5 * k;
        S("rect", { x, y: 372, width: 43, height: 60, rx: 5, class: v > 0 ? "plus" : "minus" }, g), (S("text", { x: x + 21.5, y: 412, class: v > 0 ? "mark" : "mark mark--minus" }, g).textContent = v > 0 ? "+" : "−");
        press(g, `Sign ${k}: ${v > 0 ? "plus" : "minus"}`, () => ((a[k] = -a[k]), draw(k))), cells.push(g);
      });
      if (hold !== undefined) cells[hold].focus();
      says.innerHTML = inline(`The highest point is at about $${X.top(a).toFixed(2)}$.`);
    };
    box.append(says, buttons([["All plus", () => ((a = Array(n).fill(1)), draw())], ["By chance", () => ((a = a.map(() => (Math.random() < 0.5 ? 1 : -1))), draw())], ["A rule", () => ((a = [...ours]), draw())]]));
    draw();
  },

  loudest(box) {
    const N = 64, a = X.nearly(N);
    let k = 16, loud = true;
    const svg = picture(box, "0 0 760 400", "A sum of some of the 64 waves, and of all"), says = line(), U = 8.6, y0 = 380;
    const at = (b) => (t) => [40 + 710 * (0.5 + 0.5 * Math.sign(t - 0.5) * Math.abs(2 * t - 1) ** 2), y0 - U * X.size(b, PI * Math.sign(t - 0.5) * Math.abs(2 * t - 1) ** 2)];
    const draw = () => {
      svg.replaceChildren();
      for (const v of [0, 20, 40]) S("line", { x1: 40, x2: 750, y1: y0 - U * v, y2: y0 - U * v, class: v ? "dash" : "axis" }, svg), word(svg, 0, y0 - U * v + 6, `${v}`, "word word--name");
      const b = X.first(a, k, loud);
      curve(svg, at(a), 0, 760, 0, 400, "whole", 500), curve(svg, at(b), 0, 760, 0, 400, "curve", 500);
      says.innerHTML = inline(`All $64$ waves together reach $${X.top(a).toFixed(1)}$. The ${loud ? "loudest" : "first"} $${k}$ reach $${X.top(b).toFixed(1)}$.`);
    };
    box.append(says, slider("How many waves", 1, 64, 1, k, (v) => ((k = v), draw())), choice([[true, "The loudest first"], [false, "In their order"]], true, (v) => ((loud = v), draw())));
    draw();
  },

  factor(box) {
    let N = 5;
    const svg = picture(box, "0 0 760 360", "The weight of the partial sum"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const y0 = 250, U = 210 / (2 * N + 1), at = (t) => [380 + 370 * t, y0 - U * X.weight(N, PI * t)], M = 2 * N + 1;
      for (let j = -N - 1; j <= N; j++) { const a = Math.max(-1, (2 * (j < 0 ? j : j)) / M), b = Math.min(1, (2 * (j + 1)) / M); if (j === -1) continue; const p = [[at(a)[0], y0]]; for (let i = 0; i <= 20; i++) p.push(at(a + ((b - a) * i) / 20)); p.push([at(b)[0], y0]); S("polygon", { points: pts(p), class: (j < 0 ? -j - 1 : j) % 2 ? "under" : "over" }, svg); }
      { const p = [[at(-2 / M)[0], y0]]; for (let i = 0; i <= 40; i++) p.push(at(-2 / M + ((2 / M) * i) / 40)); p.push([380, y0]); S("polygon", { points: pts(p), class: "over" }, svg); }
      S("line", { x1: 0, x2: 760, y1: y0, y2: y0, class: "axis" }, svg);
      says.innerHTML = inline(`$N = ${N}$. Golden minus grey gives the mean $1$. Golden plus grey gives $${X.factor(N).toFixed(2)}$.`);
    };
    box.append(says, slider("$N$", 1, 60, 1, N, (v) => ((N = v), draw())));
    draw();
  },

  twins(box) {
    let N = 12, kind = "sin";
    const svg = picture(box, "0 0 760 400", "A sum of waves with slowly falling shares"), says = line(), aims = {}, y0 = 300, U = 34, at = (x, v) => [20 + (720 * x) / PI, y0 - U * v];
    const draw = () => {
      svg.replaceChildren();
      const aim = (aims[kind] ??= Array.from({ length: 240 }, (_, i) => { const x = 0.02 + (PI - 0.02) * (i / 239) ** 2; return [x, X.limit(kind, x)]; }));
      S("line", { x1: 0, x2: 760, y1: y0, y2: y0, class: "axis" }, svg);
      curve(svg, (t) => at(...aim[Math.round(t * 239)]), 0, 760, 0, 400, "aim", 239);
      curve(svg, (t) => at(PI * t, X.twin(kind, N, PI * t)), 0, 760, 0, 400, "curve", 900);
      says.innerHTML = inline(`The ${kind === "sin" ? "sines" : "cosines"} up to $n = ${N}$. The broad line is the limit.`);
    };
    box.append(says, slider("How far the sum goes", 2, 80, 1, N, (v) => ((N = v), draw())), choice([["sin", "Sines"], ["cos", "Cosines"]], kind, (v) => ((kind = v), draw())));
    draw();
  },
};
