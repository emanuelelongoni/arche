// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, choice, slider, press, grip, group, focused } from "../draw.js";
import * as X from "./math.js";

const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: `df-word ${cls}` }, svg).textContent = text);
const way = (points) => points.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");

export const pieces = {
  tracks(box) {
    let which = 0, u = 58;
    const svg = picture(box, "0 0 640 330", "Two curved tracks, and a line in the direction of one of them"), says = line();
    X.tracks.forEach((t, i) => S("path", { d: way(t.filter((_, k) => k % 4 === 0)), class: i ? "df-track2" : "df-track1" }, svg));
    const layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      const { at, way: t, ahead, behind } = X.reach(which, 800 - 6 * u), point = (l) => [at[0] + l * t[0], at[1] + l * t[1]], seen = (l) => point(l)[0] > 0 && point(l)[0] < 640 && point(l)[1] > 0 && point(l)[1] < 330;
      const left = ahead.filter((l) => seen(l)), right = behind.filter((l) => seen(-l));
      S("path", { d: way([point(700), point(-700)]), class: "df-tangent" }, layer);
      left.forEach((l) => S("circle", { cx: point(l)[0], cy: point(l)[1], r: 8, class: "df-meet" }, layer));
      right.forEach((l) => S("circle", { cx: point(-l)[0], cy: point(-l)[1], r: 8, class: "df-meet" }, layer));
      S("circle", { cx: at[0], cy: at[1], r: 10, class: "df-here" }, layer);
      const list = (v) => (v.length ? v.map((l) => `$${(l / X.METRE).toFixed(2)}$`).join(", ") : "none in the picture");
      says.innerHTML = inline(`Metres to the other track, **to the left:** ${list(left)}. **To the right:** ${list(right)}.`);
    };
    box.append(slider("Place", 0, 100, 1, u, (v) => ((u = v), draw())), says, choice([[0, "Along the dark track"], [1, "Along the light track"]], which, (v) => ((which = v), draw())));
    draw();
  },

  terms(box) {
    const c = [2, -3, 0, 1], NAME = ["1", "2^x", "4^x", "8^x"], svg = picture(box, "0 0 640 300", "The graph of the sum, flattened far from zero"), layer = group(svg), says = line(), x = (v) => 20 + 60 * (v + 5), y = (v) => 150 - 32 * Math.asinh(6 * v);
    const draw = () => {
      layer.replaceChildren();
      S("line", { x1: 20, x2: 620, y1: 150, y2: 150, class: "df-axis" }, layer);
      const n = X.zeros(c), pts = Array.from({ length: 501 }, (_, i) => -5 + i / 50).map((v) => [x(v), Math.max(-20, Math.min(320, y(X.mix(c, v))))]);
      S("path", { d: way(pts), class: "df-graph" }, layer);
      const used = c.filter(Boolean).length;
      says.innerHTML = inline(n === null ? "All four numbers are zero, and so is the sum everywhere." : `$${used}$ ${used === 1 ? "term" : "terms"}, $${n}$ ${n === 1 ? "zero" : "zeros"} on the whole line.${n === used - 1 ? " **More is not possible.**" : ""}`);
    };
    box.append(...c.map((v, i) => slider(`In front of $${NAME[i]}$`, -15, 15, 1, v, (w) => ((c[i] = w), draw()))), says);
    draw();
  },

  differences(box) {
    let a = 1.5, from = 1;
    const MANY = 5, DEEP = 3, svg = picture(box, "0 0 640 250", "The powers of five neighbouring numbers, and three rows of differences"), layer = group(svg), says = line();
    const show = (v) => (Math.abs(v) >= 1e6 ? v.toExponential(2).replace("e+", "·10^") : Math.abs(v) >= 1000 ? v.toFixed(0) : Math.abs(v) < 5e-5 ? "0.0000" : v.toFixed(Math.abs(v) >= 10 ? 2 : 4)).replace("-", "−");
    const put = (x, y, text) => {
      const [head, power] = text.split("^"), t = S("text", { x, y, class: "df-word df-num" }, layer);
      t.textContent = head;
      if (power) S("tspan", { dy: -9, "font-size": "75%" }, t).textContent = power;
    };
    const draw = () => {
      layer.replaceChildren();
      const r = X.rows(a, from, MANY, DEEP);
      r.forEach((row, k) => {
        S("rect", { x: 4, y: 8 + 60 * k, width: 632, height: 50, class: k % 2 ? "df-odd" : "df-even" }, layer);
        row.forEach((v, i) => put(66 + 127 * i + 63.5 * k, 41 + 60 * k, show(v)));
      });
      const whole = Number.isInteger(a), k = whole ? a + 1 : Math.floor(a) + 1;
      says.innerHTML = inline(`$n^{${a}}$ for $n = ${from}$ to $${from + MANY - 1}$, rounded. ${whole ? `The row number $${k}$ of the differences is exactly $0$ everywhere.` : `Far out, the row number $${k}$ of the differences comes near to $0$.`}`);
    };
    box.append(slider("$a$", 0, 2.5, 0.1, a, (v) => ((a = Math.round(10 * v) / 10), draw())), says, choice([[1, "From $1$ on"], [100, "From $100$ on"], [10000, "From $10\\,000$ on"]], from, (v) => ((from = v), draw())));
    draw();
  },

  strings(box) {
    let which = "threads", n = 9;
    const svg = picture(box, "0 0 640 440", "Straight lines between two axes, and the curve that they make"), layer = group(svg), says = line(), P = (x, y) => [130 + 390 * x, 410 - 390 * y];
    const draw = () => {
      layer.replaceChildren();
      const { line: thread, end } = X.frames[which];
      S("path", { d: way([P(0, 1), P(0, 0), P(1, 0)]), class: "df-axis" }, layer);
      for (let i = 1; i <= n; i++) {
        const [a, b] = thread(i / (n + 1));
        S("path", { d: way([P(a / end, 0), P(0, b / end)]), class: n > 30 ? "df-thread df-thin" : "df-thread" }, layer);
      }
      says.innerHTML = inline(which === "threads" ? `$${n}$ threads. The two ends of each have together the distance $10$ from the corner.` : `$${n}$ positions of a ladder of the length $1$ that slides down a wall.`);
    };
    box.append(slider("Lines", 1, 60, 1, n, (v) => ((n = v), draw())), says, choice([["threads", "Threads"], ["ladder", "Ladder"]], which, (v) => ((which = v), draw())));
    draw();
  },

  staircase(box) {
    let n = 2;
    const svg = picture(box, "0 0 640 420", "A staircase between two corners of a square"), layer = group(svg), says = line();
    const draw = () => {
      layer.replaceChildren();
      S("rect", { x: 20, y: 10, width: 600, height: 400, class: "df-square" }, layer);
      S("path", { d: way(X.stairs(n).map(([x, y]) => [20 + 600 * x, 410 - 400 * y])), class: "df-graph" }, layer);
      const part = 100 * (2 / 3) ** n;
      says.innerHTML = inline(n ? `$${2 ** n}$ rising pieces with the slope $\\left(\\frac32\\right)^{${n}} ${n < 3 ? "=" : "\\approx"} ${(1.5 ** n).toFixed(2)}$. Together they take up about $${part.toFixed(1)}$ per cent of the way, and the rest is level.` : "One rising piece with the slope $1$.");
    };
    box.append(slider("Stage", 0, 8, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  ride(box) {
    let x = 0, v = 1;
    const TICK = Math.SQRT1_2, push = Array(8).fill(0), svg = picture(box, "0 0 640 400", "The place on the rail in the course of time, and eight pieces of time with the acceleration"), layer = group(svg), says = line(), T = (t) => 30 + (580 * t) / (8 * TICK), Y = (p) => 150 - 100 * p, NAME = { 1: "+", 0: "0", "-1": "−" }, SAY = { 1: "forwards", 0: "no force", "-1": "backwards" };
    const draw = (keep) => {
      const had = keep === undefined ? null : focused(box)?.closest?.("svg");
      layer.replaceChildren();
      S("rect", { x: 30, y: Y(1), width: 580, height: 200, class: "df-rail" }, layer);
      S("line", { x1: 30, x2: 610, y1: Y(0), y2: Y(0), class: "df-axis" }, layer);
      const r = X.ride(x, v, push, TICK), ok = r.far <= 1 + 1e-9;
      const out = r.path.findIndex(([, p]) => Math.abs(p) > 1.45);
      S("path", { d: way(r.path.slice(0, out < 0 ? undefined : out).map(([t, p]) => [T(t), Y(p)])), class: "df-graph" }, layer);
      push.forEach((a, i) => {
        const g = group(layer);
        S("rect", { x: 32 + 72.5 * i, y: 318, width: 68, height: 68, rx: 6, class: a > 0 ? "df-plus" : a < 0 ? "df-minus" : "df-zero" }, g);
        word(g, 66 + 72.5 * i, 362, NAME[a], a > 0 ? "df-white" : "");
        press(g, `Piece of time ${i + 1}: ${SAY[a]}`, () => ((push[i] = a === 1 ? -1 : a + 1), draw(i)));
      });
      if (had) layer.querySelectorAll(".press")[keep]?.focus({ preventScroll: true });
      const mid = Math.max(...r.speeds.slice(2, 7).map(Math.abs));
      says.innerHTML = inline(`${ok ? "You stay on the rail." : "**You leave the rail.**"} Greatest speed between the two marks: about $${mid.toFixed(2)}$ metres per second.`);
      for (const k of [2, 6]) S("line", { x1: T(k * TICK), x2: T(k * TICK), y1: 30, y2: 270, class: "df-mark" }, layer);
    };
    box.append(slider("Start", -1, 1, 0.25, x, (w) => ((x = w), draw())), slider("Speed at the start", -2, 2, 0.25, v, (w) => ((v = w), draw())), says);
    draw();
  },

  roots(box) {
    let z = [[-1.6, -0.7], [1.5, -0.9], [0.2, 1.1]];
    const SPARE = [[-0.4, -0.2], [1.1, 0.8]], svg = picture(box, "0 0 640 420", "The zeros of a polynomial and those of its slope"), layer = group(svg), says = line(), P = ([a, b]) => [320 + 130 * a, 210 - 130 * b];
    let grips = [];
    const draw = () => {
      layer.replaceChildren();
      S("path", { d: way(X.hull(z).map(P)) + "Z", class: "df-hull" }, layer);
      X.slopeZeros(z).forEach((w) => S("circle", { cx: P(w)[0], cy: P(w)[1], r: 9, class: "df-hollow" }, layer));
      grips.forEach((g) => g.draw());
      says.innerHTML = inline(`$${z.length}$ zeros, and $${z.length - 1}$ zeros of the slope. Some of them may lie on top of each other.`);
    };
    const set = (n) => {
      grips.forEach((g) => g.remove());
      z = [...z, ...SPARE.slice(z.length - 3)].slice(0, n);
      grips = z.map((_, i) => grip(svg, { label: () => `Zero ${i + 1}`, cls: "df-grip", step: 13, at: () => P(z[i]), to: ([a, b]) => ((z[i] = [Math.max(-2.3, Math.min(2.3, (a - 320) / 130)), Math.max(-1.5, Math.min(1.5, (210 - b) / 130))]), draw()) }));
      draw();
    };
    box.append(says, choice([[3, "Three zeros"], [4, "Four"], [5, "Five"]], 3, set));
    set(3);
  },
};
