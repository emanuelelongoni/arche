// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, grip, inline, el, group, focused } from "../draw.js";
import * as X from "./math.js";

const show = (x, d = 2) => x.toFixed(d).replace("-", "−");
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const path = (pts) => pts.map((p, i) => `${i ? "L" : "M"}${p[0].toFixed(2)} ${p[1].toFixed(2)}`).join("");
const arrow = (svg, cls) => {
  const g = group(svg, { class: cls }), l = S("line", {}, g), h = S("path", {}, g);
  return (a, b) => {
    const d = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], k = 13;
    const e = [b[0] - u[0] * k, b[1] - u[1] * k];
    for (const [n, v] of [["x1", a[0]], ["y1", a[1]], ["x2", e[0]], ["y2", e[1]]]) l.setAttribute(n, v);
    h.setAttribute("d", `M${b[0]} ${b[1]}L${e[0] - u[1] * 6} ${e[1] + u[0] * 6}L${e[0] + u[1] * 6} ${e[1] - u[0] * 6}Z`);
  };
};

export const pieces = {
  pins(box) {
    const shapes = { arch: [[70, 330], [170, 60], [470, 60], [610, 330]], s: [[70, 300], [560, 380], [120, 20], [620, 90]], loop: [[90, 320], [690, 60], [10, 60], [610, 320]] };
    let P = shapes.arch.map((p) => [...p]), t = 0.35, threads = false;
    const svg = picture(box, "0 0 700 400", "A curve and its four pins"), says = line();
    const band = S("path", { class: "ba-band" }, svg), lines = group(svg, { class: "ba-threads" }), curve = S("path", { class: "ba-curve" }, svg), dots = group(svg, { class: "ba-dots" });
    const grips = P.map((_, i) => grip(svg, { label: () => `Pin ${i + 1}`, cls: "ba-pin", step: 12, at: () => P[i], to: ([x, y]) => ((P[i] = [clamp(x, 15, 685), clamp(y, 15, 385)]), draw()) }));
    const names = P.map((_, i) => S("text", { class: "ba-name" }, svg));
    names.forEach((n, i) => (n.textContent = `P${"₀₁₂₃"[i]}`));
    const draw = () => {
      const T = X.threads(P, t);
      curve.setAttribute("d", path(Array.from({ length: 81 }, (_, i) => X.at(P, i / 80))));
      band.setAttribute("d", path(P));
      lines.replaceChildren();
      dots.replaceChildren();
      if (threads) {
        T.slice(1, 3).forEach((r, k) => S("path", { d: path(r), class: `ba-t${k}` }, lines));
        T.slice(1).forEach((r, k) => r.forEach((p) => S("circle", { cx: p[0], cy: p[1], r: k === 2 ? 9 : 5, class: `ba-d${k}` }, dots)));
      }
      grips.forEach((g) => g.draw());
      names.forEach((n, i) => (n.setAttribute("x", P[i][0] + (P[i][0] > 640 ? -34 : 18)), n.setAttribute("y", P[i][1] + (P[i][1] < 40 ? 26 : -10))));
      says.innerHTML = threads ? inline(`At the time $t = ${show(t)}$ each point on a thread has done $${Math.round(t * 100)}$ of $100$ parts of its way.`) : "Pull a pin. The curve follows all four.";
    };
    const row = buttons([["Show the threads", () => ((threads = !threads), row.children[0].setAttribute("aria-pressed", threads), draw())], ["An arch", () => set("arch")], ["An S", () => set("s")], ["A loop", () => set("loop")]]);
    const set = (k) => ((P = shapes[k].map((p) => [...p])), draw());
    row.children[0].setAttribute("aria-pressed", false);
    box.append(says, row, slider("The time $t$", 0, 1, 0.01, t, (v) => ((t = v), threads || row.children[0].click(), draw())));
    draw();
  },

  triangle(box) {
    let edge = [...X.edges.regions];
    const N = 7, says = line(), table = el('<div class="ba-tri"></div>');
    const change = (k, d) => {
      edge[k] = clamp(edge[k] + d, -9, 9);
      const b = focused(box), i = [...table.querySelectorAll("button")].indexOf(b);
      pick.set(null, true);
      draw();
      if (i >= 0) table.querySelectorAll("button")[i]?.focus({ preventScroll: true });
    };
    const poly = () => {
      const c = X.inPowers(edge.slice(0, N)), parts = [];
      for (let k = c.length - 1; k >= 0; k--) {
        const [a, b] = c[k];
        if (!a) continue;
        const m = Math.abs(a), num = b === 1 ? (m === 1 && k ? "" : m) : `\\frac{${m}}{${b}}`;
        parts.push(`${a < 0 ? "-" : parts.length ? "+" : ""}${num}${k > 1 ? `x^{${k}}` : k ? "x" : ""}`);
      }
      return parts.length ? parts : ["0"];
    };
    const draw = () => {
      const rows = X.triangle(edge, N);
      table.replaceChildren();
      rows.forEach((r, k) => {
        const less = el('<button type="button">−</button>'), more = el('<button type="button">+</button>');
        less.setAttribute("aria-label", `Make the number ${k + 1} of the left edge smaller`);
        more.setAttribute("aria-label", `Make the number ${k + 1} of the left edge larger`);
        less.addEventListener("click", () => change(k, -1));
        more.addEventListener("click", () => change(k, 1));
        const row = el(`<div class="ba-row" style="--k:${k}"></div>`);
        r.forEach((x, i) => row.append(el(`<span class="${i ? "" : "ba-edge"}">${String(x).replace("-", "−")}</span>`)));
        table.append(less, more, row);
      });
      const p = poly();
      says.innerHTML = inline(`The upper row: $${rows[0].join(",\\ ").replaceAll("-", "{-}")}$. In powers of $x$ its polynomial is ${p.map((s) => `$${s}$`).join(" ")}.`);
    };
    const pick = choice([["regions", "Regions"], ["doubling", "Doubling"], ["squares", "Squares"], ["cubes", "Cubes"]], "regions", (k) => ((edge = [...X.edges[k]]), draw()));
    box.append(says, pick, table);
    draw();
  },

  ramp(box) {
    const W = 700, H = 420, sx = (x) => W / 2 + x * 110, sy = (y) => H / 2 - y * 17;
    let d = 1, me = [3, -1];
    const says = line(), cv = el(`<canvas width="${W * 2}" height="${H * 2}" class="ba-ramp" role="img" aria-label="Dots over the numbers a + b√2 at the height a"></canvas>`), c = cv.getContext("2d");
    const draw = () => {
      c.setTransform(2, 0, 0, 2, 0, 0);
      c.fillStyle = "#fff";
      c.fillRect(0, 0, W, H);
      c.strokeStyle = "#0f172030";
      c.lineWidth = 1;
      for (let i = -3; i <= 3; i++) c.beginPath(), c.moveTo(sx(i), 0), c.lineTo(sx(i), H), c.stroke();
      c.strokeStyle = "#0f1720";
      c.beginPath(), c.moveTo(0, sy(0)), c.lineTo(W, sy(0)), c.stroke();
      c.fillStyle = "#ffb00055";
      c.fillRect(sx(-0.1), 0, sx(0.1) - sx(-0.1), sy(7));
      c.fillRect(sx(-0.1), sy(-7), sx(0.1) - sx(-0.1), H - sy(-7));
      c.fillStyle = "#20549399";
      for (let i = -12 * d; i <= 12 * d; i++) {
        const a = i / d, lo = Math.ceil(((-3.2 - a) / X.R2) * d), hi = Math.floor(((3.2 - a) / X.R2) * d);
        for (let j = lo; j <= hi; j++) c.beginPath(), c.arc(sx(a + (j / d) * X.R2), sy(a), d > 3 ? 1.6 : 2.6, 0, 7), c.fill();
      }
      c.fillStyle = "#56606b";
      c.font = "17px Hanken, sans-serif";
      for (let i = -3; i <= 3; i++) c.fillText(String(i).replace("-", "−"), sx(i) + 5, sy(0) + 19);
      const x = X.value(me), ok = X.reached(me);
      c.fillStyle = ok ? "#ffb000" : "#205493";
      c.strokeStyle = "#0f1720";
      c.lineWidth = 2;
      c.beginPath(), c.arc(sx(x), sy(me[0]), 9, 0, 7), c.fill(), c.stroke();
      const b = me[1], many = Math.abs(b) === 1 ? "" : Math.abs(b), name = `${me[0]} ${b < 0 ? "-" : "+"} ${many}\\sqrt2`;
      says.innerHTML = inline(`$x = ${name} = ${x.toFixed(3)}$ is the sum of $p(x) = ${me[0]}$ and $q(x) = ${b < 0 ? "-" : ""}${many}\\sqrt2 = ${(b * X.R2).toFixed(3)}$.${ok ? " You are there." : ""}`);
      const go = [[1, 0], [-1, 0], [0, 1], [0, -1]];
      [...row.children].forEach((e, i) => (e.disabled = !fits([me[0] + go[i][0], b + go[i][1]])));
    };
    const fits = (m) => Math.abs(X.value(m)) <= 3.1 && Math.abs(m[0]) <= 12;
    const step = (a, b) => () => ((me = [me[0] + a, me[1] + b]), draw());
    const row = buttons([["$x + 1$", step(1, 0)], ["$x - 1$", step(-1, 0)], ["$x + \\sqrt2$", step(0, 1)], ["$x - \\sqrt2$", step(0, -1)]]);
    box.append(cv, says, row, slider("Largest denominator of the small dots", 1, 7, 1, d, (v) => ((d = v), draw())));
    draw();
  },

  strange(box) {
    let key = "fraction", s = X.start();
    const svg = picture(box, "0 0 700 500", "A rectangle from which squares are cut off"), says = line(), k = 480;
    const draw = () => {
      const { w, other } = X.widths[key], L = (l) => X.length(l, w) * k;
      svg.replaceChildren();
      S("rect", { x: 10, y: 10, width: w * k, height: k, class: "ba-rest" }, svg);
      s.squares.forEach((q, i) => S("rect", { x: 10 + L(q.at[0]), y: 10 + L(q.at[1]), width: L(q.side), height: L(q.side), class: `ba-sq ba-sq${i % 3}` }, svg));
      const n = s.squares.length, done = X.length(s.x, w) < 1e-7, used = s.squares.reduce((a, q) => a + X.length(q.side, w) ** 2, 0);
      const text = [`${n === 0 ? "No squares yet" : n === 1 ? "One square" : `${n} squares`}, with the usual area $${used.toFixed(4)}$ of $${w.toFixed(4)}$.`];
      if (other !== null) {
        const m = s.squares.reduce((a, q) => a + X.mad(q.side, other) ** 2, 0), rest = X.mad(s.x, other) * X.mad(s.y, other);
        text.push(`Mad areas: the squares have together $${m}$, and what is left has $${rest}$. The sum is $${m + rest}$.`);
      } else text.push(done ? "Nothing is left." : "For a fraction there is no mad area: $f\\left(\\frac75\\right)$ must be $\\frac75$.");
      says.innerHTML = inline(text.join(" "));
      row.children[0].disabled = done || n >= 12;
    };
    const row = buttons([["Cut off a square", () => ((s = X.cut(s, X.widths[key].w)), draw())], ["Begin again", () => ((s = X.start()), draw())]]);
    box.append(says, row, choice([["fraction", "$\\frac75$ and $1$"], ["root", "$\\sqrt2$ and $1$"]], key, (v) => ((key = v), (s = X.start()), draw())));
    draw();
  },

  grid(box) {
    let p = [113, 47], pair = X.LONG.map((v) => [...v]), moves = 0;
    const O = [350, 230], svg = picture(box, "0 0 700 460", "A grid, a short pair and a long pair of arrows, and a point"), says = line(), on = ([x, y]) => [O[0] + x, O[1] - y];
    const dots = group(svg, { class: "ba-grid" });
    for (let a = -14; a <= 14; a++) for (let b = -14; b <= 14; b++) {
      const [x, y] = on(X.place([a, b]));
      if (x > 4 && x < 696 && y > 4 && y < 456) S("circle", { cx: x, cy: y, r: 3 }, dots);
    }
    const ways = [S("line", { class: "ba-way ba-way1" }, svg), S("line", { class: "ba-way ba-way0" }, svg)];
    const longs = [arrow(svg, "ba-long"), arrow(svg, "ba-long")], shorts = [arrow(svg, "ba-short"), arrow(svg, "ba-short")];
    const marks = [S("circle", { r: 11, class: "ba-mark1" }, svg), S("circle", { r: 7, class: "ba-mark0" }, svg)];
    const g = grip(svg, { label: () => "The point", cls: "ba-point", step: 9, at: () => on(p), to: ([x, y]) => ((p = [clamp(x, 30, 670) - O[0], O[1] - clamp(y, 30, 430)]), draw()) });
    const draw = () => {
      X.G.forEach((v, i) => shorts[i](O, on(v)));
      pair.forEach((v, i) => longs[i](O, on(X.place(v))));
      const got = [X.rounded(pair, p), X.rounded([[1, 0], [0, 1]], p)], best = X.far(X.nearest(p), p), unit = Math.hypot(...X.G[0]);
      got.forEach((q, i) => {
        const [x, y] = on(X.place(q)), [a, b] = on(p);
        marks[i].setAttribute("cx", x), marks[i].setAttribute("cy", y);
        for (const [n, v] of [["x1", a], ["y1", b], ["x2", x], ["y2", y]]) ways[i].setAttribute(n, v);
      });
      g.draw();
      const d = got.map((q) => X.far(q, p) / unit), L = pair.map((v) => Math.hypot(...X.place(v)) / unit), short = L.every((l) => Math.abs(l - 1) < 1e-9);
      says.textContent = `Rounding with the short pair leads to a place at the distance ${show(d[1])}, with the other pair to one at ${show(d[0])}. The nearest is at ${show(best / unit)}. The arrows of the other pair have the lengths ${show(L[0])} and ${show(L[1])}${short ? ", and there are none shorter." : "."}`;
      [...row.children].slice(0, 4).forEach((b, i) => (b.disabled = Math.hypot(...X.place(next(i)[i > 1 ? 1 : 0])) > 330));
    };
    const next = (i) => {
      const [a, b] = pair, add = (u, v, s) => [u[0] + s * v[0], u[1] + s * v[1]];
      return [[add(a, b, 1), b], [add(a, b, -1), b], [a, add(b, a, 1)], [a, add(b, a, -1)]][i];
    };
    const row = buttons([...["First + second", "First − second", "Second + first", "Second − first"].map((t, i) => [t, () => ((pair = next(i)), moves++, draw())]), ["Begin again", () => ((pair = X.LONG.map((v) => [...v])), draw())]]);
    box.append(says, row);
    draw();
  },

  hands(box) {
    let key = "round", a = [1, 0], b = [0, 1], flat = 0;
    const k = 120, O = [350, 210], on = ([x, y]) => [O[0] + x * k, O[1] - y * k], svg = picture(box, "0 0 700 420", "Two arrows and the places to which they should go"), says = line();
    const para = S("path", { class: "ba-para" }, svg), ghosts = [arrow(svg, "ba-ghost ba-a"), arrow(svg, "ba-ghost ba-b")], arrows = [arrow(svg, "ba-arrow ba-a"), arrow(svg, "ba-arrow ba-b")];
    const gname = ["a", "b"].map((n) => Object.assign(S("text", { class: "ba-gname" }, svg), { textContent: n })), name = ["a", "b"].map((n) => Object.assign(S("text", { class: "ba-hname" }, svg), { textContent: n }));
    const to = (which) => ([x, y]) => {
      const p = [clamp((x - O[0]) / k, -2.6, 2.6), clamp((O[1] - y) / k, -1.6, 1.6)];
      if (Math.hypot(...p) < 0.25) return;
      // the way between two places is a straight line: at most one moment at which the arrows are on one line
      const before = X.area(a, b);
      which ? (b = p) : (a = p);
      if (before * X.area(a, b) <= 0 && before !== 0) flat++;
      draw();
    };
    const grips = [grip(svg, { label: () => "The tip of a", cls: "ba-ga", step: 18, at: () => on(a), to: to(0) }), grip(svg, { label: () => "The tip of b", cls: "ba-gb", step: 18, at: () => on(b), to: to(1) })];
    const beside = (t, p) => (t.setAttribute("x", p[0] + 20), t.setAttribute("y", p[1] - 14));
    const draw = () => {
      const goal = X.hands[key].goal, F = X.area(a, b), there = X.near(a, b, goal);
      goal.forEach((g, i) => (ghosts[i](O, on(g)), beside(gname[i], on([g[0] * 1.12, g[1] * 1.12]))));
      [a, b].forEach((v, i) => (arrows[i](O, on(v)), beside(name[i], on(v))));
      para.setAttribute("d", path([O, on(a), on([a[0] + b[0], a[1] + b[1]]), on(b)]) + "Z");
      para.setAttribute("class", `ba-para${F < 0 ? " ba-neg" : ""}`);
      grips.forEach((g) => g.draw());
      says.textContent = `The signed area is ${show(F)}. ${flat ? `The arrows have been on one line ${flat === 1 ? "once" : `${flat} times`}.` : "So far they have never been on one line."}${there ? (flat ? " Both have arrived, but not in the way that is allowed." : " Both have arrived. Done.") : ""}`;
    };
    const again = () => ((a = [1, 0]), (b = [0, 1]), (flat = 0), draw());
    box.append(says, choice(Object.entries(X.hands).map(([v, h]) => [v, h.name]), key, (v) => ((key = v), again())), buttons([["Begin again", again]]));
    draw();
  },

  stays(box) {
    let v = [1, 0], w = [0, 1];
    const k = 72, O = [330, 235], on = ([x, y]) => [O[0] + x * k, O[1] - y * k], svg = picture(box, "0 0 700 440", "A drawing that goes along with two arrows"), says = line(), list = el('<dl class="ba-list"></dl>');
    const net = group(svg, { class: "ba-net" }), tri = S("path", { class: "ba-tri1" }, svg), inner = S("path", { class: "ba-tri2" }, svg), par = S("path", { class: "ba-par" }, svg), thread = S("path", { class: "ba-band" }, svg), curve = S("path", { class: "ba-curve" }, svg), M = S("circle", { r: 7, class: "ba-mid" }, svg);
    const arrows = [arrow(svg, "ba-arrow ba-a"), arrow(svg, "ba-arrow ba-b")];
    const to = (which) => ([x, y]) => {
      const p = [clamp((x - O[0]) / k, -1.7, 1.7), clamp((O[1] - y) / k, -1.5, 1.5)], [a, b] = which ? [v, p] : [p, w];
      // refuse pairs that are nearly on one line
      if (Math.abs(X.area(a, b)) < 0.25 * Math.max(0.3, Math.hypot(...a) * Math.hypot(...b))) return;
      which ? (w = p) : (v = p);
      draw();
    };
    const grips = [grip(svg, { label: () => "The tip of the first arrow", cls: "ba-ga", step: 10, at: () => on(v), to: to(0) }), grip(svg, { label: () => "The tip of the second arrow", cls: "ba-gb", step: 10, at: () => on(w), to: to(1) })];
    const draw = () => {
      const f = X.figure, m = (p) => on(X.moved(v, w, p));
      net.replaceChildren();
      for (let i = -3; i <= 3; i++) S("path", { d: path([m([i, -3]), m([i, 3])]) + path([m([-3, i]), m([3, i])]) }, net);
      tri.setAttribute("d", path([m(f.C), m(f.A), m(f.B)]) + "Z");
      inner.setAttribute("d", path([m(f.C), m(f.A), m(f.M)]) + "Z");
      par.setAttribute("d", path([m(f.D), m(f.E)]));
      const P = f.pins.map(m);
      thread.setAttribute("d", path(P));
      curve.setAttribute("d", path(Array.from({ length: 41 }, (_, i) => X.at(P, i / 40))));
      const c = m(f.M);
      M.setAttribute("cx", c[0]), M.setAttribute("cy", c[1]);
      arrows[0](O, on(v)), arrows[1](O, on(w));
      grips.forEach((g) => g.draw());
      const q = X.measures(v, w), rows = [["Angle of the triangle at the origin", `${Math.round(q.angle)}°`], ["Its side on the first arrow : side on the second", show(q.legs)], ["The thick segment : the side parallel to it", show(q.parallel)], ["The two parts of the long side, one : the other", show(q.middle)], ["The shaded triangle : the whole one", show(q.areas)]];
      list.innerHTML = rows.map(([a, b]) => `<dt>${a}</dt><dd>${b}</dd>`).join("");
      says.textContent = `The two arrows have the lengths ${show(Math.hypot(...v))} and ${show(Math.hypot(...w))}.`;
    };
    box.append(says, list, buttons([["Begin again", () => ((v = [1, 0]), (w = [0, 1]), draw())]]));
    draw();
  },
};
