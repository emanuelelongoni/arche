// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, slider, press, grip, inline, el, group, focused } from "../draw.js";
import * as X from "./math.js";

const show = (x, d = 2) => (Math.abs(x) < 0.5 * 10 ** -d ? 0 : x).toFixed(d).replace("-", "−");
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
const sign = (n) => String(n).replace("-", "−");
/** Draws again and gives the focus back to the thing with the same mark. */
const keep = (box, draw, to) => {
  const at = to ?? focused(box)?.dataset?.k;
  draw();
  if (at !== undefined) box.querySelector(`[data-k="${at}"]`)?.focus({ preventScroll: true });
};
const arrow = (svg, cls) => {
  const g = group(svg, { class: cls }), l = S("line", {}, g), h = S("path", {}, g);
  return (a, b) => {
    const d = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], e = [b[0] - 13 * u[0], b[1] - 13 * u[1]];
    for (const [n, v] of [["x1", a[0]], ["y1", a[1]], ["x2", e[0]], ["y2", e[1]]]) l.setAttribute(n, v);
    h.setAttribute("d", `M${b[0]} ${b[1]}L${e[0] - u[1] * 6} ${e[1] + u[0] * 6}L${e[0] + u[1] * 6} ${e[1] - u[0] * 6}Z`);
  };
};

export const pieces = {
  board(box) {
    let w = Array(36).fill(0);
    const svg = picture(box, "0 0 520 520", "A board with six rows and six columns"), says = line(), k = 84;
    const draw = () => {
      const { bad, all } = X.weighing(w);
      svg.replaceChildren();
      w.forEach((v, i) => {
        const x = 8 + (i % 6) * k, y = 8 + Math.floor(i / 6) * k, g = group(svg, { class: `du-cell du-w${v + 1}`, "data-k": i });
        S("rect", { x, y, width: k, height: k }, g);
        S("text", { x: x + k / 2, y: y + k / 2 + 9 }, g).textContent = sign(v);
        press(g, `Row ${Math.floor(i / 6) + 1}, column ${(i % 6) + 1}: weight ${v}`, () => ((w[i] = v === 1 ? -1 : v + 1), keep(box, draw)));
      });
      if (bad.length) {
        const [a, b] = [bad[0][0], bad[0][3]], x = 8 + (a % 6) * k, y = 8 + Math.floor(a / 6) * k;
        S("rect", { x: x + 5, y: y + 5, width: ((b % 6) - (a % 6) + 1) * k - 10, height: (Math.floor(b / 6) - Math.floor(a / 6) + 1) * k - 10, rx: 12, class: "du-bar" }, svg);
      }
      const total = `The whole board weighs ${sign(all)}.`;
      says.textContent = bad.length ? `${36 - bad.length} of the 36 bars weigh 0. The marked one does not. ${total}` : `All 36 bars weigh 0. ${total}${all ? " So no covering is possible." : " That does not help yet."}`;
    };
    box.append(says, buttons([["All zero", () => ((w = Array(36).fill(0)), draw())]]));
    draw();
  },

  signed(box) {
    let n = Array(7).fill(0);
    const svg = picture(box, "0 0 520 430", "A figure of eight cells"), says = line(), k = 100, mid = ([r, c]) => [160 + c * k, 65 + r * k];
    const draw = () => {
      const cov = X.covered(n);
      svg.replaceChildren();
      X.figure.forEach((p, i) => {
        const [x, y] = mid(p), g = group(svg, { class: `du-fig${cov[i] === 1 ? " du-one" : ""}` });
        S("rect", { x: x - k / 2, y: y - k / 2, width: k, height: k }, g);
        S("text", { x: x - 28, y: y - 22 }, g).textContent = sign(cov[i]);
      });
      X.dominoes.forEach(([a, b], i) => {
        const [p, q] = [mid(X.figure[a]), mid(X.figure[b])], g = group(svg, { class: `du-dom${n[i] ? " du-on" : ""}${n[i] < 0 ? " du-minus" : ""}`, "data-k": i }), x = (p[0] + q[0]) / 2, y = (p[1] + q[1]) / 2;
        S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1] }, g);
        S("circle", { cx: x, cy: y, r: 23 }, g);
        S("text", { x, y: y + 8 }, g).textContent = sign(n[i]);
        press(g, `Domino ${i + 1}: ${n[i]} times`, () => ((n[i] = n[i] === 3 ? -2 : n[i] + 1), keep(box, draw)));
      });
      const good = cov.filter((c) => c === 1).length;
      says.textContent = good === 8 ? "Each cell is covered exactly once, if one adds up with signs." : `${good} of the 8 cells are covered exactly once. The small numbers say how often each is covered.`;
    };
    box.append(says, buttons([["Begin again", () => ((n = Array(7).fill(0)), draw())]]));
    draw();
  },

  soldiers(box) {
    let a = X.army(), old = [], sel = null, best = 0;
    const k = 60, svg = picture(box, `0 0 ${X.W * k + 4} ${X.H * k + 4}`, "Soldiers below a line, and the desert above"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const to = sel === null ? [] : X.jumps(a, sel);
      a.forEach((v, i) => {
        const x = 2 + (i % X.W) * k, y = 2 + Math.floor(i / X.W) * k, goal = to.includes(i), can = v && X.jumps(a, i).length > 0;
        const g = group(svg, { class: `du-field${Math.floor(i / X.W) < X.DESERT ? " du-sand" : ""}${goal ? " du-goal" : ""}${sel === i ? " du-sel" : ""}${can ? " du-can" : ""}`, "data-k": i });
        S("rect", { x, y, width: k, height: k }, g);
        if (v || goal) S("circle", { cx: x + k / 2, cy: y + k / 2, r: v ? 19 : 8 }, g);
        const place = `row ${X.DESERT - Math.floor(i / X.W)}, column ${(i % X.W) + 1}`;
        if (goal) press(g, `Jump to ${place}`, () => (old.push(a), (a = X.jump(a, sel, i)), (sel = null), (best = Math.max(best, X.reach(a))), keep(box, draw, i)));
        else if (can) press(g, `Soldier, ${place}`, () => ((sel = sel === i ? null : i), keep(box, draw)));
      });
      S("line", { x1: 0, y1: 2 + X.DESERT * k, x2: X.W * k + 4, y2: 2 + X.DESERT * k, class: "du-front" }, svg);
      const r = X.reach(a);
      says.textContent = `${r ? `A soldier stands in row ${r} of the desert.` : "Nobody is in the desert."} ${old.length} ${old.length === 1 ? "jump" : "jumps"} so far.${best > r ? ` The highest row so far: ${best}.` : ""}`;
      row.children[0].disabled = !old.length;
    };
    const row = buttons([["One jump back", () => ((a = old.pop()), (sel = null), draw())], ["Begin again", () => ((a = X.army()), (old = []), (sel = null), (best = 0), draw())]]);
    box.append(says, row);
    draw();
  },

  stripes(box) {
    let v = [2, 1], p = [0.4, 0.8], s = 1;
    const k = 78, O = [350, 230], svg = picture(box, "0 0 700 460", "An arrow and a pattern of parallel lines"), says = line();
    const on = ([x, y]) => [O[0] + s * x * k, O[1] - y * k], from = ([x, y]) => [clamp((x - O[0]) / k / s, -4, 4), clamp((O[1] - y) / k, -2.7, 2.7)];
    const paper = group(svg, { class: "du-paper" }), rows = group(svg, { class: "du-rows" }), steep = arrow(svg, "du-steep"), main = arrow(svg, "du-arrow");
    const g1 = grip(svg, { label: () => "The tip of the arrow", cls: "du-tip", step: 13, at: () => on(v), to: (q) => ((v = from(q)), draw()) });
    const g2 = grip(svg, { label: () => "The line on which the measurement is 1", cls: "du-lead", step: 9, at: () => on(p), to: (q) => { const c = from(q); if (Math.hypot(...c) >= 0.3) (p = c), draw(); } });
    const draw = () => {
      const f = X.covector(p), n = Math.hypot(...f), u = [f[0] / n, f[1] / n], t = [-u[1], u[0]];
      paper.replaceChildren(), rows.replaceChildren();
      for (let i = -7; i <= 7; i++) for (const [a, b] of [[[i, -7], [i, 7]], [[-7, i], [7, i]]]) { const [q, r] = [on(a), on(b)]; S("line", { x1: q[0], y1: q[1], x2: r[0], y2: r[1] }, paper); }
      const most = Math.min(26, Math.ceil(9 * n));
      for (let i = -most; i <= most; i++) {
        const c = [(i / n) * u[0], (i / n) * u[1]], [q, r] = [-14, 14].map((m) => on([c[0] + m * t[0], c[1] + m * t[1]]));
        S("line", { x1: q[0], y1: q[1], x2: r[0], y2: r[1], class: i === 0 ? "du-zero" : i === 1 ? "du-lead1" : "" }, rows);
      }
      main(O, on(v)), steep(O, on([1.6 * u[0], 1.6 * u[1]]));
      g1.draw(), g2.draw();
      const x = X.value(f, v), m = Math.floor(Math.abs(x) + 1e-9);
      says.textContent = `The value at the thick arrow is ${show(x)}: beyond the line 0 it reaches ${m === 0 ? "no further line" : `${m} further ${m === 1 ? "line" : "lines"}`}${x < 0 && m ? ", on the negative side" : ""}.${Math.abs(s - 1) > 0.02 ? " The thin arrow no longer stands perpendicular on the lines, unless it runs along or across the stretching." : ""}`;
    };
    box.append(says, slider("Stretch the paper", 0.5, 1.8, 0.01, 1, (x) => ((s = x), draw())), buttons([["Double the arrow", () => { const d = [2 * v[0], 2 * v[1]]; v = Math.abs(d[0]) <= 4 && Math.abs(d[1]) <= 2.7 ? d : [v[0] / 2, v[1] / 2]; draw(); }], ["Double the measurement", () => { const d = [p[0] / 2, p[1] / 2]; p = Math.hypot(...d) >= 0.3 ? d : [2 * p[0], 2 * p[1]]; draw(); }]]));
    draw();
  },

  plate(box) {
    const first = [[0.1, 0.8], [-0.7, 0.2], [0.5, -0.3]];
    let P = first.map((q) => [...q]);
    const k = 200, O = [350, 220], on = ([x, y]) => [O[0] + x * k, O[1] - y * k], svg = picture(box, "0 0 700 440", "A disc with three points"), says = line(), table = el('<div class="du-table"></div>');
    S("circle", { cx: O[0], cy: O[1], r: k, class: "du-disc" }, svg);
    S("path", { d: `M${O[0] - k} ${O[1]}H${O[0] + k}M${O[0]} ${O[1] - k}V${O[1] + k}`, class: "du-axes" }, svg);
    const tri = S("path", { class: "du-tri" }, svg);
    const grips = P.map((_, i) => grip(svg, { label: () => `Point ${i + 1}`, cls: "du-point", step: 4, at: () => on(P[i]), to: ([x, y]) => { let q = [(x - O[0]) / k, (O[1] - y) / k]; const d = Math.hypot(...q); if (d > 1) q = [q[0] / d, q[1] / d]; P[i] = q; draw(); } }));
    const draw = () => {
      tri.setAttribute("d", `M${P.map((q) => on(q).join(" ")).join("L")}Z`);
      grips.forEach((g) => g.draw());
      const a = X.averages(P), ok = a.map((x, i) => Math.abs(x - X.disc[i]) < 0.02), n = ok.filter(Boolean).length;
      table.replaceChildren(...["average of", "three points", "disc"].map((t) => el(`<span class="du-head">${t}</span>`)));
      X.plateNames.forEach((t, i) => table.append(el(`<span>${inline(`$${t}$`)}</span>`), el(`<span class="${ok[i] ? "du-ok" : ""}">${show(a[i])}</span>`), el(`<span>${show(X.disc[i])}</span>`)));
      says.textContent = n === 5 ? "All five agree, up to an error below 0.02." : `${n} of the five averages agree, up to an error below 0.02.`;
    };
    box.append(says, table, buttons([["Begin again", () => ((P = first.map((q) => [...q])), draw())]]));
    draw();
  },

  guests(box) {
    let t = [0, 0, 0, 0], found = [];
    const names = ["A", "B", "C", "D"], svg = picture(box, "0 0 700 250", "Four guests and four tables"), says = line(), list = el('<div class="du-seats"></div>');
    const write = (code) => [0, 1, 2, 3].map((k) => names.filter((_, i) => +code[i] === k).join("")).filter(Boolean).join(" · ");
    const draw = () => {
      const code = X.seating(t), fresh = !found.includes(code);
      if (fresh) found.push(code);
      svg.replaceChildren();
      for (let k = 0; k < 4; k++) S("circle", { cx: 95 + 170 * k, cy: 125, r: 42, class: "du-round" }, svg);
      t.forEach((k, i) => {
        const w = ((-135 + 90 * i) * Math.PI) / 180, x = 95 + 170 * k + 68 * Math.cos(w), y = 125 + 78 * Math.sin(w), g = group(svg, { class: "du-guest", "data-k": i });
        S("circle", { cx: x, cy: y, r: 24 }, g);
        S("text", { x, y: y + 8 }, g).textContent = names[i];
        press(g, `Guest ${names[i]}, table ${k + 1}`, () => ((t[i] = (k + 1) % 4), keep(box, draw)));
      });
      list.replaceChildren(...found.map((c) => el(`<span class="${c === code ? "du-now" : ""}">${write(c)}</span>`)));
      const n = found.length;
      says.textContent = `${n === 1 ? "One possibility" : `${n} different possibilities`} found so far.${n === X.bell(4) ? " These are all." : ""}`;
    };
    box.append(says, list, buttons([["Begin again", () => ((t = [0, 0, 0, 0]), (found = []), draw())]]));
    draw();
  },

  clones(box) {
    let s = [...X.clonesStart], old = [];
    const k = 62, svg = picture(box, `0 0 ${X.C * k + 8} ${X.C * k + 8}`, "The corner of an endless board"), says = line();
    const draw = () => {
      svg.replaceChildren();
      for (let i = 0; i < X.C * X.C; i++) {
        const x = 4 + (i % X.C) * k, y = 4 + (X.C - 1 - Math.floor(i / X.C)) * k, on = s.includes(i), can = X.canSplit(s, i), g = group(svg, { class: `du-field${X.clonesStart.includes(i) ? " du-prison" : ""}${can ? " du-can" : ""}`, "data-k": i });
        S("rect", { x, y, width: k, height: k }, g);
        if (on) S("circle", { cx: x + k / 2, cy: y + k / 2, r: 20 }, g);
        if (can) press(g, `Clone, column ${(i % X.C) + 1}, row ${Math.floor(i / X.C) + 1}`, () => (old.push(s), (s = X.split(s, i)), keep(box, draw)));
      }
      const inside = s.filter((i) => X.clonesStart.includes(i)).length, edge = s.some((i) => i % X.C === X.C - 1 || i >= X.C * (X.C - 1));
      says.textContent = `${s.length} clones, ${inside === 0 ? "none" : inside} of them in the prison.${edge ? " The board goes on beyond the picture, but the clones at its edge cannot move here." : ""}`;
      row.children[0].disabled = !old.length;
    };
    const row = buttons([["One move back", () => ((s = old.pop()), draw())], ["Begin again", () => ((s = [...X.clonesStart]), (old = []), draw())]]);
    box.append(says, row);
    draw();
  },
};
