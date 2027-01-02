// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, grip, group, inline } from "../draw.js";
import * as X from "./math.js";

const word = (g, x, y, t, cls = "") => (S("text", { x, y, class: cls }, g).textContent = t);

export const pieces = {
  dogs(box) {
    let n = 4, e = 0.3, z, m, way;
    const svg = picture(box, "0 0 520 500", "Dogs that run towards one another, and the figures that they form"), says = line(), layer = group(svg);
    const at = ([x, y]) => [260 + 235 * x, 250 - 235 * y], full = () => X.side(X.polygon(n));
    const figure = (cls) => S("path", { d: `M${z.map(at).join("L")}Z`, class: cls }, layer);
    const dots = group(svg);
    const draw = () => {
      dots.replaceChildren(), z.forEach((p) => { const [cx, cy] = at(p); S("circle", { cx, cy, r: 9, class: "ex-dog" }, dots); });
      says.innerHTML = inline(m ? `After $${m}$ ${m === 1 ? "step" : "steps"} each dog has run $${(way / full()).toFixed(3)}$ times the side of the field.` : "The dogs are waiting.");
    };
    const go = (k) => () => { for (let i = 0; i < k && X.side(z) > 0.004; i++) (way += e * X.side(z)), (z = X.chase(z, e)), m++, figure("ex-thin"); draw(); };
    const start = () => ((z = X.polygon(n)), (m = way = 0), layer.replaceChildren(), figure("ex-field"), draw());
    box.append(says, choice([[3, "Three"], [4, "Four"], [6, "Six"]], 4, (k) => ((n = k), start())), slider("Part of the way in each step", 0.02, 0.5, 0.02, e, (v) => ((e = v), start())), buttons([["One step", go(1)], ["Many steps", go(400)], ["Start again", start]]));
    start();
  },

  circle(box) {
    let e = 0.1, how = "both";
    const svg = picture(box, "0 0 520 520", "The points that the computer draws"), says = line(), layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      let p = [1, 0], n = 0;
      const d = [];
      for (; n < 500 && Math.max(Math.abs(p[0]), Math.abs(p[1])) < 2.5; n++) d.push([260 + 102 * p[0], 260 - 102 * p[1]]), (p = X[how](p, e));
      S("path", { d: `M${d.join("L")}`, class: "ex-join" }, layer);
      for (const [cx, cy] of d) S("circle", { cx, cy, r: 4, class: "ex-dot" }, layer);
      S("circle", { cx: 362, cy: 260, r: 9, class: "ex-first" }, layer);
      says.innerHTML = inline(`$\\varepsilon = ${e.toFixed(2)}$. ${n < 500 ? `After $${n}$ steps the point has left the screen.` : "After $500$ steps the point is still on the screen."}`);
    };
    box.append(says, choice([["both", "Both from the old numbers"], ["inTurn", "With the new x"]], how, (v) => ((how = v), draw())), slider("Size of the steps", 0.05, 1.9, 0.05, e, (v) => ((e = v), draw())));
    draw();
  },

  pascal(box) {
    let t = 0.35;
    const svg = picture(box, "0 0 640 400", "The table that grows with the time"), says = line(), layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      let all = true;
      X.pascal(t, 6).forEach((r, i) => r.forEach((z, j) => {
        const q = Math.abs(z) < 5e-7 ? 0 : z, whole = Math.abs(q - Math.round(q)) < 1e-9; all &&= whole;
        if (whole && j <= i) S("rect", { x: 14 + 104 * j, y: 8 + 65 * i, width: 92, height: 56, rx: 8, class: "ex-whole" }, layer);
        word(layer, 60 + 104 * j, 45 + 65 * i, whole ? String(Math.round(q)).replace("-", "−") : q.toFixed(Math.abs(q) < 0.1 ? 3 : 2).replace("-", "−"), j > i ? "ex-pale" : "");
      }));
      says.innerHTML = inline(`The time is $t = ${t.toFixed(2)}$.${all ? " All numbers are whole." : ""}`);
    };
    box.append(says, slider("Time", -1, 2, 0.05, t, (v) => ((t = v), draw())));
    draw();
  },

  chair(box) {
    const A = Math.PI / 9, D = 60, G = -4 * D * Math.sin(A);
    let c, m;
    const svg = picture(box, "0 0 640 360", "A chair beside a wall, seen from above"), says = line();
    S("path", { d: "M90 30V330H550V30", class: "ex-wall" }, svg);
    const shape = (cls) => { const g = group(svg); S("rect", { x: -46, y: -36, width: 92, height: 72, rx: 12, class: cls }, g); S("path", { d: "M10 -14L30 0L10 14", class: `${cls}-nose` }, g); return g; };
    const put = (g, [x, y, a]) => g.setAttribute("transform", `translate(${320 + x} ${270 - y}) rotate(${(-a * 180) / Math.PI})`);
    const goal = shape("ex-goal"), chair = shape("ex-chair");
    put(goal, [0, -G, 0]);
    const draw = (said) => {
      put(chair, c);
      const there = Math.abs(c[0]) < 1 && Math.abs(c[1] + G) < 1 && Math.abs(c[2]) < 1e-9;
      says.innerHTML = inline(said || (there ? `**There it is**, after $${m}$ moves.` : m ? `$${m}$ ${m === 1 ? "move" : "moves"} so far.` : "The chair looks to the right. The wall is below."));
    };
    const move = (d, a) => () => {
      const e = a ? X.turn(c, a) : X.roll(c, d);
      if (Math.abs(e[2]) > A + 1e-9) return draw("It cannot turn further in this narrow room.");
      if (Math.abs(e[0]) > 125) return draw("There is a wall in the way.");
      if (e[1] < -8 || e[1] > 220) return draw("There is no room on this side.");
      (c = e), m++, draw();
    };
    const start = () => ((c = [0, 0, 0]), (m = 0), draw());
    box.append(says, buttons([["Turn left", move(0, A)], ["Turn right", move(0, -A)], ["Roll forwards", move(D, 0)], ["Roll backwards", move(-D, 0)], ["Start again", start]]));
    start();
  },

  saddle(box) {
    let a = 2.5;
    const R = 2.4, svg = picture(box, "0 0 500 500", "The way of a ball on a saddle that is turned again and again"), says = line();
    S("circle", { cx: 250, cy: 250, r: 240, class: "ex-rim" }, svg);
    const way = S("path", { class: "ex-way" }, svg), ball = S("circle", { r: 11, class: "ex-ball" }, svg);
    const at = ([x, y]) => [250 + (240 / R) * x, 250 - (240 / R) * y];
    const draw = () => {
      const r = X.ride(a, 60, R), [cx, cy] = at(r.way.at(-1));
      way.setAttribute("d", `M${r.way.map((p) => at(p).map((v) => v.toFixed(1))).join("L")}`), ball.setAttribute("cx", cx), ball.setAttribute("cy", cy);
      says.innerHTML = inline(`The saddle is turned each time after $a = ${a.toFixed(2)}$. ${r.lost ? `The ball is gone ${r.turns === 0 ? "before the first turn" : `after $${r.turns}$ ${r.turns === 1 ? "turn" : "turns"}`}.` : "After $60$ turns the ball is still there."}`);
    };
    box.append(says, slider("Time between two turns", 0.5, 4, 0.05, a, (v) => ((a = v), draw())));
    draw();
  },

  counts(box) {
    let p = [0.3, 0.2], marks = [];
    const svg = picture(box, "0 0 520 520", "A square of possible results and the way to the chosen one"), says = line();
    svg.removeAttribute("role");
    const at = ([a, b]) => [60 + 420 * a, 460 - 420 * b];
    S("rect", { x: 60, y: 40, width: 420, height: 420, class: "ex-square" }, svg);
    word(svg, 60, 494, "0"), word(svg, 480, 494, "1"), word(svg, 270, 500, "a"), word(svg, 36, 48, "1"), word(svg, 32, 256, "b");
    const layer = group(svg);
    const g = grip(svg, { label: () => `The result a ${p[0].toFixed(2)}, b ${p[1].toFixed(2)}`, cls: "ex-grip", step: 21, at: () => at(p), to: ([x, y]) => {
      p = [(x - 60) / 420, (460 - y) / 420].map((v) => Math.round(100 * Math.min(1, Math.max(0, v))) / 100), draw();
    } });
    const draw = () => {
      const r = X.rates(...p), q = at(p);
      if (marks.every(([x, y]) => Math.hypot(x - q[0], y - q[1]) > 26)) marks.push([...q, !!r]);
      layer.replaceChildren();
      for (const [cx, cy, ok] of marks) S("circle", { cx, cy, r: 7, class: ok ? "ex-can" : "ex-cannot" }, layer);
      if (r) S("path", { d: `M${at([0, 0])}L${q}`, class: "ex-path" }, layer);
      if (r) for (let k = 1; k < 8; k++) { const s = r[0] + r[1], f = s ? (1 - Math.exp((-s * k) / 8)) / (1 - Math.exp(-s)) : 0, [x, y] = at(p.map((v) => v * f)); S("circle", { cx: x, cy: y, r: 5, class: "ex-dot" }, layer); }
      g.draw();
      says.innerHTML = inline(`$a = ${p[0].toFixed(2)}$, $b = ${p[1].toFixed(2)}$. ${r ? `An even change with the rates $${r[0].toFixed(3)}$ and $${r[1].toFixed(3)}$ leads there. The dots are eighths of the year.` : "No even change leads there."}`);
    };
    box.append(says);
    draw();
  },

  rod(box) {
    let r = 0.3, u, m;
    const svg = picture(box, "0 0 720 340", "The temperature along the rod"), says = line();
    S("path", { d: "M20 170H700", class: "ex-axis" }, svg);
    const way = S("path", { class: "ex-way" }, svg);
    const draw = () => {
      way.setAttribute("d", `M20 170L${u.map((x, j) => [20 + (680 * (j + 1)) / 41, (170 - 140 * Math.max(-1.2, Math.min(1.2, x))).toFixed(1)]).join("L")}L700 170`);
      const big = Math.max(...u.map(Math.abs));
      says.innerHTML = inline(`${m ? `After $${m}$ ${m === 1 ? "step" : "steps"} the` : "The"} largest temperature, without its sign, is $${big < 1000 ? big.toFixed(3) : "\\text{more than } 1000"}$.`);
    };
    const go = (f, k) => () => { for (let i = 0; i < k && Math.max(...u.map(Math.abs)) < 1e9; i++) (u = f(u, r)), m++; draw(); };
    const start = () => ((u = Array.from({ length: 40 }, (_, j) => +(j > 13 && j < 26))), (m = 0), draw());
    box.append(says, slider("The number r", 0.1, 1, 0.02, r, (v) => (r = v)), buttons([["One step", go(X.forward, 1)], ["Twenty steps", go(X.forward, 20)], ["Twenty of the other kind", go(X.backward, 20)], ["Start again", start]]));
    start();
  },
};
