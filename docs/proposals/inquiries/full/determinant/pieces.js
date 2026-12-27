// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, press, num, group } from "../draw.js";
import * as X from "./math.js";

const list = (pts) => pts.map((p) => p.join()).join(" ");
const short = (x) => num(x, 2).replace(/\.?0+$/, "").replace(/^−0$/, "0");
const signed = (x) => (x < 0 ? short(x) : `+${short(x)}`);
/** A point that can be pulled, or moved with the arrow keys. `to` gets its new place in the units of the picture and may refuse it. */
function grip(svg, { label, cls, step, at, to }) {
  const g = S("g", { role: "group", tabindex: 0, class: `grip ${cls}` }, svg);
  S("circle", { r: 34, class: "grip__far" }, g);
  S("circle", { r: 13, class: "grip__dot" }, g);
  g.draw = () => {
    const [x, y] = at();
    g.setAttribute("transform", `translate(${x} ${y})`);
    g.setAttribute("aria-label", label());
  };
  const place = (e) => {
    const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse());
    return [p.x, p.y];
  };
  g.addEventListener("pointerdown", (e) => {
    g.setPointerCapture(e.pointerId);
    g.classList.add("held");
  });
  g.addEventListener("pointermove", (e) => g.classList.contains("held") && to(place(e)));
  for (const end of ["pointerup", "pointercancel"]) g.addEventListener(end, () => g.classList.remove("held"));
  g.addEventListener("keydown", (e) => {
    const d = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (!d) return;
    e.preventDefault();
    const [x, y] = at();
    to([x + d[0] * step, y + d[1] * step]);
  });
  return g;
}
const interactive = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const arrow = (to, a, b, cls) => {
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]);
  if (d < 1) return;
  const [ux, uy] = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], h = Math.min(15, d / 2), end = [b[0] - ux * h, b[1] - uy * h];
  S("line", { x1: a[0], y1: a[1], x2: end[0], y2: end[1], class: `arrow ${cls}` }, to);
  S("polygon", { points: list([b, [end[0] - uy * h * 0.5, end[1] + ux * h * 0.5], [end[0] + uy * h * 0.5, end[1] - ux * h * 0.5]]), class: `tip ${cls}` }, to);
};

export const pieces = {
  field(box) {
    const U = 48, W = 13, H = 9, px = ([x, y]) => [x * U, (H - y) * U], back = ([x, y]) => [Math.round(x / U), Math.round(H - y / U)];
    const first = () => [[4, 1], [9, 1], [11, 4], [8, 7], [6, 6], [3, 5]];
    let walk = first(), o = [7, 4], n = 0;
    const svg = interactive(box, `0 0 ${W * U} ${H * U}`, "A field on dotted paper, and the place where you stand");
    const paper = group(svg), tri = group(svg), edge = group(svg);
    for (let x = 1; x < W; x++) for (let y = 1; y < H; y++) S("circle", { cx: x * U, cy: y * U, r: 2, class: "speck" }, paper);
    const free = ([x, y]) => x > 0 && y > 0 && x < W && y < H;
    const grips = walk.map((_, i) =>
      grip(svg, {
        label: () => `Corner ${i + 1} at ${walk[i].join(", ")}`, cls: "grip--corner", step: U, at: () => px(walk[i]),
        to: (p) => {
          const q = back(p), next = walk.map((c, j) => (j === i ? q : c));
          if (free(q) && !X.meets(next) && X.area(next) > 0) (walk = next), draw();
        },
      }));
    const you = grip(svg, { label: () => `You stand at ${o.join(", ")}`, cls: "grip--me", step: U, at: () => px(o), to: (p) => free(back(p)) && ((o = back(p)), draw()) });
    const name = S("text", { y: -20, class: "tag" }, you);
    name.textContent = "you";
    const says = line();
    const draw = () => {
      const t = X.triangles(o, walk);
      tri.replaceChildren();
      edge.replaceChildren();
      t.slice(0, n).forEach((v, i) => S("polygon", { points: list([o, walk[i], walk[(i + 1) % walk.length]].map(px)), class: `tri ${v < 0 ? "tri--less" : "tri--more"}${i === n - 1 ? " tri--now" : ""}` }, tri));
      S("polygon", { points: list(walk.map(px)), class: "fence" }, edge);
      if (n) arrow(edge, px(walk[n - 1]), px(walk[n % walk.length]), "arrow--now");
      [...grips, you].forEach((g) => g.draw());
      const sum = t.slice(0, n).reduce((a, b) => a + b, 0);
      says.textContent = !n ? "Go along the sides, one after the other." : `Side ${n} moves ${t[n - 1] > 0 ? "to your left" : t[n - 1] < 0 ? "to your right" : "neither to the left nor to the right"}: ${t[n - 1] ? signed(t[n - 1]) : "0"}. ${n < walk.length ? `The sum so far is ${short(sum)}.` : `The sum of all sides is ${short(sum)}, the area of the field.`}`;
      next.children[0].disabled = n === walk.length;
    };
    const next = buttons([
      ["Next side", () => (n++, draw())],
      ["All sides", () => ((n = walk.length), draw())],
      ["Stand outside", () => ((o = [1, 7]), (n = 0), draw())],
      ["Begin again", () => ((walk = first()), (o = [7, 4]), (n = 0), draw())],
    ]);
    box.append(el("<figcaption>Pull yourself and the corners to other dots. One square of the paper has the area 1.</figcaption>"), says, next);
    draw();
  },

  kicks(box) {
    const svg = picture(box, "0 0 640 460", "The sun, and the way of a planet with its triangles");
    let way, now, areas, ghost;
    const says = line();
    const all = el('<p class="quiet areas"></p>');
    const draw = () => {
      const pts = [[0, 0], ...way, ...(ghost ? [ghost] : [])];
      const lo = [0, 1].map((i) => Math.min(...pts.map((p) => p[i]))), hi = [0, 1].map((i) => Math.max(...pts.map((p) => p[i])));
      const k = Math.min(540 / Math.max(6, hi[0] - lo[0]), 370 / Math.max(4.2, hi[1] - lo[1]));
      const px = ([x, y]) => [320 + (x - (lo[0] + hi[0]) / 2) * k, 230 - (y - (lo[1] + hi[1]) / 2) * k];
      svg.replaceChildren();
      way.slice(1).forEach((p, i) => S("polygon", { points: list([[0, 0], way[i], p].map(px)), class: `sweep sweep--${i % 2}${i === way.length - 2 ? " sweep--now" : ""}` }, svg));
      const last = way[way.length - 1], before = way[way.length - 2];
      if (ghost) {
        S("polygon", { points: list([[0, 0], before, ghost].map(px)), class: "ghost" }, svg);
        const [a, b] = [px(ghost), px(last)];
        if (Math.hypot(a[0] - b[0], a[1] - b[1]) > 4) arrow(svg, a, b, "arrow--now");
      }
      S("polyline", { points: list(way.map(px)), class: "way" }, svg);
      way.forEach((p) => S("circle", { cx: px(p)[0], cy: px(p)[1], r: p === last ? 11 : 5, class: "planet" }, svg));
      S("circle", { cx: px([0, 0])[0], cy: px([0, 0])[1], r: 17, class: "sun" }, svg);
      says.textContent = areas.length === 1 ? "The planet has gone one step. Kick it, and it goes the next." : `The last triangle has the area ${num(areas[areas.length - 1], 2)}.${ghost ? " Dashed: where it would have gone without the kick." : ""}`;
      all.textContent = `All triangles: ${areas.map((a) => num(a, 2)).join(", ")}`;
      [...row.children].slice(0, -1).forEach((b) => (b.disabled = areas.length > 13));
    };
    const start = () => {
      now = X.go({ x: [3, 0], v: [0, 1] });
      way = [[3, 0], now.x];
      areas = [1.5];
      ghost = null;
      draw();
    };
    const step = (towards, across) => () => {
      const k = X.kick(now, towards, across);
      ghost = towards || across ? X.plus(now.x, now.v) : null;
      areas.push(X.det2(k.x, k.v) / 2);
      now = X.go(k);
      way.push(now.x);
      draw();
    };
    const row = buttons([["No kick", step(0)], ["Gentle kick to the sun", step(0.15)], ["Hard kick to the sun", step(0.4)], ["Push away from the sun", step(-0.15)], ["Kick to the side", step(0, 0.1)], ["Begin again", start]]);
    box.append(says, row, all);
    start();
  },

  strings(box) {
    const n = 4, top = [90, 235, 375, 530], low = [120, 250, 400, 505], T = 56, L = 264;
    let s = [1, 0, 3, 2], first = -1;
    const seen = new Set();
    const svg = interactive(box, "0 0 620 320", "Four strings from the places above to the unit arrows below");
    const under = group(svg), knots = group(svg), over = group(svg);
    const says = line(), count = el('<p class="quiet"></p>');
    top.forEach((x, i) => {
      S("circle", { cx: x, cy: T, r: 7, class: "peg" }, over);
      S("text", { x, y: T - 20, class: "tag" }, over).textContent = `place ${i + 1}`;
    });
    const ends = low.map((x, k) => {
      const g = group(over, { class: "end" });
      S("circle", { cx: x, cy: L, r: 24 }, g);
      const t = S("text", { x, y: L + 7 }, g);
      t.append("e");
      S("tspan", { dy: 5, "font-size": 14 }, t).textContent = k + 1;
      press(g, `End ${k + 1}`, () => {
        if (first < 0) first = k;
        else {
          const [i, j] = [s.indexOf(first), s.indexOf(k)];
          if (i !== j) [s[i], s[j]] = [s[j], s[i]];
          first = -1;
        }
        draw();
      });
      return g;
    });
    const draw = () => {
      seen.add(s.join());
      under.replaceChildren();
      knots.replaceChildren();
      s.forEach((k, i) => S("line", { x1: top[i], y1: T, x2: low[k], y2: L, class: `string string--${i}` }, under));
      const c = X.crossings(s);
      for (const [i, j] of c) {
        const u = (top[j] - top[i]) / (top[j] - top[i] - (low[s[j]] - low[s[i]]));
        S("circle", { cx: top[i] + u * (low[s[i]] - top[i]), cy: T + u * (L - T), r: 9, class: "knot" }, knots);
      }
      ends.forEach((g, k) => g.classList.toggle("end--now", k === first));
      const even = c.length % 2 === 0;
      says.innerHTML = inline(`${c.length} ${c.length === 1 ? "crossing" : "crossings"}, ${even ? "an even number" : "an odd number"}. The term is $${even ? "+" : "-"}${s.map((k, i) => `a_{${k + 1}${i + 1}}`).join("\\,")}$.`);
      count.textContent = `You have seen ${seen.size} of the 24 ways to join them.`;
      row.children[0].disabled = !c.length;
    };
    const row = buttons([
      ["Undo one crossing", () => {
        const back = X.turned(s), k = back.findIndex((v, i) => i < n - 1 && v > back[i + 1]);
        if (k >= 0) [s[back[k]], s[back[k + 1]]] = [k + 1, k];
        first = -1;
        draw();
      }],
      ["Upside down", () => ((s = X.turned(s)), (first = -1), draw())],
      ["Another order", () => ((s = X.orders(n).filter((t) => t.join() !== s.join())[Math.floor(Math.random() * 23)]), (first = -1), draw())],
    ]);
    box.append(el("<figcaption>Press two ends below to exchange them.</figcaption>"), says, row, count);
    draw();
  },

  factor(box) {
    const U = 74, R = 4.2, px = ([x, y]) => [R * U + x * U, R * U - y * U];
    const circle = Array.from({ length: 60 }, (_, i) => [1.15 + 0.7 * Math.cos((i * Math.PI) / 30), -1.1 + 0.7 * Math.sin((i * Math.PI) / 30)]);
    const fish = [[-0.2, 1.2], [-0.6, 1.55], [-1.1, 1.65], [-1.5, 1.35], [-1.95, 1.7], [-1.85, 1.2], [-1.95, 0.7], [-1.5, 1.05], [-1.1, 0.75], [-0.6, 0.85]].reverse();
    const figures = [["Square", [[0, 0], [1, 0], [1, 1], [0, 1]]], ["Fish", fish], ["Circle", circle]].map(([name, f]) => [name, X.area(f) < 0 ? [...f].reverse() : f]);
    let a = [1.5, 0.5], b = [-0.5, 1];
    const both = el('<div class="two"></div>');
    box.append(both);
    const half = (text) => {
      const f = el(`<div><p class="quiet">${text}</p></div>`);
      both.append(f);
      return f;
    };
    const view = `0 0 ${2 * R * U} ${2 * R * U}`;
    const before = picture(half("Before"), `${(R - 2.6) * U} ${(R - 2.6) * U} ${5.2 * U} ${5.2 * U}`, "A square, a fish and a circle");
    const after = interactive(half("After"), view, "The same figures after the machine");
    const net = (to, A, B, m) => {
      for (let k = -m; k <= m; k++) for (const [u, v] of [[A, B], [B, A]]) {
        const [p, q] = [X.plus([u[0] * k, u[1] * k], v, -m), X.plus([u[0] * k, u[1] * k], v, m)].map(px);
        S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "thin" }, to);
      }
    };
    const show = (to, f) => figures.forEach(([, g], i) => S("polygon", { points: list(g.map(f).map(px)), class: `figure figure--${i}` }, to));
    net(before, [1, 0], [0, 1], 3);
    show(before, (p) => p);
    arrow(before, px([0, 0]), px([1, 0]), "arrow--thin");
    arrow(before, px([0, 0]), px([0, 1]), "arrow--thin");
    const ground = group(after);
    const near = (x) => Math.round(Math.max(-2, Math.min(2, x)) * 4) / 4;
    const from = ([x, y]) => [near(x / U - R), near(R - y / U)];
    const grips = [["first", () => a, (v) => (a = v)], ["second", () => b, (v) => (b = v)]].map(([name, get, set]) =>
      grip(after, { label: () => `Where the ${name} unit arrow goes: ${get().join(", ")}`, cls: "grip--corner", step: U / 4, at: () => px(get()), to: (p) => (set(from(p)), draw()) }));
    const rows = el('<table class="sizes"><thead><tr><th></th><th>Area before</th><th>Area after</th><th>Factor</th></tr></thead><tbody></tbody></table>');
    const says = line();
    const draw = () => {
      const f = ([x, y]) => [x * a[0] + y * b[0], x * a[1] + y * b[1]], d = X.det2(a, b);
      ground.replaceChildren();
      net(ground, a, b, 12);
      show(ground, f);
      arrow(ground, px([0, 0]), px(a), "arrow--now");
      arrow(ground, px([0, 0]), px(b), "arrow--now");
      grips.forEach((g) => g.draw());
      rows.lastChild.innerHTML = figures.map(([name, g]) => {
        const [p, q] = [X.area(g), X.area(g.map(f))];
        return `<tr><th>${name}</th><td>${num(p, 3)}</td><td>${num(q, 3)}</td><td>${num(q / p, 3)}</td></tr>`;
      }).join("");
      says.textContent = d > 0 ? `All areas are multiplied by ${num(d, 3)}.` : d < 0 ? `All areas are multiplied by ${num(d, 3)}. The fish looks the other way.` : "All figures are pressed flat into a line.";
    };
    box.append(says, rows, buttons([
      ["Turn", () => ((a = [0, 1]), (b = [-1, 0]), draw())], ["Slant", () => ((a = [1, 0]), (b = [1, 1]), draw())],
      ["Mirror", () => ((a = [-1, 0]), (b = [0, 1]), draw())], ["Stretch", () => ((a = [2, 0]), (b = [0, 1]), draw())],
    ]));
    draw();
  },

  dots(box) {
    const U = 44, R = 7, px = ([x, y]) => [(R + x) * U, (R - y) * U], back = ([x, y]) => [Math.round(x / U - R), Math.round(R - y / U)];
    let a = [3, 1], b = [1, 2], at = [1, 0];
    const svg = interactive(box, `0 0 ${2 * R * U} ${2 * R * U}`, "Dots, two steps, and the parallelogram between them");
    const ground = group(svg), marks = group(svg), arms = group(svg);
    const field = S("rect", { width: 2 * R * U, height: 2 * R * U, class: "touch" }, svg);
    const inside = (p) => p.every((x) => Math.abs(x) < R);
    field.addEventListener("click", (e) => {
      const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse()), q = back([p.x, p.y]);
      if (inside(q)) (at = q), draw();
    });
    const move = (set) => (p) => {
      const q = back(p);
      if (inside(q)) set(q), draw();
    };
    const ring = grip(svg, { label: () => `The chosen dot, at ${at.join(", ")}`, cls: "grip--ring", step: U, at: () => px(at), to: move((q) => (at = q)) });
    const ga = grip(svg, { label: () => `The first step, ${a.join(", ")}`, cls: "grip--corner", step: U, at: () => px(a), to: move((q) => (a = q)) });
    const gb = grip(svg, { label: () => `The second step, ${b.join(", ")}`, cls: "grip--corner", step: U, at: () => px(b), to: move((q) => (b = q)) });
    const says = line(), kind = line();
    const draw = () => {
      const A = X.det2(a, b), t = X.tile(a, b);
      ground.replaceChildren();
      marks.replaceChildren();
      arms.replaceChildren();
      S("polygon", { points: list([[0, 0], a, X.plus(a, b), b].map(px)), class: "tile" }, ground);
      for (let x = 1 - R; x < R; x++) for (let y = 1 - R; y < R; y++) {
        const p = [x, y], home = X.sameKind(p, [0, 0], a, b), lit = X.sameKind(p, at, a, b);
        S("circle", { cx: px(p)[0], cy: px(p)[1], r: lit || home ? 8.5 : 4, class: lit ? "lit" : home ? "reached" : "speck speck--dark" }, marks);
        if (t.some((q) => q.join() === p.join())) S("circle", { cx: px(p)[0], cy: px(p)[1], r: 13, class: "held-dot" }, marks);
      }
      arrow(arms, px([0, 0]), px(a), "arrow--now");
      arrow(arms, px([0, 0]), px(b), "arrow--now");
      [ring, ga, gb].forEach((g) => g.draw());
      const n = Math.abs(A);
      says.innerHTML = inline(A ? `The determinant is $${A}$. The parallelogram holds ${n} ${n === 1 ? "dot" : "dots"}, and there ${n === 1 ? "is 1 kind" : `are ${n} kinds`}.` : "The determinant is $0$. Both steps lead along one line, and there are infinitely many kinds.");
      kind.textContent = !A ? "" : X.sameKind(at, [0, 0], a, b) ? "The chosen dot is reached from the origin." : "The chosen dot is not reached. Lit: all dots of its kind.";
      row.firstChild.disabled = n < 2;
    };
    const row = buttons([
      ["Another kind", () => {
        const t = X.tile(a, b), k = t.findIndex((q) => X.sameKind(q, at, a, b));
        at = t[(k + 1) % t.length];
        draw();
      }],
      ["Begin again", () => ((a = [3, 1]), (b = [1, 2]), (at = [1, 0]), draw())],
    ]);
    box.append(el("<figcaption>Press a dot to choose it. Pull the ends of the two steps. Circled dots lie in the parallelogram, where only the two sides at the origin count.</figcaption>"), says, kind, row);
    draw();
  },

  paths(box) {
    const U = 96, px = ([x, y]) => [70 + x * U, 454 - y * U], A = [[0, 1], [1, 0]], B = [[3, 4], [4, 3]];
    const start = () => [{ from: A[0], steps: "rurruu" }, { from: A[1], steps: "rruuur" }];
    let p = start();
    const svg = interactive(box, "0 0 524 524", "A town with streets, and the ways of two walkers");
    const streets = group(svg), lines = group(svg), over = group(svg);
    for (let k = 0; k < 5; k++) for (const [s, t] of [[[0, k], [4, k]], [[k, 0], [k, 4]]]) S("line", { x1: px(s)[0], y1: px(s)[1], x2: px(t)[0], y2: px(t)[1], class: "street" }, streets);
    const sign = (at, text, dx, dy) => {
      S("circle", { cx: px(at)[0], cy: px(at)[1], r: 9, class: "peg" }, streets);
      const t = S("text", { x: px(at)[0] + dx, y: px(at)[1] + dy, class: "tag tag--big" }, over);
      t.append(text[0]);
      S("tspan", { dy: 5, "font-size": 15 }, t).textContent = text[1];
    };
    sign(A[0], "A1", -30, 8);
    sign(A[1], "A2", 0, 40);
    sign(B[0], "B1", 0, -26);
    sign(B[1], "B2", 32, 8);
    const says = line();
    const draw = (focus) => {
      lines.replaceChildren();
      const k = X.meeting(...p), spots = [];
      const at = p.map((w) => X.places(w.from, w.steps).map((q, j) => (X.turn(w.steps, j) === w.steps ? "" : q.join())));
      p.forEach((w, i) => {
        const off = i ? 6 : -6, pts = X.places(w.from, w.steps).map(px).map(([x, y]) => [x + off, y + off]);
        S("polyline", { points: list(pts), class: `walk walk--${i}` }, lines);
        pts.forEach((q, j) => {
          if (!at[i][j]) return;
          // where both ways have a corner, the two handles move apart
          const both = at[1 - i].includes(at[i][j]), d = both ? (i ? 11 : -11) : 0;
          const g = group(lines, { class: `bend bend--${i}` });
          S("circle", { cx: q[0] + d, cy: q[1] + d, r: both ? 23 : 26, class: "grip__far" }, g);
          S("circle", { cx: q[0] + d, cy: q[1] + d, r: 10 }, g);
          press(g, `Walker ${i + 1}, corner after ${j} steps: turn it over`, () => ((p = p.map((v, m) => (m === i ? { ...v, steps: X.turn(v.steps, j) } : v))), draw([i, j])));
          spots.push([i, j, g]);
        });
      });
      if (k >= 0) {
        const m = px(X.places(p[0].from, p[0].steps)[k]);
        S("circle", { cx: m[0], cy: m[1], r: 21, class: "meet" }, lines);
      }
      if (focus) spots.find(([i, j]) => i === focus[0] && j === focus[1])?.[2].focus({ preventScroll: true });
      const crossed = X.places(p[0].from, p[0].steps).at(-1).join() === B[1].join();
      says.innerHTML = inline(`${k < 0 ? "They do not meet." : k ? `They meet for the first time after ${k} ${k === 1 ? "step" : "steps"}.` : ""} The first walker goes from $A_1$ to $B_${crossed ? 2 : 1}$, the second from $A_2$ to $B_${crossed ? 1 : 2}$.`);
      row.firstChild.disabled = k < 0;
    };
    const any = (from, to) => {
      const w = X.ways(to[0] - from[0], to[1] - from[1]);
      return { from, steps: w[Math.floor(Math.random() * w.length)] };
    };
    const row = buttons([
      ["Exchange the tails", () => ((p = X.tails(...p)), draw())],
      ["Two other ways", () => ((p = [any(A[0], B[0]), any(A[1], B[1])]), draw())],
      ["With crossed ends", () => ((p = [any(A[0], B[1]), any(A[1], B[0])]), draw())],
    ]);
    box.append(el("<figcaption>Press a round corner of a way to turn it over.</figcaption>"), says, row);
    draw();
  },

  boxes(box) {
    const n = 3, k = 78, c = Math.sqrt(3) / 2, px = (p) => {
      const [u, v] = X.paper(p);
      return [250 + u * c * k, 262 - v * k];
    };
    let h = [[3, 2, 1], [2, 1, 0], [1, 0, 0]], every;
    const svg = interactive(box, "0 0 500 524", "Boxes in the corner of a room, and three lines over them");
    const side = group(svg), tops = group(svg), lines = group(svg);
    const says = line();
    const draw = (focus) => {
      side.replaceChildren();
      tops.replaceChildren();
      lines.replaceChildren();
      for (const { kind, at: [x, y, z] } of X.faces(h)) {
        const corners = { top: [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]], first: [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 0, 1]], second: [[0, 0, 0], [1, 0, 0], [1, 0, 1], [0, 0, 1]] }[kind];
        const real = kind === "top" ? z : kind === "first" ? x : y;
        const f = S("polygon", { points: list(corners.map((d) => px([x + d[0], y + d[1], z + d[2]]))), class: `face face--${kind}${real ? "" : " face--room"}` }, kind === "top" ? tops : side);
        if (kind === "top") press(f, `Pile ${y + 1} in row ${x + 1}, ${z} high`, () => ((h = X.pressed(h, x, y)), draw([x, y])));
      }
      for (let l = 0; l < n; l++) {
        const pts = X.layer(h, l).map(([u, v]) => [250 + u * c * k, 262 - v * k]);
        S("polyline", { points: list(pts), class: `level level--${l}` }, lines);
        for (const q of [pts[0], pts[6]]) S("circle", { cx: q[0], cy: q[1], r: 6, class: `level-end level--${l}` }, lines);
      }
      if (focus) tops.children[focus[0] * n + focus[1]].focus({ preventScroll: true });
      const m = h.flat().reduce((a, b) => a + b, 0);
      says.textContent = m ? `${m} ${m === 1 ? "box" : "boxes"}. Each line goes up three times and down three times, and no two of them touch.` : "No box. The lines run over the walls, and no two of them touch.";
    };
    box.append(el("<figcaption>Press a pile from above to put a box on it. A full pile is emptied. The piles around follow, so that nothing stands in front of a gap.</figcaption>"), says, buttons([
      ["Some pile", () => ((every ??= X.piles(n)), (h = every[Math.floor(Math.random() * every.length)]), draw())],
      ["Empty", () => ((h = h.map((r) => r.map(() => 0))), draw())],
      ["Full", () => ((h = h.map((r) => r.map(() => n))), draw())],
    ]));
    draw();
  },

  trees(box) {
    const { towns, roads } = X.house, at = [[110, 400], [430, 400], [430, 190], [110, 190], [270, 50]], need = towns - 1;
    const table = X.table(towns, roads), names = "abcdef";
    let on = [];
    const found = new Set();
    const svg = interactive(box, "0 0 540 450", "Five towns and six roads");
    const side = el("<div></div>");
    const says = line(), grid = el('<table class="roads"></table>'), kept = el('<div class="kept"></div>'), count = el('<p class="quiet"></p>');
    const lines = roads.map(([a, b], i) => {
      const [p, q] = [at[a], at[b]], m = [0, 1].map((j) => (p[j] + q[j]) / 2), d = Math.hypot(q[0] - p[0], q[1] - p[1]), g = group(svg);
      const nx = (q[1] - p[1]) / d, ny = -(q[0] - p[0]) / d, out = (m[0] - 270) * nx + (m[1] - 260) * ny < 0 ? -1 : 1;
      S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "road__far" }, g);
      S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "road" }, g);
      const [ux, uy] = [(q[0] - p[0]) / d, (q[1] - p[1]) / d];
      S("polygon", { points: list([[m[0] + ux * 16, m[1] + uy * 16], [m[0] - ux * 8 - uy * 13, m[1] - uy * 8 + ux * 13], [m[0] - ux * 8 + uy * 13, m[1] - uy * 8 - ux * 13]]), class: "road__tip" }, g);
      S("text", { x: m[0] + nx * out * 32, y: m[1] + ny * out * 32 + 7, class: "tag tag--big" }, g).textContent = names[i];
      press(g, `Road ${names[i]}`, () => ((on = on.includes(i) ? on.filter((k) => k !== i) : on.length < need ? [...on, i].sort() : on), draw()));
      return g;
    });
    at.forEach(([x, y], i) => {
      S("circle", { cx: x, cy: y, r: 20, class: i < need ? "town" : "town town--out" }, svg);
      S("text", { x, y: y + 7, class: i < need ? "town__n" : "town__n town__n--out" }, svg).textContent = i + 1;
    });
    const draw = () => {
      lines.forEach((g, i) => (g.classList.toggle("on", on.includes(i)), g.setAttribute("aria-pressed", on.includes(i))));
      grid.innerHTML = `<tr><th></th>${roads.map((_, i) => `<th class="${on.includes(i) ? "on" : ""}">${names[i]}</th>`).join("")}</tr>${table.map((r, t) => `<tr><th>${t + 1}</th>${r.map((v, i) => `<td class="${on.includes(i) ? "on" : ""}">${v < 0 ? "−1" : v}</td>`).join("")}</tr>`).join("")}`;
      if (on.length < need) says.textContent = `Choose four roads. ${on.length === 3 ? "One is" : `${["Four are", "Three are", "Two are"][on.length]}`} missing.`;
      else {
        const d = X.shadow(towns, roads, on), id = on.join(), old = found.has(id);
        if (d) found.add(id);
        says.textContent = `The marked columns have the determinant ${d < 0 ? "−1" : d}. ${d ? `The roads form a tree${old ? ", which you had already" : ""}.` : "There is a round trip, and some town cannot be reached."}`;
      }
      kept.replaceChildren(...[...found].map((id) => {
        const s = picture(el("<span></span>"), "80 20 380 410", `Tree of the roads ${id.split(",").map((i) => names[i]).join(", ")}`);
        id.split(",").forEach((i) => S("line", { x1: at[roads[i][0]][0], y1: at[roads[i][0]][1], x2: at[roads[i][1]][0], y2: at[roads[i][1]][1], class: "twig" }, s));
        at.forEach(([x, y]) => S("circle", { cx: x, cy: y, r: 20, class: "town" }, s));
        return s.parentNode;
      }));
      count.textContent = found.size === 11 ? "You have found 11 trees, and these are all." : `You have found ${found.size} ${found.size === 1 ? "tree" : "trees"}.`;
    };
    side.append(says, grid, buttons([["Clear", () => ((on = []), draw())]]), count, kept);
    box.append(side);
    draw();
  },
};
