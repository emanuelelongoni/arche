// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, el, line, buttons, choice, slider, press, num, focused } from "../draw.js";
import * as X from "./math.js";

const { range } = X;
/** Draw again, and give the focus back to the thing in the same place. */
const keep = (box, redraw) => {
  const all = () => [...box.querySelectorAll("button,[role=button],input")], at = all().indexOf(focused(box));
  redraw();
  if (at >= 0) all()[at]?.focus({ preventScroll: true });
};
const write = (g, x, y, text, cls = "") => (S("text", { x, y, dy: ".35em", "text-anchor": "middle", class: cls }, g).textContent = text);
const sign = (v, d = 0) => (Math.abs(v) < 1e-9 ? "0" : num(v, d).replace("-", "−"));
/** A multiple of a sixteenth, written out. */
const exact = (v) => String(Math.round(v * 1e4) / 1e4).replace("-", "−");
const places = { S: [-150, 70], A: [-60, -95], B: [35, 5], C: [150, 80] };
/** An arrow from a point to a point, which leaves room for the circles at its ends. */
const arrow = (svg, p, q, cls, width = 3, room = 24) => {
  const d = Math.hypot(q[0] - p[0], q[1] - p[1]), u = [(q[0] - p[0]) / d, (q[1] - p[1]) / d], h = 6 + width * 1.6, a = X.plus(p, u, room), b = X.plus(q, u, -room), c = X.plus(b, u, -h);
  S("line", { x1: a[0], y1: a[1], x2: c[0], y2: c[1], class: cls, "stroke-width": width }, svg);
  S("path", { d: `M${b}L${c[0] - u[1] * h * 0.55} ${c[1] + u[0] * h * 0.55}L${c[0] + u[1] * h * 0.55} ${c[1] - u[0] * h * 0.55}Z`, class: `${cls} nr-tip` }, svg);
};
const spots = (svg, name) => Object.entries(places).forEach(([k, [x, y]]) => { S("circle", { cx: x, cy: y, r: 20, class: "nr-place" }, svg); write(svg, x, y, name(k), "nr-light"); });
/** Where the number of a way stands. */
const beside = { SA: [-146, -26], AB: [18, -66], SB: [-60, 18], BC: [112, 20], CS: [0, 100] };

export const pieces = {
  loop(box) {
    const h = { A: 33, B: 58, C: 43 }, says = line(), place = el('<div class="nr-plane"></div>');
    const show = () => {
      const r = X.mistakes(h), all = X.squares(r), svg = S("svg", { viewBox: "-190 -130 390 262", class: "nr-svg", role: "img", "aria-label": "Four places and five ways, with measured differences and mistakes" });
      X.ways.forEach(([a, b, m], i) => {
        arrow(svg, places[a], places[b], "nr-way");
        const [x, y] = beside[a + b];
        write(svg, x - 17, y, sign(m), "nr-num"), write(svg, x + 20, y, r[i] > 0 ? `+${r[i]}` : sign(r[i]), "nr-red");
      });
      spots(svg, (k) => h[k] ?? 0);
      Object.entries({ S: [-150, 104], A: [-60, -124], B: [35, 39], C: [150, 114] }).forEach(([k, [x, y]]) => write(svg, x, y, k, "nr-tag"));
      place.replaceChildren(svg);
      says.textContent = `The sum of the squares is ${r.map((v) => v * v).join(" + ")} = ${all}.${all === 19 ? " It cannot be smaller." : ""}`;
    };
    box.append(says, place, ...["A", "B", "C"].map((k) => slider(`Height of $${k}$`, h[k] - 12, h[k] + 7, 1, h[k], (v) => ((h[k] = v), show()))));
    show();
  },

  foot(box) {
    const u = [1, 1, 0], v = [0, 1, 1], x = [3, 0, 3], says = line(), place = el('<div class="nr-plane"></div>');
    let s = 2, t = 0;
    const n = [1, -1, 1].map((k) => k / Math.sqrt(3)), e = [1, 1, 0].map((k) => k / Math.SQRT2), f = [-1, 1, 2].map((k) => k / Math.sqrt(6)), right = range(3).map((i) => 0.75 * e[i] - 0.66 * f[i]), up = range(3).map((i) => 0.88 * n[i] + 0.48 * (0.66 * e[i] + 0.75 * f[i]));
    const see = (q) => [38 * X.dot(q, right) - 30, 45 - 38 * X.dot(q, up)];
    const show = () => {
      const p = [0, 1, 2].map((i) => s * u[i] + t * v[i]), d = X.minus(x, p), at = (a, b) => see([0, 1, 2].map((i) => a * u[i] + b * v[i])), svg = S("svg", { viewBox: "-170 -150 340 260", class: "nr-svg", role: "img", "aria-label": "A plane, the point x outside it and the point p in it" });
      S("polygon", { points: [at(-1, -1), at(3, -1), at(3, 3), at(-1, 3)].join(" "), class: "nr-sheet" }, svg);
      for (const k of range(5)) for (const [a, b] of [[at(k - 1, -1), at(k - 1, 3)], [at(-1, k - 1), at(3, k - 1)]]) S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "nr-thin" }, svg);
      const o = at(0, 0), q = see(p), z = see(x);
      arrow(svg, o, at(1, 0), "nr-arrow", 3, 0), arrow(svg, o, at(0, 1), "nr-arrow", 3, 0);
      write(svg, at(1, 0)[0] - 4, at(1, 0)[1] + 15, "u", "nr-it"), write(svg, at(0, 1)[0] + 14, at(0, 1)[1] - 4, "v", "nr-it");
      S("line", { x1: q[0], y1: q[1], x2: z[0], y2: z[1], class: "nr-gap" }, svg);
      S("circle", { cx: q[0], cy: q[1], r: 7, class: "nr-dot" }, svg), S("circle", { cx: z[0], cy: z[1], r: 7, class: "nr-goal" }, svg);
      write(svg, q[0] + 16, q[1] + 12, "p", "nr-it"), write(svg, z[0] - 16, z[1], "x", "nr-it");
      place.replaceChildren(svg);
      says.innerHTML = `The square of the distance is ${exact(X.squares(d))}.<br><i>x</i> − <i>p</i> has the product ${exact(X.dot(d, u))} with <i>u</i> and ${exact(X.dot(d, v))} with <i>v</i>.`;
    };
    box.append(says, place, slider("$s$", -1, 3, 0.25, s, (w) => ((s = w), show())), slider("$t$", -1, 3, 0.25, t, (w) => ((t = w), show())));
    show();
  },

  flow(box) {
    const says = line(), place = el('<div class="nr-plane"></div>');
    let p = 0, q = 0;
    const show = () => {
      const f = X.currents(p, q), svg = S("svg", { viewBox: "-190 -130 390 262", class: "nr-svg", role: "img", "aria-label": "Eight amperes flow from S to A" });
      f.forEach(([a, b, i]) => {
        const [c, d] = i < 0 ? [b, a] : [a, b], key = { SA: "SA", BA: "AB", SB: "SB", CB: "BC", SC: "CS" }[a + b];
        if (i) arrow(svg, places[c], places[d], "nr-flow", 1.5 + 1.5 * Math.abs(i));
        else S("line", { x1: places[a][0], y1: places[a][1], x2: places[b][0], y2: places[b][1], class: "nr-way nr-empty", "stroke-width": 3 }, svg);
        write(svg, beside[key][0], beside[key][1] + (key === "CS" ? 6 : 0), String(Math.abs(i)), "nr-num");
      });
      spots(svg, (k) => k);
      place.replaceChildren(svg);
      const heat = f.map((w) => w[2] * w[2]);
      says.textContent = `The heat is ${heat.join(" + ")} = ${heat.reduce((a, b) => a + b)}.`;
    };
    box.append(says, place, slider("Over $B$", 0, 8, 1, 0, (v) => ((p = v), show())), slider("Detour over $C$", -2, 5, 1, 0, (v) => ((q = v), show())));
    show();
  },

  scan(box) {
    const names = ["the rows", "the columns", "one slant", "the other slant", "steps of 2 down and 1 across", "steps of 1 down and 2 across", "steps of 2 up and 1 across", "steps of 1 up and 2 across"];
    const says = line(), place = el('<div class="nr-two"></div>');
    let many = 2, x, k, open = false;
    const picture = (z, name, shut) => {
      const svg = S("svg", { viewBox: "0 0 160 160", class: "nr-svg nr-scan", role: "img", "aria-label": name });
      if (shut) S("rect", { x: 0, y: 0, width: 160, height: 160, class: "nr-box" }, svg), write(svg, 80, 80, "closed", "nr-light");
      else z.forEach((v, i) => { const g = Math.round(255 - 215 * Math.min(1, Math.max(0, v))); S("rect", { x: 20 * (i % 8), y: 20 * Math.floor(i / 8), width: 20.4, height: 20.4, fill: `rgb(${g},${g},${Math.min(255, g + 12)})` }, svg); });
      const node = el(`<div><h4>${name}</h4></div>`);
      node.append(svg);
      return node;
    };
    const show = () => {
      const ds = X.directions.slice(0, many), off = X.worst(x, ds);
      place.replaceChildren(picture(x, "Our picture"), picture(X.hidden, "In the box", !open));
      says.textContent = !k ? `Nothing is known yet. There are rays in ${many} directions.` : `After ${k} ${k === 1 ? "step" : "steps"}. The last one put ${names[(k - 1) % many]} right. ${off < 0.005 ? "Now all sums are right, up to less than 0.01." : `The worst sum is still wrong by about ${num(off, 2)}.`}`;
    };
    const step = (n) => () => { for (let i = 0; i < n; i++) (x = X.correct(x, X.directions[k % many])), k++; show(); };
    const start = (m) => ((many = +m), (x = range(64).map(() => 0)), (k = 0), show());
    const row = buttons([["Next direction", step(1)], ["A hundred steps", step(100)], ["Open the box", () => ((open = !open), (row.children[2].textContent = open ? "Close the box" : "Open the box"), show())], ["Begin again", () => start(many)]]);
    box.append(says, place, row, choice([["2", "2 directions"], ["4", "4 directions"], ["8", "8 directions"]], "2", start));
    start(2);
  },

  powers(box) {
    const says = line(), place = el('<div class="nr-plane"></div>'), row = el('<div class="nr-row"></div>');
    let m = 3, ns = [1];
    const show = () => {
      const c = X.numbers(m, ns), d = X.distance(m, ns), svg = S("svg", { viewBox: "-34 -236 330 300", class: "nr-svg", role: "img", "aria-label": `The power ${m} and its best replacement` });
      S("path", { d: "M0 0H285M0 48V-225", class: "nr-axis" }, svg), write(svg, 270, 20, "1", "nr-tag"), write(svg, -16, -210, "1", "nr-tag"), write(svg, -16, 14, "0", "nr-tag");
      const curve = (f, cls) => S("path", { d: `M${range(136).map((i) => `${2 * i} ${(-210 * Math.max(-0.22, Math.min(1.1, f(i / 135)))).toFixed(2)}`).join("L")}`, class: cls }, svg);
      curve((x) => x ** m, "nr-true"), curve((x) => ns.reduce((s, n, i) => s + c[i] * x ** n, 0), "nr-copy");
      place.replaceChildren(svg);
      row.replaceChildren(...range(10).map((n) => { const b = el(`<button type="button" class="nr-pow${ns.includes(n) ? " nr-in" : ""}" aria-label="Power ${n}" aria-pressed="${ns.includes(n)}"><i>x</i><sup>${n}</sup></button>`); b.disabled = n === m; b.addEventListener("click", () => ((ns = ns.includes(n) ? ns.filter((a) => a !== n) : [...ns, n].sort((a, b) => a - b)), keep(box, show))); return b; }));
      says.textContent = ns.length ? `The distance is about ${num(d, d < 0.0001 ? 8 : 5)}.` : `Without any power the distance is about ${num(d, 5)}.`;
    };
    box.append(says, place, row, slider("Missing power", 0, 9, 1, m, (v) => ((m = v), (ns = ns.filter((n) => n !== m)), show())));
    show();
  },

  lengths(box) {
    const says = line(), place = el('<div class="nr-plane"></div>');
    let key = "circle", turn = 30, grow = 40;
    const show = () => {
      const w = ((turn + 90) * Math.PI) / 180, a = [Math.cos(w), Math.sin(w)], b = 85, far = X.touch[key].far(a, b), r = Math.min(grow, far), hit = grow >= far - 1e-9, svg = S("svg", { viewBox: "-160 -150 320 300", class: "nr-svg", role: "img", "aria-label": "A shape around the point x, and a line" });
      const p = [a[0] * b, -a[1] * b], d = [-a[1], -a[0]];
      if (key === "circle") S("circle", { cx: 0, cy: 0, r, class: "nr-shape" }, svg);
      else S("polygon", { points: (key === "corner" ? [[r, 0], [0, r], [-r, 0], [0, -r]] : [[r, r], [-r, r], [-r, -r], [r, -r]]).join(" "), class: "nr-shape" }, svg);
      S("line", { x1: p[0] - 400 * d[0], y1: p[1] - 400 * d[1], x2: p[0] + 400 * d[0], y2: p[1] + 400 * d[1], class: "nr-line" }, svg);
      const P = X.touch[key].at(a, b);
      if (hit && P.length === 2) S("line", { x1: P[0][0], y1: -P[0][1], x2: P[1][0], y2: -P[1][1], class: "nr-meet" }, svg);
      if (hit) P.forEach(([x, y]) => S("circle", { cx: x, cy: -y, r: 7, class: "nr-dot" }, svg));
      S("circle", { cx: 0, cy: 0, r: 5, class: "nr-goal" }, svg), write(svg, 0, 18, "x", "nr-it");
      place.replaceChildren(svg);
      says.textContent = !hit ? "The shape does not touch the line yet." : P.length === 2 ? "It touches along a whole side. All these points are nearest." : "It touches in one point, the nearest one.";
    };
    box.append(says, place, slider("Size of the shape", 10, 130, 1, grow, (v) => ((grow = v), show())), slider("Direction of the line", 0, 180, 5, turn, (v) => ((turn = v), show())), choice(Object.entries(X.touch).map(([k, t]) => [k, t.name]), key, (k) => ((key = k), show())));
    show();
  },

  grid(box) {
    const says = line(), place = el('<div class="nr-plane"></div>');
    let key = "short", x = [35, 30];
    const show = () => {
      const B = X[key], r = X.rounded(x, B), b = X.best(x), svg = S("svg", { viewBox: "-215 -190 430 380", class: "nr-svg", role: "img", "aria-label": "A grid of points and the point x" }), at = ([p, q]) => [p, -q], off = (p) => Math.hypot(...X.minus(p, x));
      for (const i of range(15)) for (const j of range(15)) { const p = at(X.mix([i - 7, j - 7], X.short)); if (Math.abs(p[0]) < 210 && Math.abs(p[1]) < 185) S("circle", { cx: p[0], cy: p[1], r: 4.5, class: "nr-spot" }, svg); }
      B.forEach((u, i) => { arrow(svg, [0, 0], at(u), "nr-arrow", 3, 0); const [a, c] = at(u), l = Math.hypot(a, c); write(svg, a + (a / l) * 26 + (i ? 4 : 0), c + (c / l) * 24 + (i ? 0 : 5), "uv"[i], "nr-it"); });
      const p = at(x), n = at(b), q = at(r);
      S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "nr-gap" }, svg);
      S("circle", { cx: q[0], cy: q[1], r: 13, class: "nr-ring" }, svg), S("circle", { cx: n[0], cy: n[1], r: 7, class: "nr-dot" }, svg);
      S("path", { d: `M${p[0] - 8} ${p[1] - 8}l16 16m0 -16l-16 16`, class: "nr-cross" }, svg);
      place.replaceChildren(svg);
      says.textContent = off(r) < off(b) + 1e-6 ? "Rounding gives a nearest point." : `Rounding misses. The rounded point is about ${num(off(r) / off(b), 1)} times as far away as the nearest.`;
    };
    box.append(says, place, slider("$x$ to the right", -110, 110, 5, x[0], (v) => ((x = [v, x[1]]), show())), slider("$x$ up", -90, 90, 5, x[1], (v) => ((x = [x[0], v]), show())), choice([["short", "Short arrows"], ["long", "Long arrows"]], key, (k) => ((key = k), show())));
    show();
  },
};
