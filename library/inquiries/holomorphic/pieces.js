// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "word") => (S("text", { x, y, class: cls }, svg).textContent = text);
const names = (o) => Object.entries(o).map(([k, v]) => [k, v.name]);
const round = (v) => (Math.abs(v) < 1e-9 ? 0 : +v.toFixed(2));
const complex = ([a, b], m = "-") => { a = round(a); b = round(b); const i = Math.abs(b) === 1 ? "i" : `${Math.abs(b)}i`; return (b === 0 ? `${a}` : a === 0 ? `${b < 0 ? "-" : ""}${i}` : `${a} ${b < 0 ? "-" : "+"} ${i}`).replaceAll("-", m); };

export const pieces = {
  bend(box) {
    const svg = picture(box, "-150 -60 700 560", "A net whose meshes keep equal diagonals at right angles"), under = group(svg, {}), says = line(), U = 110, at = ([x, y]) => [90 + U * x, 430 - U * y];
    const flat = () => ({ low: Array.from({ length: X.M + 1 }, (_, j) => [j, 0]), left: Array.from({ length: X.N + 1 }, (_, k) => [0, k]) });
    let e = flat();
    const free = [["low", 0], ...[1, 2, 3].map((j) => ["low", j]), ...[1, 2, 3].map((k) => ["left", k])];
    const grips = free.map(([side, i]) => grip(svg, { label: () => `A free knot, ${e[side][i].map((v) => v.toFixed(2)).join(", ")}`, cls: "hand", step: 5, at: () => at(e[side][i]), to: ([x, y]) => { const p = [(x - 90) / U, (430 - y) / U]; e[side][i] = [Math.max(-2, Math.min(4, p[0])), Math.max(-0.5, Math.min(4, p[1]))]; if (i === 0) e.left[0] = e.low[0]; draw(); } }));
    const draw = () => {
      under.replaceChildren();
      const F = X.fill(e.low, e.left), flatF = (j, k) => at(F[j][k]);
      for (let j = 0; j < X.M; j++) for (let k = 0; k < X.N; k++) S("polygon", { points: pts([flatF(j, k), flatF(j + 1, k), flatF(j + 1, k + 1), flatF(j, k + 1)]), class: (j + k) % 2 ? "mesh mesh--odd" : "mesh" }, under);
      for (let j = 1; j <= X.M; j++) for (let k = 1; k <= X.N; k++) { const [x, y] = flatF(j, k); S("circle", { cx: x, cy: y, r: 6, class: "knot" }, under); }
      grips.forEach((g) => g.draw());
      const start = flat(), most = Math.max(...[...e.low.map((p, j) => X.C.size(X.C.sub(p, start.low[j]))), ...e.left.map((p, k) => X.C.size(X.C.sub(p, start.left[k])))]), far = X.C.size(X.C.sub(F[X.M][X.N], [X.M, X.N]));
      says.innerHTML = inline(most < 1e-6 ? "The round knots with a white rim are free." : `Of the free knots the one that is farthest from its old place has moved by $${most.toFixed(2)}$. The knot at the top on the right has moved by $${far.toFixed(2)}$. The width of a mesh was $1$.`);
    };
    const squares = () => { const f = (x, y) => { const z = [x / 3 + 0.75, y / 3], w = X.C.mul(z, z); return [1.35 * w[0] - 0.75, 1.35 * w[1]]; }; return { low: [0, 1, 2, 3].map((j) => f(j, 0)), left: [0, 1, 2, 3].map((k) => f(0, k)) }; };
    box.append(says, buttons([["Smooth it out", () => ((e = flat()), draw())], ["Square every point", () => ((e = squares()), draw())]]));
    draw();
  },

  cells(box) {
    const land = new Set(["1,1", "2,1"]), W = 6, H = 4, U = 110;
    let kind = "mirror";
    const svg = picture(box, `-10 -10 ${W * U + 20} ${H * U + 20}`, "Meshes with their costs, and the border of the land"), says = line();
    const draw = (hold) => {
      svg.replaceChildren();
      const f = X.fields[kind].f, all = [];
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const key = `${x},${y}`, g = S("g", {}, svg);
        S("rect", { x: x * U, y: (H - 1 - y) * U, width: U, height: U, class: land.has(key) ? "cell cell--on" : "cell" }, g);
        word(g, (x + 0.5) * U, (H - 0.5 - y) * U + 8, complex(X.mesh(f, x, y), "−"), "word word--mid");
        press(g, `Mesh ${x}, ${y}, cost ${complex(X.mesh(f, x, y))}, ${land.has(key) ? "in the land" : "outside"}`, () => (land.has(key) ? land.delete(key) : land.add(key), draw(key)));
        all.push([key, g]);
      }
      const edge = S("g", {}, svg), at = ([x, y]) => [x * U, (H - y) * U];
      for (const [p, q] of X.border(land)) { const [a, b] = at(p), [c, d] = at(q); S("line", { x1: a, y1: b, x2: c, y2: d, class: "rim" }, edge); const mx = (a + c) / 2, my = (b + d) / 2, ux = (c - a) / U, uy = (d - b) / U; S("path", { d: `M${mx + 11 * ux} ${my + 11 * uy}L${mx - 9 * ux - 10 * uy} ${my - 9 * uy + 10 * ux}L${mx - 9 * ux + 10 * uy} ${my - 9 * uy - 10 * ux}Z`, class: "arrow" }, edge); }
      edge.style.pointerEvents = "none";
      if (hold) all.find(([k]) => k === hold)[1].focus();
      const n = land.size;
      says.innerHTML = inline(n ? `The value is ${X.fields[kind].name}. The land has $${n}$ ${n === 1 ? "mesh" : "meshes"}. Walking round it along the arrows costs $${complex(X.around(f, land))}$.` : "Press a mesh to begin.");
    };
    box.append(says, choice(names(X.fields), kind, (k) => ((kind = k), draw())));
    draw();
  },

  step(box) {
    let k = 2, kind = "exp";
    const svg = picture(box, "0 0 760 250", "Two ways to find the derivative, with their digits"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const c = X.curves[kind], h = 10 ** -k, want = c.slope.toFixed(15), row = (y, name, v) => {
        word(svg, 10, y, name, "word word--name");
        const t = S("text", { x: 10, y: y + 42, class: "digits" }, svg), d = v.toFixed(15).replace("-", "−"), w = want.replace("-", "−");
        let good = true;
        [...d].forEach((ch, i) => { good &&= ch === w[i]; const s = S("tspan", { class: good ? "good" : "bad" }, t); s.textContent = ch; });
      };
      const u = X.usual(c, h), a = X.aside(c, h);
      row(30, "forward", u), row(115, "to the side", a), row(200, "the true value", c.slope);
      says.innerHTML = inline(`$h = 10^{-${k}}$. Correct digits after the point: forward $${X.right(u, c.slope)}$, to the side $${X.right(a, c.slope)}$. The calculator has about $16$ digits.`);
    };
    box.append(says, slider("The power $k$ in $h = 10^{-k}$", 1, 20, 1, k, (v) => ((k = v), draw())), choice(names(X.curves), kind, (v) => ((kind = v), draw())));
    draw();
  },

  corner(box) {
    let deg = 90;
    const svg = picture(box, "-250 -250 500 500", "Lines of equal temperature in a corner"), says = line(), R = 235;
    const draw = () => {
      svg.replaceChildren();
      const b = (deg * Math.PI) / 180, k = Math.PI / b, at = (r, t) => [R * r * Math.cos(t), -R * r * Math.sin(t)], rim = Array.from({ length: 181 }, (_, i) => at(1, (b * i) / 180));
      S("polygon", { points: pts([[0, 0], ...rim]), class: "room" }, svg);
      for (let c = 1; c < 20; c++) {
        const v = c / 20, t0 = Math.asin(v) / k, p = [];
        for (let i = 0; i <= 200; i++) { const t = t0 + ((b - 2 * t0) * i) / 200; p.push(at(Math.min(1, X.level(v, b, t)), t)); }
        S("polyline", { points: pts(p), class: "iso" }, svg);
      }
      for (const t of [0, b]) { const [x, y] = at(1, t); S("line", { x1: 0, y1: 0, x2: x, y2: y, class: "wall" }, svg); }
      S("circle", { r: 7, class: "tip" }, svg);
      const q = X.steep(b, 0.01) / X.steep(b, 1);
      says.innerHTML = inline(`The room fills $${deg}$ degrees. A hundred times as near to the tip it is ${Math.abs(q - 1) < 1e-9 ? "just as steep" : q > 1 ? `$${q.toFixed(1)}$ times as steep` : `only $${q < 0.001 ? q.toExponential(0).replace(/e-(\d+)/, "\\cdot10^{-$1}") : q.toFixed(3)}$ times as steep`}.`);
    };
    box.append(says, slider("The angle in degrees", 45, 360, 5, deg, (v) => ((deg = v), draw())));
    draw();
  },

  pillar(box) {
    let z = [-1.6, 0.5];
    const svg = picture(box, "-350 -190 700 380", "Water flowing round a pillar"), under = group(svg, {}), says = line(), U = 85;
    for (let j = -8; j <= 8; j++) {
      const c = Math.abs(j) * 0.27, p = [];
      if (j === 0) { for (const s of [-1, 1]) S("line", { x1: s * U, x2: s * 350, y1: 0, y2: 0, class: "flow" }, under); continue; }
      for (let x = -4.2; x <= 4.2; x += 0.05) p.push([U * x, -U * Math.sign(j) * X.stream(c, x)]);
      S("polyline", { points: pts(p), class: "flow" }, under);
    }
    S("circle", { r: U, class: "stone" }, under);
    const ray = group(svg, {});
    const hand = grip(svg, { label: () => `The drop, ${z.map((v) => v.toFixed(2)).join(", ")}`, cls: "hand", step: 8, at: () => [U * z[0], -U * z[1]], to: ([x, y]) => { z = [Math.max(-3.9, Math.min(3.9, x / U)), Math.max(-2.1, Math.min(2.1, -y / U))]; const r = X.C.size(z); if (r < 1) z = r ? [z[0] / r, z[1] / r] : [-1, 0]; draw(); } });
    const draw = () => {
      ray.replaceChildren();
      const d = X.C.sub([1, 0], X.div([1, 0], X.C.mul(z, z))), v = [d[0], -d[1]], x = U * z[0], y = -U * z[1];
      S("line", { x1: x, y1: y, x2: x + 55 * v[0], y2: y - 55 * v[1], class: "pull" }, ray);
      hand.draw();
      says.innerHTML = inline(`The drop is at $${complex(z)}$. Its speed is $${X.speed(z).toFixed(2)}$ times that of the river far away.`);
    };
    box.append(says, buttons([["To the side of the pillar", () => ((z = [0, 1]), draw())], ["In front of it", () => ((z = [-1, 0]), draw())]]));
    draw();
  },

  growth(box) {
    let a = 0.4;
    const svg = picture(box, "0 0 700 380", "The bound for the n-th difference"), says = line(), end = 200;
    const draw = () => {
      svg.replaceChildren();
      const sx = (n) => 40 + (640 * n) / end, sy = (l) => 190 - 15 * l, p = [];
      for (let n = 1; n <= end; n++) p.push([sx(n), sy(X.bound(a, n))]);
      S("rect", { x: 40, y: 190, width: 640, height: 190, class: "zero" }, svg), S("line", { x1: 40, x2: 680, y1: 190, y2: 190, class: "one" }, svg);
      S("polyline", { points: pts(p.filter(([, y]) => y > -40 && y < 420)), class: "curve" }, svg);
      word(svg, 674, 180, "the bound is 1", "word word--end"), word(svg, 674, 366, "here each difference is 0", "word word--end"), word(svg, 250, 30, "n from 1 to 200", "word word--quiet");
      const s = X.settled(a, end);
      says.innerHTML = inline(`$a = ${a.toFixed(2)}$, and $\\ln2 = 0.693\\dots$ ${s ? `From $n = ${s}$ on the bound is below $1$.` : a < Math.log(2) ? "The bound goes below $1$ only later than $n = 200$." : "The bound does not stay below $1$."}`);
    };
    box.append(says, slider("The growth $a$", 0.1, 1, 0.01, a, (v) => ((a = v), draw())));
    draw();
  },

  edge(box) {
    let k = 2;
    const svg = picture(box, "0 0 800 400", "The size of f along a circle"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const r = 1 - 2 ** -k, sx = (t) => 40 + 740 * t, sy = (v) => 350 - 30 * v, p = [], n = 4096;
      for (let i = 0; i <= n; i++) p.push([sx(i / n), sy(X.spikes(r, i / n))]);
      S("line", { x1: 30, x2: 790, y1: 350, y2: 350, class: "axis" }, svg);
      for (const [t, w] of [[0, "1"], [0.25, "i"], [0.5, "−1"], [0.75, "−i"], [1, "1"]]) S("line", { x1: sx(t), x2: sx(t), y1: 20, y2: 356, class: "axis axis--up" }, svg), word(svg, sx(t), 384, w, "word word--mid");
      S("polyline", { points: pts(p), class: "curve curve--thin" }, svg);
      says.innerHTML = inline(`$r = 1 - \\frac1{${2 ** k}}$. Near $1$ the value is $${X.spikes(r, 0).toFixed(2)}$, near $-1$ its size is $${X.spikes(r, 0.5).toFixed(2)}$, near $i$ it is $${X.spikes(r, 0.25).toFixed(2)}$.`);
    };
    box.append(says, slider("Nearer to the rim", 1, 11, 1, k, (v) => ((k = v), draw())));
    draw();
  },

  mirror(box) {
    let gap = 0, d = 6;
    const svg = picture(box, "-300 -260 600 520", "The mirror image of an arc and its approximation"), says = line(), R = 200;
    const draw = () => {
      svg.replaceChildren();
      const g = (gap * Math.PI) / 180, m = X.fit(g, d), at = ([x, y]) => [R * x, -R * y];
      S("polyline", { points: pts(m.z.map((z) => at(X.C.conj(z)))), class: "aim" }, svg);
      S("polyline", { points: pts(m.p.map(at)), class: "curve" }, svg);
      for (let i = 0; i < m.z.length; i += 12) { const [a, b] = at(X.C.conj(m.z[i])), [c, e] = at(m.p[i]); S("line", { x1: a, y1: b, x2: c, y2: e, class: "miss" }, svg); }
      S("circle", { r: 6, class: "tip" }, svg);
      says.innerHTML = inline(`${gap === 0 ? "No gap" : `A gap of $${gap}$ degrees`}, degree $${d}$. The thin lines show the errors. The largest is $${m.error.toFixed(3)}$.${m.error === 1 ? " The polynomial is $0$, the point in the middle." : ""}`);
    };
    box.append(says, slider("The gap", 0, 180, 5, gap, (v) => ((gap = v), draw())), slider("The degree", 0, 24, 1, d, (v) => ((d = v), draw())));
    draw();
  },
};
