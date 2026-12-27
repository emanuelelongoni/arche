// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: cls }, svg).textContent = text);
const curve = (f, x0, w, y0, h, n = 400) => pts(Array.from({ length: n + 1 }, (_, i) => [x0 + (w * i) / n, y0 - h * f(i / n)]));
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));

export const pieces = {
  midpoints(box) {
    const starts = {
      3: [[[-150, -90], [170, -40], [-30, 150]]],
      4: [[[-190, -60], [60, -150], [40, 40], [170, 130]]],
      5: [[[-170, 40], [150, -130], [-60, -140], [120, 120], [30, -20]], [[-190, -120], [-60, 130], [10, -150], [190, 90], [70, -90]], [[20, 150], [-120, -60], [190, 10], [-170, 90], [60, -150]]],
      6: [[[-180, 20], [90, -140], [-70, -120], [170, 80], [-20, 140], [60, -30]]],
      7: [[[-180, 60], [120, -140], [-90, -130], [180, 50], [-40, 150], [30, -60], [100, 120]]],
    };
    let n = 5, which = 0, z = starts[5][0], old = null, steps = 0, large = 1, hands = [];
    const svg = picture(box, "0 0 600 400", "A ring of points, and the ring of its midpoints");
    const ink = group(svg, { transform: "translate(300 200)" });
    const says = line();
    const draw = () => {
      ink.replaceChildren();
      if (old) S("polygon", { points: pts(old), class: "fs-old" }, ink);
      S("polygon", { points: pts(z), class: "fs-ring" }, ink);
      hands.forEach((h) => h.draw());
      says.innerHTML = inline(steps ? `After ${steps} ${steps === 1 ? "step" : "steps"}, magnified $${large.toFixed(large < 100 ? 1 : 0)}$ times. The ring before it is grey.` : "Your ring. Pull its points where you like.");
    };
    const begin = (ring) => {
      [z, old, steps, large] = [ring, null, 0, 1];
      hands.forEach((h) => h.remove());
      hands = z.map((_, j) =>
        grip(svg, { label: () => `Point ${j + 1}`, cls: "fs-hand", step: 12, at: () => [z[j][0] + 300, z[j][1] + 200], to: ([x, y]) => ((z = z.with(j, [clamp(x, 14, 586) - 300, clamp(y, 14, 386) - 200])), ([old, steps, large] = [null, 0, 1]), draw()) }),
      );
      draw();
    };
    const step = () => {
      const w = X.midpoints(z), c = X.centre(w), far = Math.max(...w.map((p) => X.size(X.add(p, X.times(-1, c)))));
      if (far < 1e-6) return;
      const s = 170 / far, to = (p) => X.times(s, X.add(p, X.times(-1, c)));
      [old, z, steps, large] = [z.map(to), w.map(to), steps + 1, large * s];
      draw();
    };
    box.append(says, buttons([
      ["Join the midpoints", step],
      ["Another mess", () => begin(starts[n][(which = (which + 1) % starts[n].length)])],
      ["A regular star", () => (count.set(5, true), (n = 5), begin(X.pure(5, 2).map((p) => [p[1] * 160, -p[0] * 160])))],
    ]), el('<p class="quiet">How many points?</p>'));
    const count = choice([3, 4, 5, 6, 7].map((k) => [k, String(k)]), 5, (k) => ((n = k), (which = 0), begin(starts[k][0])));
    box.append(count);
    begin(z);
  },

  mix(box) {
    const first = [[0, 0], [0.75, 0.2], [0.5, -0.7], [-0.75, 0.3], [0.1, 0.35]];
    let c = first, steps = 0;
    const two = el('<div class="fs-two"></div>');
    box.append(two);
    const svg = picture(two, "0 0 420 420", "Four pure figures, each with an arrow");
    const sum = picture(two, "0 0 420 420", "The ring that is their sum");
    const R = 78, mid = { 1: [105, 100], 4: [315, 100], 2: [105, 310], 3: [315, 310] };
    const names = { 1: "1, the pentagon", 4: "4, backwards", 2: "2, the star", 3: "3, backwards" };
    const under = group(svg), says = line();
    const flip = ([x, y]) => [x, -y];
    const hands = [1, 4, 2, 3].map((k) => {
      const [mx, my] = mid[k];
      return grip(svg, {
        label: () => `Arrow of the figure ${k}`, cls: "fs-hand", step: 8,
        at: () => [mx + R * c[k][0], my - R * c[k][1]],
        to: ([x, y]) => {
          const v = [(x - mx) / R, (my - y) / R], s = Math.max(1, X.size(v));
          c = c.with(k, X.times(1 / s, v));
          steps = 0;
          draw();
        },
      });
    });
    const draw = () => {
      under.replaceChildren();
      sum.replaceChildren();
      for (const k of [1, 4, 2, 3]) {
        const [mx, my] = mid[k], g = group(under, { transform: `translate(${mx} ${my})` });
        S("circle", { r: R, class: "fs-dial" }, g);
        S("polygon", { points: pts(X.pure(5, k).map((p) => flip(X.times(R, X.mul(p, c[k]))))), class: "fs-old" }, g);
        S("line", { x2: R * c[k][0], y2: -R * c[k][1], class: "fs-arrow" }, g);
        word(g, 0, R + 24, names[k], "fs-name");
      }
      const z = X.fromShares(c), s = 185 / Math.max(0.3, ...z.map(X.size));
      const g = group(sum, { transform: "translate(210 210)" });
      const [a, b] = [X.size(c[1]) + X.size(c[4]), X.size(c[1]) - X.size(c[4])];
      const tilt = ((Math.atan2(c[1][1], c[1][0]) + Math.atan2(c[4][1], c[4][0])) * 90) / Math.PI;
      S("ellipse", { rx: a * s, ry: Math.abs(b) * s, transform: `rotate(${-tilt})`, class: "fs-oval" }, g);
      S("polygon", { points: pts(z.map((p) => flip(X.times(s, p)))), class: "fs-ring" }, g);
      z.forEach((p) => S("circle", { cx: p[0] * s, cy: -p[1] * s, r: 7, class: "fs-dot" }, g));
      hands.forEach((h) => h.draw());
      const star = Math.max(X.size(c[2]), X.size(c[3]));
      says.innerHTML = inline(steps ? `After ${steps} ${steps === 1 ? "step" : "steps"}, magnified so that the pentagons keep their size. The larger star has the size $${star < 0.0005 ? "0.000" : star.toFixed(3)}$.` : "The oval is the ellipse of the two pentagons alone.");
    };
    box.append(says, buttons([
      ["Join the midpoints", () => {
        const grow = 1 / Math.cos(Math.PI / 5);
        c = c.map((v, k) => X.times(grow, X.mul(v, X.times(0.5, X.add([1, 0], X.turn(k / 5))))));
        steps++;
        draw();
      }],
      ["Only the pentagon", () => ((c = [[0, 0], [0.8, 0], [0, 0], [0, 0], [0, 0]]), (steps = 0), draw())],
      ["Start again", () => ((c = first), (steps = 0), draw())],
    ]));
    draw();
  },

  napoleon(box) {
    let z = [[205, 325], [395, 345], [275, 175]], outside = true;
    const svg = picture(box, "40 20 520 480", "A triangle with equilateral triangles on its sides"), under = group(svg), says = line();
    const up = ([x, y]) => [x, -y];
    const draw = () => {
      under.replaceChildren();
      const u = z.map(up), w = X.napoleon(u, outside), k = X.area(u) > 0 === outside ? 2 : 1;
      u.forEach((p, j) => {
        // The third corner: the end of the side, turned once more about the centre.
        const q = u[(j + 1) % 3], t = X.add(w[j], X.mul(X.turn(k / 3), X.add(q, X.times(-1, w[j]))));
        S("polygon", { points: pts([p, q, t].map(up)), class: "fs-side" }, under);
      });
      S("polygon", { points: pts(z), class: "fs-given" }, under);
      S("polygon", { points: pts(w.map(up)), class: "fs-ring" }, under);
      w.map(up).forEach(([cx, cy]) => S("circle", { cx, cy, r: 6, class: "fs-dot" }, under));
      hands.forEach((h) => h.draw());
      const s = w.map((p, j) => X.size(X.add(p, X.times(-1, w[(j + 1) % 3]))).toFixed(0));
      const big = Math.abs(X.area(X.napoleon(u, true))), small = Math.abs(X.area(X.napoleon(u, false)));
      says.innerHTML = inline(`The sides between the centres: $${s.join("$, $")}$. Areas: outer triangle $${big.toFixed(0)}$, inner $${small.toFixed(0)}$, yours $${Math.abs(X.area(u)).toFixed(0)}$.`);
    };
    const hands = z.map((_, j) => grip(svg, {
      label: () => `Corner ${j + 1}`, cls: "fs-hand", step: 10, at: () => z[j],
      to: ([x, y]) => {
        const next = z.with(j, [clamp(x, 200, 400), clamp(y, 170, 350)]);
        if (Math.abs(X.area(next)) > 900) (z = next), draw();
      },
    }));
    box.append(says, choice([[true, "Outwards"], [false, "Inwards"]], true, (v) => ((outside = v), draw())));
    draw();
  },

  blur(box) {
    const kinds = { one: ["1 crest", [[1, 0.9, 0.3]]], three: ["3 crests", [[3, 0.9, 0.1]]], five: ["5 crests", [[5, 0.9, 0.2]]], mix: ["A mixture", [[1, 0.35, 0.2], [2, 0.2, 0.7], [3, 0.25, 0.4], [7, 0.15, 0.1]]] };
    let kind = "three", l = 10;
    const two = el('<div class="fs-two"></div>');
    box.append(two);
    const ring = picture(two, "0 0 420 420", "A bright ring, and inside it the picture that the camera makes"), graph = picture(two, "0 0 420 420", "The brightness along the ring"), says = line();
    const cells = [195, 135].map((r) => Array.from({ length: 180 }, (_, i) => {
      const a = X.turn((i - 0.6) / 180), b = X.turn((i + 0.6) / 180), at = (v, s) => `${210 + v[1] * s} ${210 - v[0] * s}`;
      return S("path", { d: `M${at(a, r)}L${at(b, r)}L${at(b, r - 42)}L${at(a, r - 42)}Z` }, ring);
    }));
    const mark = S("path", { class: "fs-arc" }, ring);
    word(ring, 210, 205, "inside:", "fs-name");
    word(ring, 210, 230, "the camera", "fs-name");
    const draw = () => {
      const len = l / 60, list = kinds[kind][1], f = X.pattern(list), g = X.blurred(list, len);
      [f, g].forEach((h, k) => cells[k].forEach((c, i) => c.setAttribute("style", `fill:rgb(${Array(3).fill(Math.round(128 + 115 * h(i / 180)))})`)));
      const a = X.turn(-len / 2), b = X.turn(len / 2);
      mark.setAttribute("d", `M${210 + a[1] * 144} ${210 - a[0] * 144}A144 144 0 ${len > 0.5 ? 1 : 0} 1 ${210 + b[1] * 144} ${210 - b[0] * 144}`);
      graph.replaceChildren();
      for (const y of [110, 310]) S("line", { x1: 10, x2: 410, y1: y, y2: y, class: "fs-axis" }, graph);
      S("polyline", { points: curve(f, 10, 400, 110, 75), class: "fs-curve fs-curve--ink" }, graph);
      S("polyline", { points: curve(g, 10, 400, 310, 75), class: "fs-curve" }, graph);
      word(graph, 10, 22, "the ring", "fs-side-name");
      word(graph, 10, 222, "the camera", "fs-side-name");
      const top = (h) => Math.max(...Array.from({ length: 720 }, (_, i) => Math.abs(h(i / 720))));
      const part = top(g) / top(f);
      says.innerHTML = inline(`The arc has the length $\\ell = ${len.toFixed(3)}$. ${part < 1e-9 ? "*Nothing is left of the pattern.*" : `The strongest contrast is $${(100 * part).toFixed(0)}$ percent of what it was.`}`);
    };
    box.append(says, slider("Length of the arc", 1, 59, 1, l, (v) => ((l = v), draw())), choice(Object.entries(kinds).map(([k, v]) => [k, v[0]]), kind, (k) => ((kind = k), draw())));
    draw();
  },

  detector(box) {
    let N = 3;
    const svg = picture(box, "0 0 600 470", "A pattern, its average, and the weight"), says = line();
    const draw = () => {
      svg.replaceChildren();
      S("polyline", { points: curve(X.mountains, 20, 560, 170, 150), class: "fs-curve fs-curve--ink" }, svg);
      S("polyline", { points: curve((x) => X.smoothed(N, x), 20, 560, 170, 150), class: "fs-curve" }, svg);
      S("polygon", { points: `20,300 ${curve((x) => X.hill(N, x - 0.5), 20, 560, 300, 7.5)} 580,300`, class: "fs-hill" }, svg);
      S("line", { x1: 20, x2: 580, y1: 300, y2: 300, class: "fs-axis" }, svg);
      for (let n = -20; n <= 20; n++) {
        const h = 100 * X.pascal(N, n);
        S("rect", { x: 293 + n * 13.6, y: 440 - h, width: 10, height: h, class: n ? "fs-bar" : "fs-bar fs-bar--mid" }, svg);
      }
      S("line", { x1: 20, x2: 580, y1: 440, y2: 440, class: "fs-axis" }, svg);
      word(svg, 20, 205, "the weight", "fs-side-name");
      word(svg, 20, 345, "the factors", "fs-side-name");
      word(svg, 300, 464, "0", "fs-name");
      let gap = 0;
      for (let i = 0; i < 400; i++) gap = Math.max(gap, Math.abs(X.smoothed(N, i / 400) - X.mountains(i / 400)));
      says.innerHTML = inline(`$N = ${N}$. The average is nowhere further from the pattern than $${gap.toFixed(3)}$. The height of the pattern is $0.9$.`);
    };
    box.append(says, slider("$N$", 1, 200, 1, N, (v) => ((N = v), draw())));
    draw();
  },

  turns(box) {
    let N = 1, kind = "two";
    const alpha = () => (kind === "two" ? X.doubling : 0.3);
    const two = el('<div class="fs-two"></div>');
    box.append(two);
    const ring = picture(two, "0 0 420 420", "The ring of the logarithms, with an arc for each first digit"), bars = picture(two, "0 0 420 420", "How often each first digit has come, and its due"), says = line();
    const at = (x, r) => {
      const v = X.turn(x);
      return [210 + v[1] * r, 210 - v[0] * r];
    };
    const draw = () => {
      ring.replaceChildren();
      bars.replaceChildren();
      const here = X.digit((N - 1) * alpha()), c = X.counts(alpha(), N);
      for (let d = 1; d <= 9; d++) {
        const a = Math.log10(d), b = Math.log10(d + 1), big = b - a > 0.5 ? 1 : 0;
        S("path", { d: `M${at(a, 190)}A190 190 0 ${big} 1 ${at(b, 190)}L${at(b, 150)}A150 150 0 ${big} 0 ${at(a, 150)}Z`, class: `fs-digit${d === here ? " fs-digit--here" : ""}` }, ring);
        const [x, y] = at((a + b) / 2, 170);
        word(ring, x, y + 8, d, d === here ? "fs-no fs-no--here" : "fs-no");
        const h = (700 * c[d]) / N, x0 = 14 + (d - 1) * 44;
        S("rect", { x: x0, y: 370 - Math.min(h, 350), width: 34, height: Math.min(h, 350), class: d === here ? "fs-bar" : "fs-bar fs-bar--quiet" }, bars);
        S("line", { x1: x0 - 3, x2: x0 + 37, y1: 370 - 700 * X.due(d), y2: 370 - 700 * X.due(d), class: "fs-due" }, bars);
        word(bars, x0 + 17, 400, d, "fs-no");
      }
      S("line", { x1: 6, x2: 414, y1: 370, y2: 370, class: "fs-axis" }, bars);
      for (let k = 0; k < Math.min(N, 500); k++) {
        const [cx, cy] = at(k * alpha(), 136);
        S("circle", { cx, cy, r: N > 60 ? 3 : 5, class: "fs-place" }, ring);
      }
      const [cx, cy] = at((N - 1) * alpha(), 136);
      S("circle", { cx, cy, r: 10, class: "fs-dot" }, ring);
      says.innerHTML = inline(kind === "two" ? `$2^{${N - 1}}$ begins with $${here}$. ${N === 1 ? "This is the first power." : `Of these $${N}$ powers $${c[1]}$ ${c[1] === 1 ? "begins" : "begin"} with $1$, and $${c[7]}$ with $7$.`} The gold lines show the lengths of the arcs.` : `${N} ${N === 1 ? "step" : "steps"} with the turn $\\frac3{10}$. ${N > 10 ? "Only ten places are ever visited" : "Every step so far has found a new place"}. The gold lines show the lengths of the arcs.`);
    };
    const go = (k) => () => ((N = Math.min(N + k, 2000)), draw());
    box.append(says, buttons([["One step", go(1)], ["Ten steps", go(10)], ["A hundred", go(100)], ["Start again", () => ((N = 1), draw())]]), choice([["two", "Doubling"], ["tenth", "The turn $\\frac3{10}$"]], kind, (k) => ((kind = k), (N = 1), draw())));
    draw();
  },

  rhythm(box) {
    const L = 12, all = Array.from({ length: L }, (_, i) => i);
    let A = [0, 1, 6, 7], B = [0];
    const svg = picture(box, "0 0 484 430", "Twelve beats: the pattern, the starts, and the strokes on each beat"), says = line();
    const x = (i) => 6 + i * 39.5, rows = [["pattern", 26], ["starts", 104]];
    const keys = rows.map(([name, y], r) => {
      word(svg, 6, y - 8, name === "pattern" ? "The pattern" : "The starts", "fs-side-name");
      return all.map((i) => {
        const g = group(svg, { class: "fs-key" });
        S("rect", { x: x(i), y, width: 36, height: 46, rx: 4 }, g);
        word(g, x(i) + 18, y + 30, i, "fs-no");
        press(g, `Beat ${i} in the ${name}`, () => {
          const set = r ? B : A, next = set.includes(i) ? set.filter((v) => v !== i) : [...set, i];
          r ? (B = next) : (A = next);
          draw();
        });
        return g;
      });
    });
    word(svg, 6, 174, "The strokes", "fs-side-name");
    const under = group(svg);
    const draw = () => {
      keys.forEach((row, r) => row.forEach((g, i) => {
        const on = (r ? B : A).includes(i);
        g.classList.toggle("fs-key--on", on);
        g.setAttribute("aria-pressed", on);
      }));
      under.replaceChildren();
      const s = X.strokes(A, B, L);
      s.forEach((v, i) => {
        S("rect", { x: x(i), y: 182, width: 36, height: 46, rx: 4, class: v === 1 ? "fs-hit" : v ? "fs-clash" : "fs-gap" }, under);
        word(under, x(i) + 18, 212, v, v === 1 ? "fs-no fs-no--here" : "fs-no");
      });
      S("line", { x1: 6, x2: 478, y1: 330, y2: 330, class: "fs-axis" }, under);
      for (let k = 1; k < L; k++) {
        const a = (60 * X.loud(A, k, L)) / Math.max(1, A.length), b = (60 * X.loud(B, k, L)) / Math.max(1, B.length);
        S("rect", { x: x(k) + 6, y: 328 - a, width: 24, height: a, class: "fs-bar" }, under);
        S("rect", { x: x(k) + 6, y: 332, width: 24, height: b, class: "fs-bar fs-bar--ink" }, under);
        word(under, x(k) + 18, 420, k, "fs-no");
      }
      word(under, 6, 258, "Above: the pattern. Below: the starts.", "fs-side-name");
      const none = s.filter((v) => !v).length, many = s.filter((v) => v > 1).length;
      says.innerHTML = inline(!none && !many ? "**Every beat is struck exactly once.** In no column are there two bars." : `Beats without a stroke: $${none}$. Beats with more than one: $${many}$.`);
    };
    box.append(says, buttons([["No starts", () => ((B = []), draw())], ["The pattern $0, 1, 3$", () => ((A = [0, 1, 3]), (B = [0]), draw())], ["The pattern $0, 1, 6, 7$", () => ((A = [0, 1, 6, 7]), (B = [0]), draw())]]));
    draw();
  },

  undo(box) {
    let g = 0;
    const svg = picture(box, "0 0 600 510", "The pattern, its blurred picture, and what division makes of the picture"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const eps = g / 10000, back = X.recovered(eps);
      const id = "fs-window";
      S("rect", { x: 10, y: 345, width: 580, height: 160 }, S("clipPath", { id }, S("defs", {}, svg)));
      [["the pattern", X.pattern(X.wires), 90, 60, "fs-curve--ink"], ["the camera", X.grainy(eps), 260, 60, ""], ["after division", back, 425, 60, ""]].forEach(([name, f, y, h, cls], i) => {
        S("line", { x1: 10, x2: 590, y1: y, y2: y, class: "fs-axis" }, svg);
        const p = S("polyline", { points: curve(f, 10, 580, y, h, 600), class: `fs-curve ${cls}` }, svg);
        if (i === 2) p.setAttribute("clip-path", `url(#${id})`);
        word(svg, 10, [18, 190, 340][i], name, "fs-side-name");
      });
      let worst = 0;
      const f = X.pattern(X.wires);
      for (let i = 0; i < 1000; i++) worst = Math.max(worst, Math.abs(back(i / 1000) - f(i / 1000)));
      says.innerHTML = inline(g ? `Each wave of the blurred picture is wrong by at most $${eps.toFixed(4)}$. After the division the pattern is wrong by up to $${worst.toFixed(2)}$. The pattern itself is never larger than $1.05$.` : "No grain. The division gives the pattern back.");
    };
    box.append(says, slider("Grain", 0, 50, 1, 0, (v) => ((g = v), draw())));
    draw();
  },
};
