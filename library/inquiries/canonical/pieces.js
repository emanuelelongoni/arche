// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, press, grip, group, focused } from "../draw.js";
import * as X from "./math.js";

const num = (n) => String(n).replace("-", "−");
/** Draws again and gives the focus back to the thing with the same mark. */
const keep = (box, draw) => {
  const at = focused(box)?.dataset?.k;
  draw();
  if (at !== undefined) box.querySelector(`[data-k="${at}"]`)?.focus({ preventScroll: true });
};
/** An arrow between two round places, a little bent; a loop if they are the same. */
const link = (svg, a, b, r, cls, out = [0, -1]) => {
  if (a === b) {
    const [x, y] = a, [u, v] = out, w = [-v, u], p = (s, t) => `${x + s * u + t * w[0]} ${y + s * v + t * w[1]}`;
    S("path", { d: `M${p(r * 0.8, r * 0.6)}C${p(r * 2.5, r * 1.6)} ${p(r * 2.5, -r * 1.6)} ${p(r * 1.05, -r * 0.6)}`, class: cls }, svg);
    return S("path", { d: `M${p(r * 0.85, -r * 0.5)}L${p(r * 1.6, -r * 0.45)}L${p(r * 1.25, -r * 1.05)}Z`, class: `${cls} ca-tip` }, svg);
  }
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], n = [-u[1], u[0]], c = [(a[0] + b[0]) / 2 + 0.16 * d * n[0], (a[1] + b[1]) / 2 + 0.16 * d * n[1]];
  const to = (q, m) => { const e = Math.hypot(c[0] - q[0], c[1] - q[1]); return [q[0] + ((c[0] - q[0]) / e) * m, q[1] + ((c[1] - q[1]) / e) * m]; };
  const s = to(a, r), e = to(b, r + 13), t = to(b, r + 2), w = [t[0] - e[0], t[1] - e[1]];
  S("path", { d: `M${s}Q${c} ${e}`, class: cls }, svg);
  S("path", { d: `M${t}L${e[0] - 0.65 * w[1]} ${e[1] + 0.65 * w[0]}L${e[0] + 0.65 * w[1]} ${e[1] - 0.65 * w[0]}Z`, class: `${cls} ca-tip` }, svg);
};
const ring = (n, [x, y], r) => Array.from({ length: n }, (_, i) => { const t = (2 * Math.PI * i) / n - Math.PI / 2; return [x + r * Math.cos(t), y + r * Math.sin(t)]; });
/** Rows of dots. A press on a dot gives the row this length, a press on its last dot makes it shorter. */
const dots = (svg, rows, columns, [x0, y0], gap, change) => rows.forEach((m, i) => {
  for (let j = 0; j < columns; j++) {
    const x = x0 + j * gap, y = y0 + i * gap;
    if (j + 1 < m) S("line", { x1: x, y1: y, x2: x + gap, y2: y, class: "ca-chain" }, svg);
  }
  for (let j = 0; j < columns; j++) {
    const x = x0 + j * gap, y = y0 + i * gap, g = group(svg, { class: `ca-dot${j < m ? ` ca-on ca-side${j % 2}` : ""}`, "data-k": `${i}-${j}` });
    S("rect", { x: x - gap / 2, y: y - gap / 2, width: gap, height: gap, class: "ca-field" }, g);
    S("circle", { cx: x, cy: y, r: j < m ? 15 : 6 }, g);
    press(g, `Row ${i + 1}, dot ${j + 1}`, () => change(i, m === j + 1 ? j : j + 1));
  }
});

export const pieces = {
  cat(box) {
    let N = 24, k = 0;
    const svg = picture(box, "0 0 480 480", "The head of a cat, made of squares"), says = line();
    const draw = () => {
      const now = X.picture(k, N), w = 480 / N, home = X.same(X.power(k, N), N);
      svg.replaceChildren();
      S("rect", { x: 0, y: 0, width: 480, height: 480, class: "ca-paper" }, svg);
      for (const c of [1, 2, 3]) S("path", { d: now.flatMap((r, y) => r.map((v, x) => (v === c ? `M${(x * w).toFixed(2)} ${(y * w).toFixed(2)}h${(w + 0.3).toFixed(2)}v${(w + 0.3).toFixed(2)}h${(-w - 0.3).toFixed(2)}Z` : ""))).join(""), class: `ca-fur${c}` }, svg);
      says.textContent = k === 0 ? "No step has been done yet." : `After ${k} ${k === 1 ? "step" : "steps"}.${home ? " The picture is back, with every point in its place." : ""}`;
    };
    box.append(says, choice([[24, "24 × 24 points"], [25, "25 × 25 points"], [29, "29 × 29 points"]], 24, (v) => ((N = v), (k = 0), draw())), buttons([["One step", () => (k++, draw())], ["Begin again", () => ((k = 0), draw())]]));
    draw();
  },

  names(box) {
    let g = X.right, sel = null, n = 0;
    const svg = picture(box, "0 0 700 370", "Two moves of seven points, drawn with arrows"), says = line(), A = ring(7, [175, 188], 125), B = ring(7, [525, 188], 125);
    const draw = () => {
      svg.replaceChildren();
      X.left.forEach((j, i) => link(svg, A[i], A[j], 23, "ca-link"));
      g.forEach((j, i) => link(svg, B[i], B[j], 23, `ca-link${X.left[i] === j ? " ca-fits" : ""}`));
      A.forEach(([x, y], i) => { S("circle", { cx: x, cy: y, r: 23, class: "ca-place" }, svg); S("text", { x, y: y + 8 }, svg).textContent = i + 1; });
      B.forEach(([x, y], i) => {
        const e = group(svg, { class: `ca-point${sel === i ? " ca-sel" : ""}`, "data-k": i });
        S("circle", { cx: x, cy: y, r: 23 }, e);
        S("text", { x, y: y + 8 }, e).textContent = i + 1;
        press(e, `Name ${i + 1} on the right`, () => {
          if (sel === null) sel = i;
          else { if (sel !== i) (g = X.rename(g, sel, i)), n++; sel = null; }
          keep(box, draw);
        });
      });
      const m = X.agree(X.left, g), so = `${n} ${n === 1 ? "exchange" : "exchanges"} so far.`;
      says.textContent = m === 7 ? `All seven arrows agree. It is the same move. ${so}` : sel === null ? `${m} of the seven arrows on the right ${m === 1 ? "is" : "are"} as on the left. ${so}` : `Now press the name with which ${sel + 1} is to be exchanged.`;
    };
    box.append(says, buttons([["Begin again", () => ((g = X.right), (sel = null), (n = 0), draw())]]));
    draw();
  },

  orbit(box) {
    let p = 7, v = [1, 0];
    const svg = picture(box, "0 0 500 500", "The points of a plane modulo a prime"), says = line();
    const draw = () => {
      const w = 480 / p, at = ([x, y]) => [10 + (x + 0.5) * w, 490 - (y + 0.5) * w], way = X.orbit(v, p), here = new Map(way.map(([x, y], i) => [x + p * y, i])), zero = v[0] === 0 && v[1] === 0;
      svg.replaceChildren();
      for (let t = 0; t < p && !zero; t++) { const [x, y] = at([(t * v[0]) % p, (t * v[1]) % p]); S("rect", { x: x - w / 2, y: y - w / 2, width: w, height: w, class: "ca-ray" }, svg); }
      for (let y = 0; y < p; y++) for (let x = 0; x < p; x++) {
        const [a, b] = at([x, y]), i = here.get(x + p * y), g = group(svg, { class: `ca-spot${i === undefined ? "" : " ca-seen"}`, "data-k": x + p * y });
        S("rect", { x: a - w / 2, y: b - w / 2, width: w, height: w, class: "ca-field" }, g);
        S("circle", { cx: a, cy: b, r: i === undefined ? 4 : Math.min(17, w * 0.44) }, g);
        if (i !== undefined) S("text", { x: a, y: b + 6 }, g).textContent = i;
        press(g, `Point ${x}, ${y}`, () => ((v = [x, y]), keep(box, draw)));
      }
      says.textContent = zero ? "Zero always stays where it is." : `Modulo ${p} the point (${v[0]}, ${v[1]}) is back after ${way.length} steps. ${X.stays(v, p) ? "It never leaves the coloured line through zero." : "It leaves the coloured line through zero."}`;
    };
    box.append(says, choice([[7, "p = 7"], [11, "p = 11"], [13, "p = 13"]], 7, (q) => ((p = q), (v = [1, 0]), draw())));
    draw();
  },

  chains(box) {
    let rows = [3, 3, 2, 1, 0];
    const svg = picture(box, "0 0 520 330", "Five rows of dots"), says = line();
    const draw = () => {
      const r = X.ranks(rows);
      svg.replaceChildren();
      dots(svg, rows, 6, [55, 45], 60, (i, m) => ((rows = rows.map((x, j) => (j === i ? m : x))), keep(box, draw)));
      says.textContent = `${r[0]} dots. The ranks are ${r.join(", ")}.${String(r) === String(X.wanted) ? " These are the ranks that were asked for." : ""}`;
    };
    box.append(says, buttons([["Begin again", () => ((rows = [3, 3, 2, 1, 0]), draw())]]));
    draw();
  },

  halves(box) {
    let rows = [5, 0, 0];
    const svg = picture(box, "0 0 560 500", "Above the chains of S, below the chains of its square"), says = line();
    const draw = () => {
      svg.replaceChildren();
      dots(svg, rows, 8, [45, 45], 62, (i, m) => ((rows = rows.map((x, j) => (j === i ? m : x))), keep(box, draw)));
      S("line", { x1: 10, x2: 550, y1: 212, y2: 212, class: "ca-rule" }, svg);
      let y = 246;
      rows.forEach((m) => [0, 1].forEach((s) => {
        const n = s ? Math.floor(m / 2) : Math.ceil(m / 2);
        for (let j = 0; j < n; j++) {
          if (j + 1 < n) S("line", { x1: 45 + 62 * j, y1: y, x2: 107 + 62 * j, y2: y, class: "ca-chain" }, svg);
        }
        for (let j = 0; j < n; j++) S("circle", { cx: 45 + 62 * j, cy: y, r: 13, class: `ca-below${s}` }, svg);
        if (n) y += 44;
      }));
      const h = X.halves(rows);
      says.textContent = !h.length ? "There is no chain at all." : `The chains of S have the lengths ${rows.filter(Boolean).sort((a, b) => b - a).join(", ")}, those of its square ${h.join(", ")}.${String(h) === String(X.target) ? " That is what was wanted." : ""}`;
    };
    box.append(says, buttons([["Begin again", () => ((rows = [5, 0, 0]), draw())]]));
    draw();
  },

  ends(box) {
    let n = 4, f = [1, 2, 1, 0], all = 0, good = 0;
    const svg = picture(box, "0 0 700 380", "Points, each with an arrow to some point"), says = line();
    const once = () => { f = X.toss(n, Math.random); all++; if (X.end(f).length === 1) good++; };
    const draw = () => {
      const P = ring(n, [350, 195], 110), last = X.end(f);
      svg.replaceChildren();
      f.forEach((j, i) => link(svg, P[i], P[j], 22, "ca-link", [(P[i][0] - 350) / 110, (P[i][1] - 195) / 110]));
      P.forEach(([x, y], i) => S("circle", { cx: x, cy: y, r: 22, class: last.includes(i) ? "ca-last" : "ca-place" }, svg));
      const now = last.length === 1 ? "Here everything ends at one place." : `Here everything ends in a circle, or in several, with ${last.length} points together.`;
      says.textContent = `${now} ${all ? `One place: ${good} of ${all} tosses, that is ${((100 * good) / all).toFixed(1)} percent.` : "Nothing has been tossed yet."}`;
    };
    const first = { 3: [1, 2, 1], 4: [1, 2, 1, 0], 5: [1, 2, 1, 0, 0] };
    box.append(says, choice([[3, "3 points"], [4, "4 points"], [5, "5 points"]], 4, (v) => ((n = v), (f = first[v]), (all = good = 0), draw())), buttons([["Toss once", () => (once(), draw())], ["Toss a thousand times", () => { for (let i = 0; i < 1000; i++) once(); draw(); }]]));
    draw();
  },

  mirror(box) {
    let kind = "diagonal", v = [3, 1];
    // The point stays where the whole parallelogram fits: its far corner is (x + y, x + y) or (2x, 0).
    const best = { diagonal: null, flat: null }, k = 44, O = [350, 220], svg = picture(box, "0 0 700 440", "Squared paper with a mirror, a point and its image"), says = line(), on = ([x, y]) => [O[0] + k * x, O[1] - k * y];
    const back = group(svg), fig = group(svg);
    for (let x = -7; x <= 7; x++) for (let y = -4; y <= 4; y++) { const [a, b] = on([x, y]); S("circle", { cx: a, cy: b, r: 3, class: "ca-grid" }, back); }
    const g = grip(svg, { label: () => "The point", cls: "ca-grip", step: k, at: () => on(v), to: ([x, y]) => { const c = (z, m) => Math.max(-m, Math.min(m, Math.round(z))); const a = c((x - O[0]) / k, kind === "flat" ? 3 : 4), b = c((O[1] - y) / k, 4); v = [a, kind === "flat" ? b : Math.max(-4 - a, Math.min(4 - a, b))]; draw(); } });
    const draw = () => {
      const w = X.mirrors[kind](v), a = X.area(v, w), o = on([0, 0]), p = on(v), q = on(w), s = on([v[0] + w[0], v[1] + w[1]]), m = kind === "flat" ? [on([-7.6, 0]), on([7.6, 0])] : [on([-4.7, -4.7]), on([4.7, 4.7])];
      if (a) best[kind] = Math.min(best[kind] ?? 99, a);
      fig.replaceChildren();
      S("path", { d: `M${m[0]}L${m[1]}`, class: "ca-glass" }, fig);
      S("path", { d: `M${o}L${p}L${s}L${q}Z`, class: "ca-area" }, fig);
      S("circle", { cx: q[0], cy: q[1], r: 12, class: "ca-image" }, fig);
      S("circle", { cx: o[0], cy: o[1], r: 6, class: "ca-zero" }, fig);
      g.draw();
      says.textContent = `The point (${v.map(num).join(", ")}) and its image (${w.map((z) => num(z + 0)).join(", ")}) span the area ${a}.${best[kind] === null ? "" : ` The smallest area above zero with this mirror so far: ${best[kind]}.`}`;
    };
    box.append(says, choice([["diagonal", "Mirror one: exchange x and y"], ["flat", "Mirror two: y becomes −y"]], "diagonal", (z) => ((kind = z), (v = [3, 1]), draw())));
    draw();
  },
};
