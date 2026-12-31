// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const f1 = (x) => x.toFixed(1);
const join = (list, close = "") => `M${list.map((p) => p.map(f1).join(" ")).join("L")}${close}`;
const seg = (parent, [p, q], cls) => S("line", { x1: f1(p[0]), y1: f1(p[1]), x2: f1(q[0]), y2: f1(q[1]), class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: f1(x), cy: f1(y), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));

export const pieces = {
  heights(box) {
    const svg = picture(box, "0 0 640 330", "The readings of the device along the track, which has been cut open"), says = line(), W = 560, at = (t) => 40 + W * t, up = (h) => 290 - 2.6 * h;
    let h = [35, 60, 82, 55, 70, 30, 14, 20], level = 50;
    S("path", { d: `M40 20V300M600 20V300`, class: "heights__cut" }, svg);
    text(svg, [40, 325], "heights__name", "start");
    text(svg, [600, 325], "heights__name", "start");
    const curve = S("path", { class: "heights__curve" }, svg), now = S("line", { x1: 40, x2: 600, class: "heights__level" }, svg), marks = S("g", {}, svg);
    const hands = Array.from({ length: 8 }, (_, i) => grip(svg, { label: () => `Height at place ${i + 1} of 8`, cls: "heights__hand", step: 6, at: () => [at(i / 8), up(h[i])], to: ([, y]) => ((h[i] = Math.round(clamp((290 - y) / 2.6, 0, 100))), draw()) }));
    const draw = () => {
      curve.setAttribute("d", join(Array.from({ length: 321 }, (_, k) => [at(k / 320), up(X.between(h, k / 320))])));
      now.setAttribute("y1", f1(up(level)));
      now.setAttribute("y2", f1(up(level)));
      marks.replaceChildren();
      X.stretches(h, level).forEach((i) => seg(marks, [[at(i / 8), up(level)], [at((i + 1) / 8), up(level)]], "heights__level heights__stretch"));
      X.placesAt(h, level).forEach((t) => dot(marks, [at(t), up(level)], 6, "heights__mark"));
      hands.forEach((g) => g.draw());
      says.textContent = X.heightWords(h, level);
    };
    box.append(side(says, slider("Reading", 0, 100, 1, level, (v) => ((level = v), draw()))));
    draw();
  },

  delay(box) {
    const svg = picture(box, "0 0 640 300", "On the left the runner on the track, on the right the point with the two readings"), says = line(), L = [150, 150], R = [470, 150], r = 115;
    let theta = 50, alpha = 0;
    const rad = (d) => (d * Math.PI) / 180, on = (d) => [L[0] + r * Math.cos(rad(d)), L[1] - r * Math.sin(rad(d))], pair = (t) => X.delayed(t, rad(alpha)).map((v, i) => (i ? R[1] - r * v : R[0] + r * v));
    S("circle", { cx: L[0], cy: L[1], r, class: "delay__track" }, svg);
    S("path", { d: `M${R[0] - 135} ${R[1]}H${R[0] + 135}M${R[0]} ${R[1] - 135}V${R[1] + 135}`, class: "delay__axes" }, svg);
    text(svg, [R[0] + 148, R[1] + 6], "delay__name", "now");
    text(svg, [R[0] + 34, R[1] - 122], "delay__name", "later");
    const arc = S("path", { class: "delay__arc" }, svg), bent = S("path", { class: "delay__bent" }, svg), spot = S("circle", { r: 9, class: "delay__spot" }, svg), late = S("circle", { r: 9, class: "delay__late" }, svg);
    const hand = grip(svg, { label: () => "The runner", cls: "delay__hand", step: 12, at: () => on(theta), to: ([x, y]) => ((theta = (Math.atan2(L[1] - y, x - L[0]) * 180) / Math.PI), draw()) });
    const draw = () => {
      arc.setAttribute("d", join(Array.from({ length: 61 }, (_, k) => on(theta + (alpha * k) / 60))));
      bent.setAttribute("d", join(Array.from({ length: 121 }, (_, k) => pair((k * Math.PI) / 60)), "Z"));
      const p = pair(rad(theta)), q = on(theta + alpha);
      spot.setAttribute("cx", f1(p[0]));
      spot.setAttribute("cy", f1(p[1]));
      late.setAttribute("cx", f1(q[0]));
      late.setAttribute("cy", f1(q[1]));
      hand.draw();
      says.textContent = X.delayWords(rad(theta), rad(alpha));
    };
    box.append(side(slider("How far one runs, in degrees", 0, 360, 5, alpha, (v) => ((alpha = v), draw())), says));
    draw();
  },

  photo(box) {
    const svg = picture(box, "-200 -175 400 350", "A photograph of a network of bridges"), says = line();
    let name = "five", turn = 20, tip = 16;
    const draw = () => {
      svg.replaceChildren();
      const N = X.networks[name], flat = X.photograph(N.towns, (turn * Math.PI) / 180, (tip * Math.PI) / 180), at = (p) => [p[0] * 125, -p[1] * 125];
      // Not rounded, so that the bridges cross in the picture where the count says so, also very near a town.
      N.bridges.forEach(([a, b]) => S("line", { x1: at(flat[a])[0], y1: at(flat[a])[1], x2: at(flat[b])[0], y2: at(flat[b])[1], class: "photo__bridge" }, svg));
      const m = X.crossings(flat, N.bridges), close = m.some((p) => flat.some((t) => Math.hypot(p[0] - t[0], p[1] - t[1]) * 125 < 20));
      m.forEach((p) => S("circle", { cx: at(p)[0], cy: at(p)[1], r: 9, class: "photo__cross" }, svg));
      flat.forEach((p, i) => dot(svg, at(p), 11, name === "wells" && i > 2 ? "photo__town photo__town--well" : "photo__town"));
      says.textContent = `${X.photoWords(m.length)}${close ? " Some of this is very near a town." : ""}`;
    };
    box.append(side(says, slider("Turn it round", 0, 360, 2, turn, (v) => ((turn = v), draw())), slider("Tip it over", -90, 90, 2, tip, (v) => ((tip = v), draw())), choice(Object.entries(X.networks).map(([k, v]) => [k, v.name]), name, (n) => ((name = n), draw()))));
    draw();
  },

  bag(box) {
    const svg = picture(box, "0 0 660 260", "Your four points on the left, the kite on the right"), says = line(), U = 62;
    let p = [[0, 3], [2, 3], [3, 1], [0, 0]];
    const at = (o, [x, y]) => [o + U * x, 226 - U * y];
    const grid = (o) => {
      for (let x = 0; x < 5; x++) for (let y = 0; y < 4; y++) dot(svg, at(o, [x, y]), 3, "bag__peg");
    };
    grid(24);
    grid(384);
    const lines = (parent, o, q, cls) => q.forEach((a, i) => q.slice(i + 1).forEach((b) => seg(parent, [at(o, a), at(o, b)], cls)));
    lines(svg, 384, X.kite, "bag__line bag__line--kite");
    X.kite.forEach((a) => dot(svg, at(384, a), 9, "bag__point"));
    const mine = S("g", {}, svg);
    const hands = p.map((_, i) => grip(svg, { label: () => `Point ${i + 1}`, cls: "bag__hand", step: U, at: () => at(24, p[i]), to: ([x, y]) => {
      const q = [clamp(Math.round((x - 24) / U), 0, 4), clamp(Math.round((226 - y) / U), 0, 3)];
      if (!p.some((r, j) => j !== i && r[0] === q[0] && r[1] === q[1])) ((p[i] = q), draw());
    } }));
    const draw = () => {
      mine.replaceChildren();
      lines(mine, 24, p, "bag__line");
      hands.forEach((g) => g.draw());
      says.textContent = X.bagWords(p);
    };
    box.append(side(el(`<p class="bag__goal">The kite: ${X.squares(X.kite).map(X.root).join(", ")}.</p>`), says));
    draw();
  },

  cones(box) {
    const svg = picture(box, "0 0 640 330", "Stations along a road, and the temperatures that are possible"), says = line(), at = (x, t) => [30 + 29 * x, 170 - 11 * t];
    let st = [[3, 4], [9, 0], [16, 5]], x = 6;
    // What lies above or below the frame is cut off and not bent.
    S("rect", { x: 30, y: 10.5, width: 580, height: 286 }, S("clipPath", { id: "cones-frame" }, svg));
    const inside = S("g", { "clip-path": "url(#cones-frame)" }, svg);
    const area = S("path", { class: "cones__area" }, inside), rays = S("g", {}, svg), high = S("path", { class: "cones__bound" }, inside), low = S("path", { class: "cones__bound" }, inside), here = S("line", { class: "cones__here" }, svg);
    S("path", { d: "M30 312H610", class: "cones__road" }, svg);
    [0, 5, 10, 15, 20].forEach((k) => text(svg, [at(k, 0)[0], 306], "cones__name", k));
    const hands = st.map((_, i) => grip(svg, { label: () => `Station ${i + 1}`, cls: "cones__hand", step: 14, at: () => at(...st[i]), to: ([u, v]) => ((st[i] = [clamp(Math.round((u - 30) / 14.5) / 2, 0, 20), clamp(Math.round((170 - v) / 5.5) / 2, -9, 12)]), draw()) }));
    const draw = () => {
      // The stations stand at half units, so the bounds are straight between the quarters of a kilometre. Nothing is rounded.
      const xs = Array.from({ length: 81 }, (_, k) => k / 4), ok = X.fits(st), exact = (list, close = "") => `M${list.map((p) => p.join(" ")).join("L")}${close}`;
      const up = xs.map((v) => at(v, X.highest(st, v))), down = xs.map((v) => at(v, X.lowest(st, v)));
      area.setAttribute("d", ok ? exact([...up, ...down.toReversed()], "Z") : "");
      high.setAttribute("d", ok ? exact(up) : "");
      low.setAttribute("d", ok ? exact(down) : "");
      rays.replaceChildren();
      for (const [a, f] of st) for (const s of [1, -1]) for (const w of [1, -1]) {
        const far = Math.min(w > 0 ? 20 - a : a, s > 0 ? 14.5 - f : f + 11.5);
        seg(rays, [at(a, f), at(a + w * far, f + s * far)], "cones__ray");
      }
      const [u] = at(x, 0);
      ["x1", "x2"].forEach((k) => here.setAttribute(k, f1(u)));
      here.setAttribute("y1", 12);
      here.setAttribute("y2", 285);
      hands.forEach((g) => g.draw());
      says.textContent = X.coneWords(st, x);
    };
    box.append(side(says, slider("Kilometre", 0, 20, 0.5, x, (v) => ((x = v), draw()))));
    draw();
  },

  sheets(box) {
    const svg = picture(box, "0 0 640 400", "Five sheets with dark squares, and all of them laid on top of each other"), says = line();
    let p = [0.31, 0.62];
    const big = [195, 6, 250], small = (q) => [8 + 128 * q, 276, 112], put = ([x0, y0, w], [x, y]) => [x0 + w * x, y0 + w * (1 - y)];
    const sheet = (f, q, cls) => {
      const [x0, y0, w] = f;
      const wide = (a, b) => Math.max(w * (b - a), 1.6), from = (a) => Math.min(w * a, w - 1.6); // a block that is a point still gets a thin line
      for (const [a, b] of X.blocks(q)) for (const [c, d] of X.blocks(q)) S("rect", { x: f1(x0 + from(a)), y: f1(y0 + w - from(c) - wide(c, d)), width: f1(wide(a, b)), height: f1(wide(c, d)), class: cls }, svg);
    };
    S("rect", { x: big[0], y: big[1], width: big[2], height: big[2], class: "sheets__frame" }, svg);
    for (let i = 0; i < X.CELLS; i++) for (let j = 0; j < X.CELLS; j++) {
      const w = big[2] / X.CELLS, n = X.darkSheets((i + 0.5) / X.CELLS, (j + 0.5) / X.CELLS);
      S("rect", { x: f1(big[0] + i * w), y: f1(big[1] + (X.CELLS - 1 - j) * w), width: f1(w), height: f1(w), class: `sheets__cell sheets__cell--${n}` }, svg);
    }
    [0, 1, 2, 3, 4].forEach((q) => {
      const [x0, y0, w] = small(q);
      S("rect", { x: x0, y: y0, width: w, height: w, class: "sheets__frame" }, svg);
      sheet(small(q), q, "sheets__dark");
    });
    const spots = [0, 1, 2, 3, 4].map(() => S("circle", { r: 7 }, svg));
    const hand = grip(svg, { label: () => "The point", cls: "sheets__hand", step: 5, at: () => put(big, p), to: ([x, y]) => ((p = [clamp((x - big[0]) / big[2], 0, 1), clamp(1 - (y - big[1]) / big[2], 0, 1)]), draw()) });
    const draw = () => {
      spots.forEach((s, q) => {
        const [x, y] = put(small(q), p);
        s.setAttribute("cx", f1(x));
        s.setAttribute("cy", f1(y));
        s.setAttribute("class", X.dark(...p, q) ? "sheets__spot sheets__spot--in" : "sheets__spot");
      });
      hand.draw();
      says.textContent = X.sheetWords(...p);
    };
    box.append(side(says));
    draw();
  },

  hexagon(box) {
    const svg = picture(box, "-200 -160 400 330", "Six points in parallel light, and their shadows on a wall"), says = line();
    let deg = 12;
    const all = S("g", {}, svg);
    const draw = () => {
      all.replaceChildren();
      S("path", { d: "M-190 140H190", class: "hexagon__wall" }, all);
      const pts = [0, 1, 2, 3, 4, 5].map((i) => X.corner(i, (deg * Math.PI) / 180).map((v) => 120 * v));
      pts.forEach(([x, y], i) => seg(all, [[x, -y - 15], [x, 140]], `hexagon__ray hexagon__ray--${i % 2}`));
      pts.forEach(([x, y], i) => {
        dot(all, [x, -y - 15], 11, `hexagon__point hexagon__point--${i % 2}`);
        S("rect", { x: f1(x - 9), y: i % 2 ? 153 : 141, width: 18, height: 11, class: `hexagon__shadow hexagon__point--${i % 2}` }, all);
      });
      says.textContent = X.shadowWords(deg);
    };
    box.append(side(says, slider("Turn the table", 0, 180, 1, deg, (v) => ((deg = v), draw()))));
    draw();
  },

  table(box) {
    const grid = el('<div class="table__grid" role="group" aria-label="A table with four rows and four columns"></div>'), says = line();
    let seen = new Set();
    const cells = Array.from({ length: 16 }, (_, k) => {
      const b = el('<button type="button" class="table__cell"></button>');
      b.addEventListener("click", () => (seen.has(k) ? seen.delete(k) : seen.add(k), draw()));
      grid.append(b);
      return b;
    });
    const draw = () => {
      const known = X.follow(seen);
      cells.forEach((b, k) => {
        const v = X.hiddenRows[Math.floor(k / 4)] + X.hiddenColumns[k % 4], name = `Row ${Math.floor(k / 4) + 1}, column ${(k % 4) + 1}`;
        b.textContent = known[k] ? v : "";
        b.className = `table__cell${seen.has(k) ? " seen" : known[k] ? " known" : ""}`;
        b.setAttribute("aria-label", `${name}: ${known[k] ? v : "covered"}`);
        b.setAttribute("aria-pressed", seen.has(k));
      });
      says.textContent = X.tableWords(seen, known);
    };
    box.append(grid, side(says, buttons([["Cover all cells", () => ((seen = new Set()), draw())]])));
    draw();
  },
};
