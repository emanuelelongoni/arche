// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "tag mid") => (S("text", { x, y, class: cls }, to).textContent = text);
const seg = (to, p, q, cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, to);
const dot = (to, [cx, cy], r, cls) => S("circle", { cx, cy, r, class: cls }, to);
const poly = (to, pts, cls) => S("polygon", { points: pts.map((p) => p.map((x) => x.toFixed(1)).join()).join(" "), class: cls }, to);
const oval = (to, e, cls) => poly(to, Array.from({ length: 90 }, (_, i) => X.point(e, (i * Math.PI) / 45)), cls);
const within = ([x, y], w, h, edge = 16) => x >= edge && y >= edge && x <= w - edge && y <= h - edge;

export const pieces = {
  jumps(box) {
    const w = 640, h = 500, svg = used(box, `0 0 ${w} ${h}`, "Three stones and a frog"), says = line();
    let stones = [[250, 235], [375, 210], [345, 345]], frog = [290, 305], n = 0;
    const under = group(svg), fits = (s, x) => X.way(x, s, 6).every((p) => within(p, w, h));
    const pins = stones.map((_, i) => {
      const g = grip(svg, {
        label: () => `Stone ${"ABC"[i]}`, cls: "stone", step: 8, at: () => stones[i],
        to: (p) => {
          const next = stones.map((s, k) => (k === i ? p : s));
          if (fits(next, frog)) (stones = next), draw();
        },
      });
      word(g, [0, -20], "ABC"[i]);
      return g;
    });
    const f = grip(svg, { label: () => "The frog's first place", cls: "frog", step: 8, at: () => frog, to: (p) => fits(stones, p) && ((frog = p), draw()) });
    const draw = () => {
      under.replaceChildren();
      const way = X.way(frog, stones, n);
      for (let i = 1; i < way.length; i++) seg(under, way[i - 1], way[i], "hop"), dot(under, way[i], 6, "land"), i < 6 && word(under, [way[i][0] + 15, way[i][1] + 6], String(i), "tag small");
      [...pins, f].forEach((g) => g.draw());
      say(says, n === 0 ? "The round green mark is the frog. It jumps over $A$ first." : n === 6 ? "After six jumps the frog is where it began. Pull a stone, or the frog." : `After ${n === 1 ? "$1$ jump" : `$${n}$ jumps`}. Next comes $${"ABC"[n % 3]}$.`);
    };
    box.append(says, buttons([["Jump", () => ((n = n === 6 ? 1 : n + 1), draw())], ["All six", () => ((n = 6), draw())], ["Back to the start", () => ((n = 0), draw())]]));
    draw();
  },

  triangle(box) {
    const w = 640, h = 480, svg = used(box, `0 0 ${w} ${h}`, "An ellipse that touches the three sides of a triangle"), says = line();
    let at = [[70, 430], [585, 390], [300, 45]], name = [0.45, 0.33, 0.22];
    const under = group(svg);
    const corners = at.map((_, i) =>
      grip(svg, {
        label: () => `Corner ${"ABC"[i]}`, cls: "corner", step: 10, at: () => at[i],
        to: (p) => {
          const next = at.map((x, k) => (k === i ? p : x));
          if (within(p, w, h) && Math.abs(X.area(...next)) > 9000 && X.area(...next) * X.area(...at) > 0) (at = next), draw();
        },
      }),
    );
    const mid = grip(svg, { label: () => "The centre of the ellipse", cls: "middle", step: 5, at: () => X.sum(name, at), to: (p) => {
      const n = X.names(p, at);
      if (n.every((x) => x > 0.01 && x < 0.49)) (name = n), draw();
    } });
    const draw = () => {
      under.replaceChildren();
      poly(under, at, "big");
      const e = X.inside(name, at);
      oval(under, e, "oval");
      [...corners, mid].forEach((g) => g.draw());
      say(says, `The ellipse fills $${(100 * e.part).toFixed(1)}$ per cent of the triangle. Pull its centre, and then the corners.`);
    };
    box.append(says);
    draw();
  },

  jugs(box) {
    const svg = picture(box, "0 0 640 560", "Triangular paper: each place stands for the litres in three jugs"), says = line();
    let sizes = [8, 5, 3], way = [[8, 0, 0]];
    const corner = [[320, 50], [600, 515], [40, 515]], at = (n) => X.sum(n.map((x) => x / sizes[0]), corner);
    const draw = () => {
      svg.replaceChildren();
      const [n, p, q] = sizes, now = way.at(-1);
      poly(svg, [[n, 0, 0], [n - p, p, 0], [n - p - q, p, q], [n - q, 0, q]].map(at), "room");
      for (let i = 0; i <= n; i++) for (const k of [0, 1, 2]) {
        const a = [0, 0, 0], b = [0, 0, 0];
        a[k] = b[k] = i;
        a[(k + 1) % 3] = b[(k + 2) % 3] = n - i;
        seg(svg, at(a), at(b), "mesh");
      }
      for (let i = 1; i < way.length; i++) seg(svg, at(way[i - 1]), at(way[i]), "path");
      way.forEach((s) => dot(svg, at(s), 5, "ink"));
      dot(svg, at(now), 12, "here");
      [[320, 30], [596, 545], [44, 545]].forEach((p, i) => word(svg, p, `jug ${sizes[i]}`));
      const good = now.includes(n / 2), count = way.length - 1;
      say(says, `In the jugs: $${now[0]}$, $${now[1]}$, $${now[2]}$ litres. ${count === 1 ? "$1$ pouring" : `$${count}$ pourings`}. ${good && n === 8 ? "There are four litres." : good ? `There are $${n / 2}$ litres, one half.` : ""}`);
    };
    const go = (i, k) => () => {
      const next = X.pour(way.at(-1), sizes, i, k);
      if (String(next) !== String(way.at(-1))) way = [...way, next];
      draw();
    };
    let row;
    const keys = () => {
      const [a, b, c] = sizes, fresh = buttons([[a, b, 0, 1], [a, c, 0, 2], [b, c, 1, 2], [b, a, 1, 0], [c, a, 2, 0], [c, b, 2, 1]].map(([x, y, i, k]) => [`${x} into ${y}`, go(i, k)]));
      row?.replaceWith(fresh);
      row = fresh;
    };
    const start = () => ((way = [[sizes[0], 0, 0]]), draw());
    keys();
    box.append(says, row, choice([["8,5,3", "Jugs 8, 5, 3"], ["10,7,3", "Jugs 10, 7, 3"], ["10,6,4", "Jugs 10, 6, 4"]], "8,5,3", (v) => ((sizes = v.split(",").map(Number)), keys(), start())), buttons([["Begin again", start]]));
    draw();
  },

  cube(box) {
    const w = 640, h = 520, svg = used(box, `0 0 ${w} ${h}`, "Three segments from a point, completed to twelve lines"), says = line(), random = X.dice(7), O = [290, 300];
    let arms = [[-120, 60], [175, 15], [-25, -190]];
    const under = group(svg), to = (v) => X.sum([1, 1], [O, v]), ends = (a) => [0, 1, 2, 3, 4, 5, 6, 7].map((m) => X.sum([1, m & 1, (m >> 1) & 1, (m >> 2) & 1], [O, ...a]));
    const good = (a) => ends(a).every((p) => within(p, w, h, 12)) && X.cube(a).edge > 12;
    const pins = arms.map((_, i) => {
      const g = grip(svg, { label: () => `The end ${"ABC"[i]}`, cls: "corner", step: 4, at: () => to(arms[i]), to: (p) => {
        const next = arms.map((a, k) => (k === i ? X.sum([1, -1], [p, O]) : a));
        if (good(next)) (arms = next), draw();
      } });
      word(g, [0, -20], "ABC"[i]);
      return g;
    });
    const draw = () => {
      under.replaceChildren();
      const p = ends(arms);
      for (let m = 0; m < 8; m++) for (const b of [1, 2, 4]) if (!(m & b)) seg(under, p[m], p[m | b], m ? "edge" : "edge edge--three");
      dot(under, O, 6, "ink");
      word(under, [O[0] + 20, O[1] + 24], "O");
      pins.forEach((g) => g.draw());
      const { edge, slant, square } = X.cube(arms), s = square.map((x, i) => (((i ? -1 : 1) * x) / 1e4).toFixed(1)), im = Number(s[1]);
      say(says, `This is the shadow of a cube with the edge $${edge.toFixed(0)}$, in light that falls ${slant < 3 ? "almost upright" : `$${slant.toFixed(0)}^\\circ$ away from upright`}. In units of $100$, $a^2 + b^2 + c^2 = ${(Number(s[0]) + 0).toFixed(1)} ${im < 0 ? "-" : "+"} ${Math.abs(im).toFixed(1)}\\,i$.`);
    };
    const show = () => {
      let a;
      do a = X.upright(random, 190); while (!good(a) || Math.min(...a.map((x) => Math.hypot(...x))) < 60);
      arms = a;
      draw();
    };
    box.append(says, buttons([["A cube in upright light", show]]));
    draw();
  },

  drift(box) {
    const W = 640, svg = used(box, `0 0 ${W} 150`, "The order of the weighings"), says = line(), truth = 3, days = [["Monday", 2], ["Tuesday", -3], ["Wednesday", 5]];
    let order = "ABAB";
    const draw = (focus) => {
      svg.replaceChildren();
      const n = order.length, size = 62, gap = 12, left = (W - n * size - (n - 1) * gap) / 2;
      [...order].forEach((c, i) => {
        const x = left + i * (size + gap), g = group(svg, { class: `slot slot--${c}`, "data-at": i });
        S("rect", { x, y: 30, width: size, height: size, rx: 8 }, g);
        word(g, [x + size / 2, 71], c, "letter");
        word(g, [x + size / 2, 125], String(i + 1), "tag mid small");
        press(g, `Weighing ${i + 1}: stone ${c}. Press to change`, () => ((order = order.slice(0, i) + (c === "A" ? "B" : "A") + order.slice(i + 1)), draw(i)));
      });
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`).focus();
      if (!order.includes("A") || !order.includes("B")) return say(says, "Both stones must be weighed.");
      const all = days.map(([name, d]) => [name, X.weigh(order, truth, d)]), same = all.every(([, r]) => Math.abs(r - all[0][1]) < 1e-9);
      say(says, `${all.map(([name, r]) => `${name}: $${Number(r.toFixed(2))}$`).join(". ")}. ${same ? "All three days agree: $A$ is heavier by $3$." : "The days do not agree."}`);
    };
    box.append(says, choice([["ABAB", "Four weighings"], ["ABABAB", "Six"], ["ABABABAB", "Eight"]], "ABAB", (v) => ((order = v), draw())));
    draw();
  },

  own(box) {
    const w = 640, h = 520, svg = used(box, `0 0 ${w} ${h}`, "A figure with five corners, its centre and its own circle"), says = line();
    let at = [[150, 330], [205, 180], [380, 130]], k = 1;
    const under = group(svg), fits = (a) => X.ring(a, 1).corners.concat(X.ring(a, 2).corners).every((p) => within(p, w, h)) && Math.abs(X.area(...a)) > 2500;
    const pins = at.map((_, i) => {
      const g = grip(svg, { label: () => `Corner ${i + 1}`, cls: "corner", step: 8, at: () => at[i], to: (p) => {
        const next = at.map((x, m) => (m === i ? p : x));
        if (fits(next)) (at = next), draw();
      } });
      word(g, [0, -20], String(i + 1));
      return g;
    });
    const draw = () => {
      under.replaceChildren();
      const r = X.ring(at, k);
      oval(under, r, "ruler");
      poly(under, r.corners, "five");
      r.corners.slice(3).forEach((p, i) => (dot(under, p, 7, "ink"), word(under, [p[0], p[1] - 16], String(i + 4))));
      dot(under, r.c, 7, "here");
      pins.forEach((g) => g.draw());
      say(says, k === 1 ? "Three corners are yours. The other two, the centre and the circle of the figure's own ruler follow." : "The same three corners, and now the order of the star. Again all the rest follows.");
    };
    box.append(says, choice([[1, "Pentagon"], [2, "Star"]], k, (v) => ((k = v), draw())));
    draw();
  },

  clock(box) {
    const svg = used(box, "0 0 460 400", "A plane with nine points"), says = line();
    let t = [];
    const at = ([x, y]) => [80 + 150 * x, 340 - 135 * y];
    const draw = (focus) => {
      svg.replaceChildren();
      const good = t.length === 3 && !X.inLine(...t), lines = good ? X.medians(t) : [];
      X.all.forEach((p, i) => {
        const c = t.findIndex((q) => X.equal(p, q)), m = lines.findIndex((l) => l.some((q) => X.equal(p, q))), middle = lines.findIndex((l) => X.equal(l[1], p));
        const g = group(svg, { class: `place ${m < 0 ? "" : `of-${m}`} ${c < 0 ? "" : "is-corner"}`, "data-at": i });
        dot(g, at(p), 42, "disc");
        word(g, [at(p)[0], at(p)[1] + 9], c >= 0 ? "ABC"[c] : middle >= 0 ? `M${"₁₂₃"[middle]}` : "", "letter");
        press(g, `The point ${p.join(", ")}`, () => ((t = t.length === 3 ? [p] : c >= 0 ? t.filter((_, j) => j !== c) : [...t, p]), draw(i)));
      });
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`).focus();
      say(says, t.length < 3 ? "Press three points." : good ? "Each colour is one median: a corner, the middle of the opposite side, and one more point. They do not meet, and together they are the whole plane." : "These three lie on one line. Take others.");
    };
    box.append(says);
    draw();
  },
};
