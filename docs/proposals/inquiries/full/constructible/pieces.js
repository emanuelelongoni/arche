// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, num, group } from "../draw.js";
import * as X from "./math.js";

const list = (pts) => pts.map((p) => p.join()).join(" ");
const short = (x, d = 2) => num(x, d).replace(/(\.\d*?)0+$/, "$1").replace(/\.$/, "").replace(/^−0$/, "0");
const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const stroke = (to, a, b, cls) => S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: cls }, to);
const dot = (to, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, to);
const label = (to, [x, y], text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
/** A plane with the unit u and the origin at (ox, oy). */
const plane = (ox, oy, u) => ([x, y]) => [ox + u * x, oy - u * y];
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
/** The whole line through a and b, as far as the picture goes. */
const whole = (a, b) => {
  const d = X.add(b, a, -1), n = 1400 / Math.hypot(...d);
  return [X.add(a, d, -n), X.add(a, d, n)];
};

export const pieces = {
  ruler(box) {
    const W = 640, H = 440, A = [110, 370], B = [530, 370], M = [320, 370], C = [250, 70], MOST = 14;
    const gifts = [[2, 1, 3], [1, 2, 2], [1, 1, 4], [3, 1, 1]];
    let marks, lines, held, given, parallel = false, past;
    const svg = used(box, `0 0 ${W} ${H}`, "Two marks A and B, and what you draw with the ruler");
    const under = group(svg), over = group(svg), says = line();
    const inside = ([x, y]) => x > 8 && x < W - 8 && y > 8 && y < H - 8;
    const mark = (p) => inside(p) && !marks.some((q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-6) && marks.push(p);
    const rule = (a, b) => {
      const on = (p, [c, d]) => Math.abs((d[0] - c[0]) * (p[1] - c[1]) - (d[1] - c[1]) * (p[0] - c[0])) < 1e-6 * Math.hypot(d[0] - c[0], d[1] - c[1]);
      if (lines.some((l) => on(a, l) && on(b, l))) return false;
      for (const [c, d] of lines) {
        const p = X.cross(a, b, c, d);
        if (p) mark(p);
      }
      lines.push([a, b]);
      return true;
    };
    const keep = () => past.push([[...marks], [...lines], given]);
    const begin = () => {
      marks = [A, B, C];
      lines = [];
      held = null;
      given = 0;
      past = [];
      rule(A, B);
      if (parallel) lines.push([[0, 210], [W, 210]]);
      draw("Press two marks to join them.");
    };
    const pick = (p) => {
      if (!held) return (held = p), draw("Now press a second mark.");
      if (held === p) return (held = null), draw("Press two marks to join them.");
      if (lines.length > MOST) return (held = null), draw("The sheet is full. Take something back, or begin again.");
      const before = marks.length;
      keep();
      const fresh = rule(held, p);
      if (!fresh) past.pop();
      held = null;
      const off = Math.min(...marks.filter((q) => q !== A && q !== B && Math.abs(q[1] - 370) < 1e-6).map((q) => Math.abs(q[0] - 320)));
      draw(!fresh ? "This line is there already." : off < 1e-6 ? "This is the middle, exactly." : `${marks.length - before || "No"} new ${marks.length - before === 1 ? "mark" : "marks"}. ${off < Infinity ? `If $AB$ is $10$ cm long, the nearest mark on it misses the middle by $${short((off / 420) * 100, 2)}$ mm.` : "There is no mark on $AB$ between the ends yet."}`);
    };
    const draw = (text) => {
      under.replaceChildren();
      over.replaceChildren();
      lines.forEach((l, i) => stroke(under, ...whole(...l), i && !(parallel && i === 1) ? "ruled" : "ruled ruled--given"));
      dot(under, M, 15, `goal${marks.some((q) => Math.hypot(q[0] - M[0], q[1] - M[1]) < 1e-6) ? " goal--met" : ""}`);
      marks.forEach((p, i) => {
        const g = group(over);
        dot(g, p, 7, `mark${p === held ? " mark--held" : ""}`);
        press(g, i < 3 ? `Mark ${"ABP"[i]}` : `Mark ${i + 1}`, () => pick(p));
      });
      label(over, [A[0] - 4, 404], "A");
      label(over, [B[0] + 4, 404], "B");
      label(over, [C[0] - 24, 66], "P");
      says.innerHTML = inline(text);
      row.children[0].disabled = given === gifts.length;
      row.children[1].disabled = !past.length;
    };
    // A finger need not meet the mark exactly.
    svg.addEventListener("click", (e) => {
      if (e.target.closest(".press")) return;
      const at = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse());
      const near = marks.map((q) => [Math.hypot(q[0] - at.x, q[1] - at.y), q]).sort((a, b) => a[0] - b[0])[0];
      if (near[0] < 36) pick(near[1]);
    });
    const row = buttons([
      ["Give me another point", () => (keep(), mark(X.balance(A, B, C, gifts[given++])), draw("Somebody has put down a point for you."))],
      ["Take back", () => (([marks, lines, given] = past.pop()), (held = null), draw("Press two marks to join them."))],
      ["Begin again", () => begin()],
    ]);
    box.append(says, row, choice([[false, "Without a parallel"], [true, "With a parallel"]], false, (v) => ((parallel = v), begin())));
    begin();
  },

  circle(box) {
    const U = 56, px = plane(170, 420, U);
    let at = [1, 3];
    const svg = used(box, "0 0 640 700", "A circle whose diameter goes from (0, 1) to a point that can be pulled");
    const paper = group(svg), moving = group(svg), says = line();
    for (let x = -3; x <= 8; x++) stroke(paper, [px([x, 0])[0], 0], [px([x, 0])[0], 700], "thin");
    for (let y = -5; y <= 7; y++) stroke(paper, [0, px([0, y])[1]], [640, px([0, y])[1]], "thin");
    stroke(paper, px([-4, 0]), px([9, 0]), "level");
    stroke(paper, px([0, -6]), px([0, 9]), "upright");
    for (let x = -2; x <= 8; x++) if (x) label(paper, X.add(px([x, 0]), [0, 24]), String(x).replace("-", "−"), "small mid");
    const g = grip(svg, {
      label: () => `Your point at ${at.join(", ")}`, cls: "", step: U / 2, at: () => px(at),
      to: ([x, y]) => {
        const q = [Math.round(((x - 170) / U) * 2) / 2, Math.round(((420 - y) / U) * 2) / 2];
        if (q[0] >= -2.5 && q[0] <= 8 && q[1] >= -4.5 && q[1] <= 7) (at = q), draw();
      },
    });
    const draw = () => {
      const [s, p] = at, z = X.carlyle(s, p);
      moving.replaceChildren();
      dot(moving, px([s / 2, (1 + p) / 2]), (Math.hypot(s, 1 - p) / 2) * U, "round");
      stroke(moving, px([0, 1]), px(at), "across");
      dot(moving, px([0, 1]), 8, "mark");
      label(moving, X.add(px([0, 1]), [-38, 6]), "(0, 1)");
      z.forEach((x) => dot(moving, px([x, 0]), 11, "found"));
      g.draw();
      const v = (x) => short(x, 4);
      says.innerHTML = inline(`Your point is $(${v(s)}, ${v(p)})$. ${z.length === 2 ? `The circle meets the axis at $${v(z[0])}$ and at $${v(z[1])}$.` : z.length ? `The circle touches the axis at $${v(z[0])}$.` : "The circle misses the axis."}`);
    };
    box.append(caption("Pull the point, or move it with the arrow keys."), says);
    draw();
  },

  twin(box) {
    const steps = [
      "The circle round $(0, 0)$ through $(1, 0)$.",
      "Draw the circle that has the segment from $(0, 1)$ to $(-1, -1)$ as a diameter. It meets the level axis in two points. Take one of them.",
      "Halve the way from $(0, 0)$ to this point, and draw the upright line there.",
      "The upper crossing of this line with the first circle is the next corner after $(1, 0)$.",
      "Carry the segment between the two corners round the circle, until it closes. There are five corners.",
    ];
    const both = el('<div class="two two--always"></div>'), says = line();
    const sides = [["with $\\sqrt5$", 1], ["with $-\\sqrt5$", 0]].map(([name, which]) => {
      const cell = el(`<div><p class="name">${inline(name)}</p></div>`);
      both.append(cell);
      return [picture(cell, "0 0 400 400", which ? "The drawing with the right crossing" : "The drawing with the left crossing"), which];
    });
    let n = 0;
    const draw = () => {
      for (const [svg, which] of sides) {
        const px = plane(232, 190, 128), z = X.carlyle(-1, -1)[which], c = z / 2, corner = [c, Math.sqrt(1 - c * c)];
        svg.replaceChildren();
        stroke(svg, px([-1.8, 0]), px([1.3, 0]), "level");
        dot(svg, px([0, 0]), 128, "round round--ink");
        if (n > 0) dot(svg, px([-0.5, 0]), (Math.hypot(1, 2) / 2) * 128, "round");
        if (n > 1) stroke(svg, px([c, -1.25]), px([c, 1.25]), "across");
        if (n > 3) S("polygon", { points: list(X.round(corner, 5).map(px)), class: "shape" }, svg);
        dot(svg, px([0, 0]), 5, "mark");
        if (n > 0) dot(svg, px([z, 0]), 11, "found");
        if (n > 2) (n > 3 ? X.round(corner, 5) : [corner, [1, 0]]).forEach((p) => dot(svg, px(p), 9, "corner"));
        else dot(svg, px([1, 0]), 9, "corner");
      }
      says.innerHTML = inline(steps[n]);
      row.children[0].disabled = n === steps.length - 1;
      row.children[1].disabled = n === 0;
    };
    const row = buttons([["Next step", () => (n++, draw())], ["One step back", () => (n--, draw())]]);
    box.append(both, says, row);
    draw();
  },

  alley(box) {
    let w = 1.7;
    const svg = picture(box, "0 0 520 480", "Two ladders that cross in an alley"), says = line(), px = plane(110, 440, 132);
    const draw = () => {
      const { A, B, h } = X.ladders(w), x = (w * h) / B;
      svg.replaceChildren();
      stroke(svg, px([-0.7, 0]), px([3, 0]), "wall");
      stroke(svg, px([0, 0]), px([0, 3.2]), "wall");
      stroke(svg, px([w, 0]), px([w, 3.2]), "wall");
      stroke(svg, px([-0.7, 1]), px([3, 1]), "aim");
      label(svg, px([-0.42, 1.07]), "1 m", "small mid");
      stroke(svg, px([w, 0]), px([0, A]), "ladder");
      stroke(svg, px([0, 0]), px([w, B]), "ladder ladder--two");
      dot(svg, px([x, h]), 10, "found");
      label(svg, px([w / 2, -0.24]), `${num(w, 3)} m`);
      says.innerHTML = inline(`The alley is $${num(w, 3)}$ m wide, and the ladders cross at the height $${num(h, 3)}$ m.`);
    };
    const s = slider("Width", 0.4, 1.95, 0.001, w, (v) => ((w = v), draw()));
    const by = (d) => () => ((w = Math.min(1.95, Math.max(0.4, w + d))), (s.querySelector("input").value = w), draw());
    box.append(says, s, buttons([["A little narrower", by(-0.001)], ["A little wider", by(0.001)]]));
    draw();
  },

  pairs(box) {
    const equations = [["X^4 - 2X^3 - 5X^2 + 10X - 5", [-2, -5, 10, -5]], ["X^4 - 2X^3 - 7X^2 + 18X - 9", [-2, -7, 18, -9]], ["X^4 - 2X^2 - 1", [0, -2, 0, -1]], ["X^4 - 10X^2 + 1", [0, -10, 0, 1]]];
    let e = 0, way = 0;
    const svg = picture(box, "0 0 640 330", "The four solutions as points of the plane, joined in pairs"), says = line(), px = plane(330, 165, 84);
    const v = ([x, y]) => (Math.abs(y) < 1e-8 ? short(x, 4) : `${Math.abs(x) < 1e-8 ? "" : short(x, 4)} ${y < 0 ? "-" : Math.abs(x) < 1e-8 ? "" : "+"} ${short(Math.abs(y), 4)}\\,i`);
    const draw = () => {
      const z = X.zeros(equations[e][1]);
      svg.replaceChildren();
      stroke(svg, [0, 165], [640, 165], "level");
      stroke(svg, px([0, -3]), px([0, 3]), "upright");
      for (let x = -3; x < 4; x++) stroke(svg, px([x, -0.06]), px([x, 0.06]), "level"), x && label(svg, X.add(px([x, 0]), [0, 26]), String(x).replace("-", "−"), "small mid");
      X.ways[way].forEach(([i, j], k) => {
        const [a, b] = [px(z[i]), px(z[j])], up = k ? 1 : -1, d = Math.hypot(b[0] - a[0], b[1] - a[1]);
        S("path", { d: `M${a} Q${[(a[0] + b[0]) / 2 + ((b[1] - a[1]) / d) * 60 * up, (a[1] + b[1]) / 2 - ((b[0] - a[0]) / d) * -90 * up]} ${b}`, class: `pair pair--${k}` }, svg);
      });
      z.forEach((x) => dot(svg, px(x), 10, "corner"));
      const t = X.theta(z, X.ways[way]), whole = Math.abs(t[1]) < 1e-8 && Math.abs(t[0] - Math.round(t[0])) < 1e-8;
      says.innerHTML = inline(`The solutions are $${z.map(v).join(",\\ ")}$. In this way $\\theta = ${v(t)}$${whole ? ", a whole number." : "."}`);
    };
    const pick = el('<label class="pick"><span>Equation</span><select></select></label>'), menu = pick.querySelector("select");
    const plain = (t) => t.replace(/\^4/g, "⁴").replace(/\^3/g, "³").replace(/\^2/g, "²").replace(/-/g, "−");
    equations.forEach(([t], i) => menu.append(el(`<option value="${i}">${plain(t)} = 0</option>`)));
    menu.addEventListener("change", () => ((e = +menu.value), draw()));
    box.append(pick, says, choice([[0, "First way"], [1, "Second way"], [2, "Third way"]], 0, (k) => ((way = k), draw())));
    draw();
  },

  halves(box) {
    let p = 17, m = 16;
    const svg = picture(box, "0 0 480 480", "The corners of a polygon on a circle, coloured by groups"), says = line(), px = plane(240, 240, 185);
    const table = el('<p class="sums"></p>');
    const draw = () => {
      const all = X.groups(p, m), colour = (i) => (all.length <= 4 ? `g${i}` : "g4"), at = (k, r = 1) => px([r * Math.cos((2 * Math.PI * k) / p), r * Math.sin((2 * Math.PI * k) / p)]);
      svg.replaceChildren();
      dot(svg, px([0, 0]), 185, "round round--ink");
      const way = all[0];
      if (way.length > 1) S("polygon", { points: list(way.map((k) => at(k))), class: "way" }, svg);
      for (let k = 0; k < p; k++) {
        const i = all.findIndex((g) => g.includes(k));
        dot(svg, at(k), 13, `bead ${k ? colour(i) : "bead--one"}`);
        label(svg, X.add(at(k, 1.17), [0, 6]), String(k), "small mid");
      }
      says.innerHTML = inline(`Multiplying by $${m}$ leads from $1$ to ${way.length > 1 ? `$${way.slice(1).join(", ")}$ and back` : "$1$"}. ${all.length === 1 ? "All corners except $0$ are in one group." : `There are $${all.length}$ groups of $${way.length}$.`}`);
      table.innerHTML = all.map((g, i) => `<span><i class="${colour(i)}"></i>${num(X.sum(p, g), 4)}</span>`).join("");
    };
    const times = choice([2, 3, 4, 5, 6].map((k) => [k, `times ${k}`]).concat([[16, "times 16"]]), 16, (k) => ((m = k), draw()));
    const corners = choice([[7, "7 corners"], [13, "13 corners"], [17, "17 corners"]], 17, (k) => {
      p = k;
      times.lastElementChild.disabled = k !== 17;
      if (m === 16 && k !== 17) (m = 2), times.set(2, true);
      draw();
    });
    box.append(corners, times, says, table);
    draw();
  },

  choices(box) {
    const pick = [1, 1, 1], names = ["First circle", "Second circle", "Third circle"];
    const both = el('<div class="two two--choices"><div></div><div></div></div>'), says = line();
    const axis = picture(both.children[0], "0 0 460 400", "Three circles that meet the level axis"), star = picture(both.children[1], "0 0 400 400", "The figure with 17 corners that belongs to the choices");
    const draw = () => {
      const { A, C, D, t, star: k } = X.seventeen(pick), px = plane(262, 150, 58);
      axis.replaceChildren();
      stroke(axis, px([-4.4, 0]), px([3.3, 0]), "level");
      [[-1, -4, A], [A, -1, C], [C, D, t]].forEach(([s, p, x], i) => {
        dot(axis, px([s / 2, (1 + p) / 2]), (Math.hypot(s, 1 - p) / 2) * 58, `round round--${i}`);
        X.carlyle(s, p).forEach((y) => dot(axis, px([y, 0]), 6, y === x ? `taken taken--${i}` : "left"));
      });
      dot(axis, px([0, 1]), 5, "mark");
      star.replaceChildren();
      const at = (j) => [200 + 175 * Math.cos((2 * Math.PI * j) / 17), 200 - 175 * Math.sin((2 * Math.PI * j) / 17)];
      dot(star, [200, 200], 175, "round round--thin");
      S("polygon", { points: list(Array.from({ length: 17 }, (_, i) => at(i * k))), class: "shape" }, star);
      for (let j = 0; j < 17; j++) dot(star, at(j), 5, "corner");
      says.innerHTML = inline(`$A = ${num(A, 4)}$, $C = ${num(C, 4)}$, $D = ${num(D, 4)}$, and the third circle gives $${num(t, 4)}$. ${k === 1 ? "This is the polygon." : `Each corner is joined to the one $${k}$ places further.`}`);
    };
    const rows = el('<div class="threes"></div>');
    names.forEach((name, i) => {
      const r = el(`<div><p class="name"><i class="key key--${i}"></i>${name}</p></div>`);
      r.append(choice([[0, "left"], [1, "right"]], 1, (v) => ((pick[i] = v), draw())));
      rows.append(r);
    });
    box.append(both, says, rows);
    draw();
  },

  fold(box) {
    const U = 62, px = plane(320, 230, U), P = [1, 1], Q = [-1, -2];
    let t = 0.3;
    const svg = used(box, "0 0 640 520", "Squared paper with two points, two lines and a crease");
    const paper = group(svg), moving = group(svg), says = line(), kept = el('<p class="quiet kept"></p>'), found = new Set();
    for (let x = -5; x <= 5; x++) stroke(paper, px([x, -6]), px([x, 5]), "thin");
    for (let y = -4; y <= 3; y++) stroke(paper, px([-6, y]), px([6, y]), "thin");
    stroke(paper, px([-6, -1]), px([6, -1]), "target");
    stroke(paper, px([1, -6]), px([1, 5]), "target target--two");
    const right = [1.2469796037, -0.4450418679, -1.8019377358];
    const g = grip(svg, { label: () => `The place P' on the lower line, at ${num(1 + 2 * t, 2)}`, cls: "", step: U / 20, at: () => px([1 + 2 * t, -1]), to: ([x]) => set(((x - 320) / U - 1) / 2) });
    const set = (v) => {
      t = Math.min(1.9, Math.max(-2.9, v));
      const near = right.find((r) => Math.abs(r - t) < 0.013);
      if (near) (t = near), found.add(near);
      draw();
    };
    const draw = () => {
      const q = X.fold(1, t, Q), hit = right.includes(t);
      moving.replaceChildren();
      const far = (x) => px([x, t * (x - 1 - t)]);
      stroke(moving, far(-9), far(9), "crease");
      stroke(moving, px(P), px([1 + 2 * t, -1]), "carry");
      stroke(moving, px(Q), px(q), "carry carry--two");
      for (const [p, name, side] of [[P, "P", 1], [Q, "Q", -1]]) dot(moving, px(p), 9, "corner"), label(moving, X.add(px(p), [side * 22, -10]), name);
      dot(moving, px(q), 11, hit ? "found" : "lands");
      label(moving, X.add(px(q), [-24, 26]), "Q′");
      g.draw();
      says.innerHTML = inline(hit ? `Both points lie on their lines. The slope of the crease is $${num(t, 5)}$.` : `The slope of the crease is $${num(t, 3)}$. $Q'$ is $${num(Math.abs(q[0] - 1), 2)}$ to the ${q[0] < 1 ? "left" : "right"} of its line.`);
      kept.innerHTML = found.size ? inline(`Found: ${[...found].sort((a, b) => b - a).map((r) => `$${num(r, 5)} = 2\\cos ${["\\frac{360°}7", "\\frac{2\\cdot360°}7", "\\frac{3\\cdot360°}7"][right.indexOf(r)]}$`).join(", ")}`) : "Found so far: none of the three.";
    };
    box.append(caption("Pull $P'$ along the lower line, or move it with the arrow keys."), says, kept, buttons([["A little to the left", () => set(t - 0.02)], ["A little to the right", () => set(t + 0.02)]]));
    draw();
  },

  stick(box) {
    let u = -1, v = 1;
    const both = el('<div class="two two--always"></div>'), says = line();
    const sides = [1, -1].map((e) => {
      const cell = el(`<div><p class="name">${inline(e > 0 ? "with $\\sqrt2$" : "with $-\\sqrt2$")}</p></div>`);
      both.append(cell);
      return [picture(cell, "0 0 400 260", "A circle and an upright line"), e];
    });
    const draw = () => {
      const seen = sides.map(([svg, e]) => {
        const x = u + e * v * Math.SQRT2, px = plane(200, 130, 72), h = X.height(x), out = Math.abs(x) > 2.7;
        svg.replaceChildren();
        stroke(svg, px([-2.7, 0]), px([2.7, 0]), "level");
        dot(svg, px([0, 0]), 72, "round round--ink");
        if (!out) stroke(svg, px([x, -1.8]), px([x, 1.8]), "across");
        else label(svg, [x > 0 ? 345 : 55, 30], x > 0 ? "far right" : "far left", "small mid");
        if (h !== null) [h, -h].forEach((y) => dot(svg, px([x, y]), 10, "found"));
        return [x, h];
      });
      const name = v ? `${u || ""}${v < 0 ? "-" : u ? "+" : ""}${Math.abs(v) === 1 ? "" : Math.abs(v)}\\sqrt2` : `${u}`;
      const [a, b] = seen.map(([, h]) => h !== null);
      says.innerHTML = inline(`The line stands at $${name}${v ? ` = ${num(seen[0][0], 3)}` : ""}$, and its twin at $${num(seen[1][0], 3)}$. ${a && b ? "Both meet the circle." : a ? "Only the left one meets the circle. The stick cannot find this crossing." : b ? "Only the right one meets the circle." : "Both miss the circle."}`);
      [u > -3, u < 3, v > -3, v < 3].forEach((ok, i) => (row.children[i].disabled = !ok));
    };
    const row = buttons([["$1$ to the left", () => (u--, draw())], ["$1$ to the right", () => (u++, draw())], ["$\\sqrt2$ to the left", () => (v--, draw())], ["$\\sqrt2$ to the right", () => (v++, draw())]]);
    u = 0;
    v = 0;
    box.append(both, says, row);
    draw();
  },
};
