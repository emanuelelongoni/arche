// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, grip, group, focused } from "../draw.js";
import * as X from "./math.js";

const show = (x, d = 2) => (Math.abs(x) < 0.5 * 10 ** -d ? 0 : x).toFixed(d).replace("-", "−");
const deg = (x) => (x * 180) / Math.PI;
/** Draws again and gives the focus back to the thing with the same mark. */
const keep = (box, draw) => {
  const at = focused(box)?.dataset?.k;
  draw();
  if (at !== undefined) box.querySelector(`[data-k="${at}"]`)?.focus({ preventScroll: true });
};
const arrow = (svg, cls) => {
  const g = group(svg, { class: cls }), l = S("line", {}, g), h = S("path", {}, g);
  return (a, b) => {
    const d = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], e = [b[0] - 15 * u[0], b[1] - 15 * u[1]];
    for (const [n, v] of [["x1", a[0]], ["y1", a[1]], ["x2", e[0]], ["y2", e[1]]]) l.setAttribute(n, v);
    h.setAttribute("d", `M${b[0]} ${b[1]}L${e[0] - u[1] * 8} ${e[1] + u[0] * 8}L${e[0] + u[1] * 8} ${e[1] - u[0] * 8}Z`);
  };
};
/** An ellipse with its two axes; the tilt is given with the y-axis upwards. */
const ellipse = (svg, [x, y], [a, b], tilt) => {
  const g = group(svg, { class: "sv-ellipse", transform: `translate(${x} ${y}) rotate(${-deg(tilt)})` });
  S("ellipse", { rx: Math.max(a, 1.5), ry: Math.max(b, 1.5) }, g);
  S("path", { d: `M${-a} 0H${a}M0 ${-b}V${b}` }, g);
};

export const pieces = {
  arm(box) {
    let beta = 125;
    const svg = picture(box, "0 0 700 450", "An arm with a shoulder, an elbow and a hand, and the velocities of the hand"), says = line(), k = 128, O = [190, 400];
    const on = ([x, y]) => [O[0] + k * x, O[1] - k * y];
    const draw = () => {
      const a = X.arm(X.rad(beta)), [e, h] = [on(a.elbow), on(a.hand)];
      svg.replaceChildren();
      ellipse(svg, h, a.s.map((s) => 68 * s), a.tilt);
      S("path", { d: `M${O}L${e}L${h}`, class: "sv-arm" }, svg);
      S("circle", { cx: O[0], cy: O[1], r: 15, class: "sv-joint" }, svg), S("circle", { cx: e[0], cy: e[1], r: 15, class: "sv-joint" }, svg), S("circle", { cx: h[0], cy: h[1], r: 9, class: "sv-hand" }, svg);
      const same = a.s[0] - a.s[1] < 0.03;
      says.textContent = `Angle at the elbow: ${beta}°. The hand reaches the speed ${show(a.s[0])} in its quickest direction and ${show(a.s[1])} in its slowest.${same ? " It is equally quick in all directions." : a.s[1] < 0.005 ? " There is a direction in which it cannot move." : ""}`;
    };
    box.append(says, slider("Angle at the elbow", 0, 180, 1, beta, (v) => ((beta = v), draw())));
    draw();
  },

  wheels(box) {
    let p = 4, q = 1, b = 0, t = 0.7;
    const svg = picture(box, "0 0 700 460", "Two arms that turn against each other, and the line that the pen draws"), says = line(), k = 34, O = [350, 230];
    const on = ([x, y]) => [O[0] + k * x, O[1] - k * y];
    const draw = () => {
      svg.replaceChildren();
      const g = X.goal;
      S("ellipse", { rx: k * g.half[0], ry: k * g.half[1], transform: `translate(${O}) rotate(${-deg(g.tilt)})`, class: "sv-goal" }, svg);
      const path = Array.from({ length: 181 }, (_, i) => on(X.pen(p, q, b, (i * Math.PI) / 90)).map((x) => x.toFixed(1)));
      S("path", { d: `M${path.join("L")}Z`, class: "sv-drawn" }, svg);
      const m = on([p * Math.cos(t), p * Math.sin(t)]), e = on(X.pen(p, q, b, t));
      S("circle", { cx: O[0], cy: O[1], r: k * p, class: "sv-rim" }, svg), S("circle", { cx: m[0], cy: m[1], r: k * q, class: "sv-rim" }, svg);
      S("path", { d: `M${O}L${m}`, class: "sv-one" }, svg), S("path", { d: `M${m}L${e}`, class: "sv-two" }, svg);
      S("circle", { cx: e[0], cy: e[1], r: 9, class: "sv-hand" }, svg);
      says.textContent = X.hit(p, q, b) ? "The pen draws exactly the dotted figure." : `The first arm has the length ${show(p, 1)}, the second one ${show(q, 1)}. The pen is not yet on the dotted figure all the time.`;
    };
    box.append(says, slider("First arm", 0, 5, 0.1, p, (v) => ((p = v), draw())), slider("Second arm", 0, 5, 0.1, q, (v) => ((q = v), draw())), slider("Where the second arm begins", 0, 180, 5, 0, (v) => ((b = X.rad(v)), draw())), slider("Turn", 0, 360, 2, 40, (v) => ((t = X.rad(v)), draw())));
    draw();
  },

  towers(box) {
    let ship = [560, 200], n = 2, best = [9, 9];
    const svg = picture(box, "0 0 700 450", "Towers on the coast and a ship"), says = line(), fig = group(svg);
    S("rect", { x: 0, y: 0, width: 700, height: 450, class: "sv-sea" }, fig);
    const under = group(svg);
    const boat = grip(svg, { label: () => "The ship", cls: "sv-ship", step: 8, at: () => ship, to: ([x, y]) => ((ship = [Math.max(20, Math.min(680, x)), Math.max(20, Math.min(430, y))]), draw()) });
    const draw = () => {
      const e = X.errors(ship, n), big = 1 / Math.max(e.s[1], 1e-3), small = 1 / e.s[0];
      under.replaceChildren();
      X.towers.slice(0, n).forEach(([x, y]) => {
        S("line", { x1: x, y1: y, x2: ship[0], y2: ship[1], class: "sv-sight" }, under);
        S("path", { d: `M${x - 11} ${y + 20}L${x - 7} ${y - 20}H${x + 7}L${x + 11} ${y + 20}Z`, class: "sv-tower" }, under);
      });
      // The long axis of the error is perpendicular to the direction that is measured best. The picture has y downwards.
      ellipse(under, ship, [Math.min(big, 30) * 38, small * 38], -(e.tilt + Math.PI / 2));
      boat.draw();
      best[n - 2] = Math.min(best[n - 2], big);
      says.textContent = `${big > 20 ? "The largest error is more than twenty times the error of the measurement." : `The largest error is ${show(big)} times the error of the measurement.`} Your best place with ${n === 2 ? "two" : "three"} towers so far: ${show(best[n - 2])}.`;
    };
    box.append(says, choice([[2, "Two towers"], [3, "Three towers"]], 2, (v) => ((n = v), draw())));
    draw();
  },

  match(box) {
    let turn = 0, over = false, best = 99;
    const svg = picture(box, "0 0 520 460", "Two copies of a constellation of five points"), says = line(), k = 66, on = ([x, y]) => [260 + k * x, 230 - k * y];
    const draw = () => {
      svg.replaceChildren();
      const a = X.laid(X.rad(turn), over).map(on), b = X.second.map(on), m = X.misfit(X.rad(turn), over);
      best = Math.min(best, m);
      a.forEach((p, i) => S("line", { x1: p[0], y1: p[1], x2: b[i][0], y2: b[i][1], class: "sv-gap" }, svg));
      S("path", { d: `M${b.join("L")}`, class: "sv-fixed" }, svg), S("path", { d: `M${a.join("L")}`, class: "sv-moved" }, svg);
      [[b, "sv-star"], [a, "sv-star sv-mine"]].forEach(([l, cls]) => l.forEach(([x, y], i) => {
        const g = group(svg, { class: cls });
        S("circle", { cx: x, cy: y, r: 16 }, g);
        S("text", { x, y: y + 7 }, g).textContent = i + 1;
      }));
      says.textContent = `The sum of the squares of the distances is ${show(m)}. The smallest one so far: ${show(best)}.`;
    };
    const s = slider("Turn", -180, 180, 1, 0, (v) => ((turn = v), draw()));
    box.append(says, s, buttons([["Turn the sheet over", () => ((over = !over), draw())]]));
    draw();
  },

  pond(box) {
    let c = 1;
    const svg = picture(box, "0 0 700 380", "The algae and the fertiliser on forty days"), says = line(), y = (v) => 330 - 21 * v;
    const draw = () => {
      const l = X.pond(c, 40), top = l.reduce((m, [x], i) => (x > l[m][0] ? i : m), 0);
      svg.replaceChildren();
      for (const v of [0, 5, 10]) S("line", { x1: 50, x2: 690, y1: y(v), y2: y(v), class: v === 10 ? "sv-ten" : "sv-grid" }, svg), (S("text", { x: 26, y: y(v) + 8 }, svg).textContent = v);
      l.forEach(([x, f], i) => {
        S("rect", { x: 53 + i * 15.5, y: y(x), width: 9, height: 330 - y(x), class: "sv-algae" }, svg);
        S("rect", { x: 62 + i * 15.5, y: y(f), width: 4, height: 330 - y(f), class: "sv-food" }, svg);
      });
      for (const d of [0, 10, 20, 30, 40]) S("text", { x: 59 + d * 15.5, y: 366 }, svg).textContent = d;
      says.textContent = c === 0 ? "No algae grow." : `There are most algae on day ${top}: ${show(l[top][0])} grams. On day 40 there are ${show(l[40][0])} grams.`;
    };
    box.append(says, slider("Algae per gram, $c$", 0, 5, 0.1, c, (v) => ((c = v), draw())));
    draw();
  },

  corner(box) {
    const rows = new Set([0, 1, 2]), cols = new Set([0, 1, 2]);
    let best = 0;
    const svg = picture(box, "0 0 520 520", "A table with eight rows and eight columns of plus and minus"), says = line(), k = 54, at = (i) => 78 + i * k;
    const flip = (set, i) => (set.has(i) ? set.delete(i) : set.add(i), keep(box, draw));
    const draw = () => {
      const sum = X.part([...rows], [...cols]);
      best = Math.max(best, Math.abs(sum));
      svg.replaceChildren();
      X.signs.forEach((r, i) => r.forEach((v, j) => {
        const g = group(svg, { class: `sv-cell${rows.has(i) && cols.has(j) ? (v > 0 ? " sv-plus" : " sv-minus") : ""}` });
        S("rect", { x: at(j), y: at(i), width: k, height: k }, g);
        S("text", { x: at(j) + k / 2, y: at(i) + k / 2 + 8 }, g).textContent = v > 0 ? "+" : "−";
      }));
      for (let i = 0; i < X.N; i++) for (const [set, name, x, y] of [[rows, "Row", 40, at(i) + k / 2], [cols, "Column", at(i) + k / 2, 40]]) {
        const g = group(svg, { class: `sv-mark${set.has(i) ? " sv-on" : ""}`, "data-k": `${name}${i}` });
        S("circle", { cx: x, cy: y, r: 19 }, g);
        press(g, `${name} ${i + 1}, ${set.has(i) ? "chosen" : "not chosen"}`, () => flip(set, i));
      }
      says.textContent = `${rows.size} rows and ${cols.size} columns are chosen. The sum in this part is ${show(sum, 0)}. The farthest from zero so far: ${best}.`;
    };
    box.append(says);
    draw();
  },

  arrows(box) {
    let a = [0.5, 0.5, 0.5, 0.5].map((x, i) => x + 0.12 * i), best = 0;
    const svg = picture(box, "0 0 700 440", "Four arrows of length one, and the four products"), says = line(), r = 180, O = [220, 220], names = ["x₁", "x₂", "y₁", "y₂"];
    S("circle", { cx: O[0], cy: O[1], r, class: "sv-round" }, svg);
    const at = (i, m = 1) => [O[0] + m * r * Math.cos(a[i]), O[1] - m * r * Math.sin(a[i])], side = group(svg);
    const lines = a.map((_, i) => arrow(svg, i < 2 ? "sv-x" : "sv-y")), text = names.map((n, i) => { const t = S("text", { class: i < 2 ? "sv-tx" : "sv-ty" }, svg); t.textContent = n; return t; });
    const grips = a.map((_, i) => grip(svg, { label: () => `The arrow ${names[i]}`, cls: i < 2 ? "sv-gx" : "sv-gy", step: 7, at: () => at(i), to: ([x, y]) => { if (Math.hypot(x - O[0], y - O[1]) > 5) (a[i] = Math.atan2(O[1] - y, x - O[0])), draw(); } }));
    const draw = () => {
      const m = X.products(a), sum = X.total(a);
      best = Math.max(best, sum);
      lines.forEach((l, i) => l(O, at(i, 0.94))), grips.forEach((g) => g.draw());
      text.forEach((t, i) => { const [x, y] = at(i, i < 2 ? 0.68 : 0.46); t.setAttribute("x", x), t.setAttribute("y", y + 7); });
      side.replaceChildren();
      m.forEach((v, i) => {
        const y = 60 + 82 * i;
        S("line", { x1: 580, x2: 580, y1: y - 24, y2: y + 24, class: "sv-grid" }, side);
        S("rect", { x: Math.min(580, 580 + 78 * v), y: y - 14, width: Math.abs(78 * v), height: 28, class: v < 0 ? "sv-less" : "sv-more" }, side);
        S("text", { x: 450, y: y + 8 }, side).textContent = ["x₁ · y₁", "x₁ · y₂", "x₂ · y₁", "−x₂ · y₂"][i];
      });
      says.textContent = `The sum is ${show(sum)}. The largest one so far: ${show(best)}.`;
    };
    box.append(says);
    draw();
  },
};
