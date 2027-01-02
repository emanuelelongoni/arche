// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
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
const arc = (i, [x, y], r) => [x + r * Math.sin((i * 2 * Math.PI) / 5), y - r * Math.cos((i * 2 * Math.PI) / 5)];

/** A plate with five slots. `p` says where each disc lies. */
function plate(svg, c, r, p, name) {
  const g = group(svg);
  dot(g, c, 1.25 * r + 22, X.rests(p) ? "dish dish--rest" : "dish");
  const size = r / 4;
  p.forEach((slot, disc) => {
    const at = arc(slot, c, r);
    dot(g, at, size, `disc disc--${disc + 1}`);
    word(g, [at[0], at[1] + size * 0.4], String(disc + 1), "number");
    const out = arc(slot, c, r + size + 8);
    word(g, [out[0], out[1] + 5], String(slot + 1), "tag mid tiny");
  });
  word(g, [c[0], c[1] + 6], name);
}

export const pieces = {
  plates(box) {
    const svg = picture(box, "0 0 640 330", "Two plates with five discs each"), says = line();
    let kind = "first", now, n, row;
    const draw = () => {
      svg.replaceChildren();
      plate(svg, [165, 165], 100, now[0], "left");
      plate(svg, [475, 165], 100, now[1], "right");
      const [l, r] = now.map(X.rests);
      say(says, n === 0 ? "Both plates are in order: each disc lies in the slot with its number." : `${n === 1 ? "$1$ press" : `$${n}$ presses`}. ${l && r ? "Both plates are in order." : l ? "The left plate is in order, and the right one is not." : r ? "The right plate is in order, and the left one is not." : "Neither plate is in order."} Last presses: ${row.slice(-10).join(", ")}.`);
    };
    const start = () => ((now = [X.one(5), X.one(5)]), (n = 0), (row = []), draw());
    const go = (k, undo) => () => {
      const b = X.wirings[kind][k];
      now = now.map((p, i) => X.chain(p, undo ? X.back(b[i]) : b[i]));
      n++;
      row.push(`$${"XY"[k]}${undo ? "^{-1}" : ""}$`);
      draw();
    };
    box.append(says, buttons([["X", go(0)], ["Y", go(1)], ["X backwards", go(0, true)], ["Y backwards", go(1, true)], ["Put in order", start]]), choice([["first", "First wiring"], ["second", "Second"], ["third", "Third"]], kind, (v) => ((kind = v), start())));
    start();
  },

  table(box) {
    const svg = picture(box, "0 0 600 600", "A table of the orders of two plates"), says = line(), random = X.dice(4), plain = X.orders(4);
    let kind = "a", now, seen, rows = plain, columns = plain;
    const draw = () => {
      svg.replaceChildren();
      S("rect", { x: 12, y: 12, width: 576, height: 576, class: "sheet" }, svg);
      const place = (list) => new Map(list.map((p, i) => [String(p), i])), r = place(rows), c = place(columns);
      for (const [s, t] of seen.values()) S("rect", { x: 12 + 24 * c.get(String(t)), y: 12 + 24 * r.get(String(s)), width: 23, height: 23, class: "cell" }, svg);
      for (let i = 1; i < 6; i++) seg(svg, [12 + 96 * i, 12], [12 + 96 * i, 588], "rule"), seg(svg, [12, 12 + 96 * i], [588, 12 + 96 * i], "rule");
      say(says, `$${seen.size}$ of the $576$ cells have been reached.`);
    };
    const walk = (n) => () => {
      for (let i = 0; i < n; i++) {
        const b = X.four[kind][random() < 0.5 ? 0 : 1];
        now = now.map((p, k) => X.chain(p, b[k]));
        seen.set(String(now), now);
      }
      draw();
    };
    const start = () => {
      now = [X.one(4), X.one(4)];
      seen = new Map([[String(now), now]]);
      rows = columns = plain;
      draw();
    };
    box.append(says, buttons([["Press once", walk(1)], ["100 times", walk(100)], ["Until nothing new comes", () => (X.reach(X.four[kind]).forEach((s) => seen.set(String(s), s)), draw())], ["Sort rows and columns", () => (([rows, columns] = X.sorted(X.reach(X.four[kind]))), draw())]]), choice([["a", "Wiring A"], ["b", "Wiring B"], ["c", "Wiring C"]], kind, (v) => ((kind = v), start())));
    start();
  },

  die(box) {
    const svg = used(box, "0 0 640 250", "The sides of a die"), says = line();
    let n = 6, mark = Array(12).fill(0);
    const names = ["neither question", "A", "B", "both"];
    const draw = (focus) => {
      svg.replaceChildren();
      const wide = n === 12 ? 6 : n, left = 320 - wide * 44;
      for (let i = 0; i < n; i++) {
        const x = left + 88 * (i % wide) + 5, y = (n === 12 ? 20 : 75) + 110 * Math.floor(i / wide), g = group(svg, { class: "side", "data-at": i });
        S("rect", { x, y, width: 78, height: 78, rx: 12, class: "face" }, g);
        if (mark[i] & 1) S("rect", { x: x + 6, y: y + 6, width: 66, height: 16, rx: 5, class: "of-a" }, g), word(g, [x + 39, y + 19], "A", "tag mid tiny light");
        if (mark[i] & 2) S("rect", { x: x + 6, y: y + 56, width: 66, height: 16, rx: 5, class: "of-b" }, g), word(g, [x + 39, y + 69], "B", "tag mid tiny");
        word(g, [x + 39, y + 48], String(i + 1), "number dark");
        press(g, `Side ${i + 1}, ${names[mark[i]]}. Press to change`, () => ((mark[i] = (mark[i] + 1) % 4), draw(i)));
      }
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`).focus();
      const m = mark.slice(0, n), a = m.filter((x) => x & 1).length, b = m.filter((x) => x & 2).length, c = m.filter((x) => x === 3).length;
      const real = a > 0 && a < n && b > 0 && b < n;
      say(says, `$A$ has $${a}$ of $${n}$ sides, $B$ has $${b}$, and both together $${c}$. ${real ? `${a * b === c * n ? "Independent" : "Not independent"}: $\\frac{${a}}{${n}} \\cdot \\frac{${b}}{${n}} ${a * b === c * n ? "=" : "\\ne"} \\frac{${c}}{${n}}$.` : "Each question needs a side with yes and a side with no."}`);
    };
    box.append(says, choice([[6, "6 sides"], [7, "7 sides"], [12, "12 sides"]], n, (v) => ((n = Number(v)), (mark = Array(12).fill(0)), draw())));
    draw();
  },

  friends(box) {
    const svg = picture(box, "0 0 640 350", "Three lamps, one of them covered"), says = line(), random = X.dice(31);
    let hidden = 2, now = [1, 0, 0], count;
    const lamp = (at, r, on, cls = "") => dot(svg, at, r, `lamp ${on ? "is-on" : ""} ${cls}`);
    const draw = () => {
      svg.replaceChildren();
      [0, 1, 2].forEach((i) => {
        const at = [150 + 170 * i, 85];
        if (i === hidden) lamp(at, 52, 0, "is-covered"), word(svg, [at[0], at[1] + 10], "?", "number dark");
        else lamp(at, 52, now[i]);
        word(svg, [at[0], 166], ["first", "second", "third"][i]);
      });
      const shown = [0, 1, 2].filter((i) => i !== hidden), n = 2 ** shown.length, step = 600 / n;
      for (let m = 0; m < n; m++) {
        const want = shown.map((_, k) => (m >> (shown.length - 1 - k)) & 1), x = 20 + step * (m + 0.5);
        let c = 0;
        count.forEach((v, key) => shown.every((i, k) => Number(key[i]) === want[k]) && (c += v));
        want.forEach((on, k) => lamp([x + (n === 8 ? 19 : 24) * (k - (want.length - 1) / 2), 235], n === 8 ? 8 : 10, on));
        word(svg, [x, 300], String(c), "number dark");
      }
      const all = [...count.values()].reduce((s, v) => s + v, 0);
      say(says, all === 0 ? "Below, each pattern has its own counter." : hidden < 0 ? `$${all}$ tosses. All three lamps are uncovered. Which patterns never come?` : `$${all}$ tosses. Each pattern of the two lamps that you see comes about equally often, when there have been many.`);
    };
    const toss = (n) => () => {
      for (let i = 0; i < n; i++) {
        const a = random() < 0.5 ? 1 : 0, b = random() < 0.5 ? 1 : 0;
        now = [a, b, a === b ? 1 : 0];
        const key = now.join("");
        count.set(key, (count.get(key) ?? 0) + 1);
      }
      draw();
    };
    const start = () => ((count = new Map()), draw());
    box.append(says, buttons([["Toss", toss(1)], ["200 times", toss(200)]]), choice([[0, "Cover the first"], [1, "the second"], [2, "the third"], [-1, "none"]], hidden, (v) => ((hidden = Number(v)), start())));
    start();
  },

  commutator(box) {
    const svg = picture(box, "0 0 640 235", "Three plates with five discs each"), says = line();
    let now, row;
    const draw = () => {
      svg.replaceChildren();
      now.forEach((p, i) => plate(svg, [110 + 210 * i, 115], 62, p, ["first", "second", "third"][i]));
      const out = now.map((p, i) => (X.rests(p) ? null : ["first", "second", "third"][i])).filter(Boolean);
      say(says, row.length === 0 ? "All three plates are in order." : `Presses: ${row.slice(-8).join(", ")}. ${out.length === 0 ? "All three plates are in order." : out.length === 3 ? "No plate is in order." : `Not in order: the ${out.join(" and the ")} plate.`}`);
    };
    const start = () => ((now = [0, 1, 2].map(() => X.one(5))), (row = []), draw());
    const go = (k, undo) => () => ((now = now.map((p, i) => X.chain(p, undo ? X.back(X.spare[k][i]) : X.spare[k][i]))), row.push(`$${k}${undo ? "^{-1}" : ""}$`), draw());
    box.append(says, buttons([["U", go("U")], ["V", go("V")], ["U backwards", go("U", true)], ["V backwards", go("V", true)], ["Put in order", start]]));
    start();
  },

  mirror(box) {
    const svg = picture(box, "0 0 640 340", "A sign with three arms, and its mirror image"), says = line(), random = X.dice(12);
    const first = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], flat = ([x, y, z]) => [x + 0.5 * y, 0.22 * x - 0.42 * y - z];
    let now = first, goal = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]], passes = 0;
    const sign = (c, arms, name) => {
      const at = (v, s) => flat(v).map((x, i) => c[i] + s * x);
      for (const v of first) seg(svg, at(v, 112), at(v.map((x) => -x), 112), "axis");
      // the arm that points away from the eye is drawn first
      const near = ([x, y, z]) => 0.4 * x - y + 0.3 * z;
      arms.map((v, i) => [v, i]).sort((p, q) => near(p[0]) - near(q[0])).forEach(([v, i]) => {
        seg(svg, c, at(v, 96), `arm arm--${i}`);
        dot(svg, at(v, 96), 17, `tip tip--${i}`);
        word(svg, [at(v, 96)[0], at(v, 96)[1] + 6], "RBG"[i], `tag mid ${i < 2 ? "light" : ""}`);
      });
      dot(svg, c, 7, "ink");
      word(svg, [c[0], 325], name);
    };
    const draw = () => {
      svg.replaceChildren();
      sign([165, 160], now, "yours");
      sign([475, 160], goal, "mirror image");
      const done = String(now) === String(goal);
      say(says, done ? `The two signs are alike. Yours went ${passes === 1 ? "once" : `$${passes}$ times`} through the centre.` : `The red, blue and gold arms are marked $R$, $B$ and $G$. ${passes === 0 ? "Yours has only been turned." : `Yours went ${passes === 1 ? "once" : `$${passes}$ times`} through the centre.`}`);
    };
    const move = (f) => () => ((now = now.map(f)), draw());
    const fresh = () => {
      do {
        goal = first;
        for (let i = 0; i < 12; i++) goal = goal.map(X.quarter(Math.floor(3 * random())));
        goal = goal.map(X.through);
      } while (String(goal) === String(first.map(X.through)));
      now = first;
      passes = 0;
      draw();
    };
    box.append(says, buttons([["Turn about the upright axis", move(X.quarter(2))], ["about the axis to the right", move(X.quarter(0))], ["about the axis to the back", move(X.quarter(1))], ["Through the centre", () => (passes++, move(X.through)())], ["Another mirror", fresh]]));
    draw();
  },

  four(box) {
    const svg = picture(box, "0 0 640 300", "Two dials with one hand each"), says = line();
    let a = 0, b = 0;
    const draw = () => {
      svg.replaceChildren();
      [[170, a + b, "first hand"], [470, a - b, "second hand"]].forEach(([x, t, name]) => {
        const c = [x, 135], at = (d, r) => [x + r * Math.sin((d * Math.PI) / 180), 135 - r * Math.cos((d * Math.PI) / 180)];
        dot(svg, c, 112, "dial");
        for (let i = 0; i < 12; i++) seg(svg, at(30 * i, 100), at(30 * i, 112), "tick");
        seg(svg, c, at(t, 92), "hand");
        dot(svg, c, 7, "ink");
        word(svg, [x, 285], name);
      });
      say(says, `The first hand has turned by $${a + b}^\\circ$, the second by $${a - b}^\\circ$.${a + b === 360 && a === b ? " Once round, and not at all." : ""}`);
    };
    box.append(says, slider("Left knob, in degrees", -360, 360, 15, a, (v) => ((a = v), draw())), slider("Right knob, in degrees", -360, 360, 15, b, (v) => ((b = v), draw())));
    draw();
  },

  bands(box) {
    const svg = picture(box, "0 0 640 420", "A disc with two straps"), says = line();
    let feet = [..."aabb"];
    const xs = [110, 250, 390, 530], w = 46, top = 300;
    const bow = (x, y, s) => `M${x} ${top}A${(y - x) / 2} ${((y - x) / 2) * s} 0 0 1 ${y} ${top}`;
    const draw = () => {
      svg.replaceChildren();
      const r = X.rims(feet);
      S("rect", { x: 40, y: top, width: 560, height: 90, rx: 45, class: "cloth" }, svg);
      // straps, the longer one first unless they cross
      const straps = ["a", "b"].map((c) => [feet.indexOf(c), feet.lastIndexOf(c)]).sort((p, q) => q[1] - q[0] - (p[1] - p[0]));
      for (const [i, k] of straps) {
        const s = k - i === 1 ? 1.25 : k - i === 2 ? 1.05 : 0.95, [o1, o2, n1, n2] = [xs[i] - w / 2, xs[k] + w / 2, xs[i] + w / 2, xs[k] - w / 2];
        const so = s * 0.97, sn = (s * 0.97 * ((o2 - o1) / 2) - w) / ((n2 - n1) / 2);
        S("path", { d: `${bow(o1, o2, so)}L${n2} ${top}A${(n2 - n1) / 2} ${((n2 - n1) / 2) * sn} 0 0 0 ${n1} ${top}Z`, class: "strap" }, svg);
        S("path", { d: bow(o1, o2, so), class: `rim rim--${r.left[i]}` }, svg);
        S("path", { d: bow(n1, n2, sn), class: `rim rim--${r.right[i]}` }, svg);
      }
      for (let i = 0; i < 3; i++) S("path", { d: `M${xs[i] + w / 2} ${top}H${xs[i + 1] - w / 2}`, class: `rim rim--${r.right[i]}` }, svg);
      S("path", { d: `M${xs[3] + w / 2} ${top}H555A45 45 0 0 1 555 ${top + 90}H85A45 45 0 0 1 85 ${top}H${xs[0] - w / 2}`, class: `rim rim--${r.right[3]}` }, svg);
      xs.forEach((x, i) => word(svg, [x, top + 32], String(i + 1)));
      say(says, `The cloth has ${r.count === 1 ? "one rim" : `${["", "", "two", "three"][r.count]} rims`}. ${r.count === 3 ? "No foot stands between the two feet of the other strap, or both do." : "The straps lie across each other."}`);
    };
    const swap = (i) => () => (([feet[i], feet[i + 1]] = [feet[i + 1], feet[i]]), draw());
    box.append(says, buttons([["Exchange feet 1 and 2", swap(0)], ["2 and 3", swap(1)], ["3 and 4", swap(2)]]));
    draw();
  },
};
