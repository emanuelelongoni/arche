// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const upto = (n) => Array.from({ length: n }, (_, i) => i);
const label = (to, x, y, text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const used = (box, view, text) => {
  const svg = picture(box, view, text);
  svg.setAttribute("role", "group");
  return svg;
};
const around = (c, r, k, n) => [c[0] + r * Math.sin((2 * Math.PI * k) / n), c[1] - r * Math.cos((2 * Math.PI * k) / n)];
const arrow = (svg, id) => S("path", { d: "M0 0 9 4.5 0 9z", class: `tip tip--${id}` }, S("marker", { id: `tip-${id}`, viewBox: "0 0 9 9", refX: 8, refY: 4.5, markerWidth: 13, markerHeight: 13, markerUnits: "userSpaceOnUse", orient: "auto" }, S("defs", {}, svg)));

/** The way of a door from the room at p to the room at q; C is the middle of the house. */
const doorway = (p, q, C, k) => {
  if (p[0] === q[0] && p[1] === q[1]) {
    const out = Math.hypot(p[0] - C[0], p[1] - C[1]), u = [(p[0] - C[0]) / out, (p[1] - C[1]) / out], s = k === "a" ? 1 : -1, t = [-u[1] * s, u[0] * s];
    const at = (x, y) => [p[0] + x * t[0] + y * u[0], p[1] + x * t[1] + y * u[1]];
    return `M${at(24, 8)}C${at(69, 13)} ${at(23, 74)} ${at(8, 26)}`;
  }
  const l = Math.hypot(q[0] - p[0], q[1] - p[1]), e = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], m = [-e[1], e[0]], bend = k === "a" ? 14 : 38;
  return `M${[p[0] + 24 * e[0] + 8 * m[0], p[1] + 24 * e[1] + 8 * m[1]]}Q${[(p[0] + q[0]) / 2 + bend * m[0], (p[1] + q[1]) / 2 + bend * m[1]]} ${[q[0] - 27 * e[0] + 8 * m[0], q[1] - 27 * e[1] + 8 * m[1]]}`;
};
/** The point of the way of a door at the time t between 0 and 1. For a door back into the same room there is only one place for the sign. */
const spot = (p, q, C, k, t) => {
  if (p[0] === q[0] && p[1] === q[1]) {
    const out = Math.hypot(p[0] - C[0], p[1] - C[1]), u = [(p[0] - C[0]) / out, (p[1] - C[1]) / out], s = k === "a" ? 1 : -1;
    return [p[0] - 39 * s * u[1] + 42 * u[0], p[1] + 39 * s * u[0] + 42 * u[1]];
  }
    const l = Math.hypot(q[0] - p[0], q[1] - p[1]), e = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], m = [-e[1], e[0]], bend = k === "a" ? 14 : 38;
  return [0, 1].map((i) => (1 - t) ** 2 * (p[i] + 24 * e[i] + 8 * m[i]) + 2 * t * (1 - t) * ((p[i] + q[i]) / 2 + bend * m[i]) + t ** 2 * (q[i] - 27 * e[i] + 8 * m[i]));
};
/** Places for the signs of all doors, so that no two cover each other: the two nearest signs are moved along their doors, again and again. */
const signs = (doors, P, C) => {
  const times = [0.34, 0.66, 0.5, 0.26, 0.74, 0.42, 0.58, 0.3, 0.7, 0.38, 0.62, 0.46, 0.54, 0.22, 0.78];
  const place = (i, t) => spot(P(doors[i].from), P(doors[i].to), C, doors[i].l, t), far = (x, y) => Math.hypot(x[0] - y[0], x[1] - y[1]);
  const at = doors.map((d, i) => place(i, d.l === "a" ? 0.34 : 0.66)), room = (i) => Math.min(...at.map((y, j) => (j === i ? 99 : far(at[i], y))));
  for (let k = 0; k < 12; k++) doors.forEach((_, i) => {
    if (room(i) >= 38) return;
    const tried = times.map((t) => ((at[i] = place(i, t)), [room(i), at[i]]));
    at[i] = tried.reduce((s, t) => (t[0] > s[0] ? t : s))[1];
  });
  return at;
};
const mix = (n) => upto(n).map((x) => [Math.random(), x]).sort((s, t) => s[0] - t[0]).map(([, x]) => x);

export const pieces = {
  values(box) {
    let which = 0;
    const found = new Set(), says = line(), list = el('<div class="values"></div>'), tally = el('<p class="quiet tally"></p>');
    const draw = () => {
      const v = X.values(X.EXPRESSIONS[which][1]);
      found.add(v.length);
      say(says, `$${v.length}$ ${v.length === 1 ? "value" : "values"}. Each arises from $${v[0][1]}$ of the $24$ moves.`);
      list.classList.toggle("values--long", v[0][0].length > 2);
      list.innerHTML = v.map(([p], i) => (p.length < 5 ? `<span>${inline(`$${X.spelt(p)}$`)}</span>` : `<span>${inline(i ? "minus the product" : "the product")}</span>`)).join("");
      say(tally, `Numbers of values found: ${[...found].sort((a, b) => a - b).map((n) => `$${n}$`).join(", ")}.`);
    };
    box.append(says, list, tally, choice(X.EXPRESSIONS.map(([t], i) => [i, t]), 0, (v) => ((which = v), draw())));
    draw();
  },

  pentagons(box) {
    let at = [0, 1, 2, 3, 4], first = null, seen = [];
    const svg = used(box, "0 0 640 400", "Five letters in a circle, and the figures that have occurred"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const C = [170, 185], P = (k) => around(C, 135, k, 5), now = X.couple(at);
      if (!seen.some((s) => s.key === now)) seen.push({ key: now, at: [...at] });
      for (const s of [1, 2]) for (let k = 0; k < 5; k++) {
        const [p, q] = [P(k), P((k + s) % 5)];
        S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: `side side--${s}` }, svg);
      }
      at.forEach((x, k) => {
        const [cx, cy] = P(k), g = group(svg, { class: first === k ? "letter letter--on" : "letter" });
        S("circle", { cx, cy, r: 25, class: "disc" }, g);
        label(g, cx, cy + 7, x + 1);
        press(g, `Letter ${x + 1}`, () => {
          if (first === null) first = k;
          else {
            [at[first], at[k]] = [at[k], at[first]];
            first = null;
          }
          draw();
        });
      });
      // the small figures keep each letter in its place, so that they can be compared
      for (let i = 0; i < 6; i++) {
        const c = [400 + 90 * (i % 3), 110 + 150 * Math.floor(i / 3)], s = seen[i];
        S("rect", { x: c[0] - 40, y: c[1] - 52, width: 80, height: 100, rx: 6, class: `frame ${s?.key === now ? "frame--now" : ""}` }, svg);
        if (!s) continue;
        for (const step of [1, 2]) for (let k = 0; k < 5; k++) {
          const [p, q] = [s.at[k], s.at[(k + step) % 5]].map((x) => around(c, 30, x, 5));
          S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: `side side--${step} side--small` }, svg);
        }
        for (let k = 0; k < 5; k++) label(svg, ...(([x, y]) => [x, y + 5])(around(c, 40, k, 5)), k + 1, "tiny");
      }
      say(says, `${seen.length === 6 ? "All six couples have occurred." : `$${seen.length}$ of the couples so far.`} On the right each letter keeps its place, and the lines move.`);
    };
    box.append(says, buttons([["Begin again", () => ((at = [0, 1, 2, 3, 4]), (seen = []), (first = null), draw())]]));
    draw();
  },

  rooms(box) {
    let n = 3, door = "a", go, first = null, lists;
    const svg = used(box, "0 0 640 340", "Rooms with doors"), says = line(), tally = el('<p class="quiet tally"></p>'), all = { 2: 3, 3: 13, 4: 71 };
    const begin = () => {
      go = { a: upto(n).map((i) => (i + 1) % n), b: upto(n) };
      first = null;
      lists = new Set();
      draw();
    };
    const draw = () => {
      svg.replaceChildren();
      for (const k of ["a", "b"]) arrow(svg, k);
      const C = [320, 170], P = (k) => around(C, n === 2 ? 95 : 105, k + (n === 4 ? 0.5 : n === 2 ? 0.5 : 0), n);
      for (const k of ["a", "b"]) go[k].forEach((j, i) => S("path", { d: doorway(P(i), P(j), C, k), class: `door door--${k}`, "marker-end": `url(#tip-${k})` }, svg));
      const order = X.reach(go.a, go.b);
      upto(n).forEach((i) => {
        const [x, y] = P(i), g = group(svg, { class: `room${first === i ? " room--on" : ""}${order.includes(i) ? "" : " room--far"}` });
        S("rect", { x: x - 24, y: y - 24, width: 48, height: 48, rx: 6, class: "disc" }, g);
        label(g, x, y + 7, i + 1);
        press(g, `Room ${i + 1}`, () => {
          if (first === null) first = i;
          else {
            [go[door][first], go[door][i]] = [go[door][i], go[door][first]];
            first = null;
          }
          draw();
        });
      });
      if (order.length === n) lists.add(X.plan(go.a, go.b));
      say(says, order.length === n ? `From the room $1$ one gets everywhere. The words that lead back to it are a subgroup of index $${n}$.` : `One can reach only $${order.length}$ of $${n}$ rooms from the room $1$. The index is $${order.length}$.`);
      say(tally, `Different subgroups of index $${n}$ found: $${lists.size}$ of $${all[n]}$.`);
    };
    const chance = () => {
      go = { a: mix(n), b: mix(n) };
      first = null;
      draw();
    };
    box.append(says, tally, choice([["a", "Doors $a$"], ["b", "Doors $b$"]], "a", (v) => (door = v)), choice([[2, "Two rooms"], [3, "Three"], [4, "Four"]], n, (v) => ((n = v), begin())), buttons([["A house by chance", chance]]));
    begin();
  },

  loops(box) {
    let a = [1, 2, 0, 3], b = [0, 3, 2, 1], chosen = 0;
    const svg = used(box, "0 0 640 340", "A house with a green tree"), says = line(), list = el('<p class="quiet list"></p>');
    const sign = (w) => [...w].map((l) => (l === l.toLowerCase() ? l : `${l.toLowerCase()}^{-1}`)).join("\\,") || "1";
    const draw = () => {
      svg.replaceChildren();
      for (const k of ["a", "b", "green"]) arrow(svg, k);
            const n = a.length, C = [320, 170], P = (k) => around(C, n === 4 ? 125 : 105, k + (n % 2 ? 0 : 0.5), n), h = X.rounds(a, b), now = h.rounds[chosen], at = signs(h.doors, P, C);
      const used = new Set(), knobs = S("g");
      X.walk(now.word, a, b).forEach((r, i, way) => {
        if (!i) return;
        const l = [...now.word].at(-i), k = l.toLowerCase();
        used.add(`${k}${l === k ? way[i - 1] : r}`);
      });
      for (const d of h.doors) {
        const green = h.green.includes(d), j = h.rounds.findIndex((r) => r.d === d), g = group(svg, { class: used.has(`${d.l}${d.from}`) ? "path--now" : "path--not" });
        const way = doorway(P(d.from), P(d.to), C, d.l);
        S("path", { d: way, class: `door door--${d.l}${green ? " door--green" : ""}`, "marker-end": `url(#tip-${green ? "green" : d.l})` }, g);
                const [x, y] = at[h.doors.indexOf(d)];
        if (green) {
          S("circle", { cx: x, cy: y, r: 11, class: "back" }, knobs);
          label(knobs, x, y + 6, d.l, "tag tag--green");
          continue;
        }
        const knob = group(knobs, { class: `knob${j === chosen ? " knob--on" : ""}` });
        S("circle", { cx: x, cy: y, r: 16, class: "disc" }, knob);
        label(knob, x, y + 6, d.l);
        press(knob, `Door ${d.l} from room ${d.from + 1} to room ${d.to + 1}`, () => ((chosen = j), draw()));
      }
      svg.append(knobs);
      for (let i = 0; i < n; i++) {
        const [x, y] = P(i), g = group(svg, { class: "still" });
        S("rect", { x: x - 24, y: y - 24, width: 48, height: 48, rx: 6, class: "disc" }, g);
        label(g, x, y + 7, i + 1);
      }
      say(says, `The round through this door: $${sign(now.word)}$, read from the right. $${n - 1}$ of the $${2 * n}$ doors are green.`);
      say(list, `All $${h.rounds.length}$ rounds: ${h.rounds.map((r) => `$${sign(r.word)}$`).join("; ")}.`);
    };
    const other = (n) => {
      do (a = mix(n)), (b = mix(n));
      while (X.reach(a, b).length < n);
      chosen = 0;
      draw();
    };
    box.append(says, list, buttons([["The next round", () => ((chosen = (chosen + 1) % (a.length + 1)), draw())], ["Three rooms", () => other(3)], ["Four rooms", () => other(4)]]));
    draw();
  },

  cover(box) {
    let rows = [[2, 0]], m = 4, a = 1;
    const svg = picture(box, "0 0 640 215", "The numbers from 0 to 47 and the rows that take them"), says = line(), list = el('<p class="quiet list"></p>'), place = el("<div></div>");
    const draw = () => {
      svg.replaceChildren();
      for (let x = 0; x < 48; x++) {
        const px = 20 + 50 * (x % 12), py = 10 + 50 * Math.floor(x / 12), by = rows.map((r, i) => [r, i]).filter(([r]) => X.taken([r], x));
        S("rect", { x: px, y: py, width: 46, height: 46, rx: 5, class: "hole" }, svg);
        by.forEach(([, i], k) => S("rect", { x: px, y: py + (46 * k) / by.length, width: 46, height: 46 / by.length, class: `row row--${i}` }, svg));
        label(svg, px + 23, py + 30, x, by.length ? "tag tag--in" : "tag");
      }
      const j = X.judge(rows), g = X.gcd(j.share, j.N);
      const steps = rows.map(([s]) => s), distinct = new Set(steps).size === steps.length;
      say(says, `${rows.length ? `The shares have the sum $${j.share === j.N ? 1 : `\\frac{${j.share / g}}{${j.N / g}}`}$. ` : ""}${j.free ? "Some numbers are free." : j.twice ? `Every number is taken, some more than once.${distinct ? " And all steps are different!" : ""}` : "Every number is taken exactly once!"}`);
      say(list, `Rows, step and remainder: ${rows.map(([s, r]) => `$${s}$ and $${r}$`).join("; ") || "none"}.`);
    };
    const dial = () => place.replaceChildren(slider(`Remainder`, 0, m - 1, 1, a, (v) => ((a = v), tell())));
    const next = el("<p class='coming'></p>"), tell = () => say(next, `The next row: step $${m}$, remainder $${a}$.`);
    box.append(says, list, slider("Step", 2, 24, 1, m, (v) => ((m = v), (a = Math.min(a, m - 1)), dial(), tell())), place, next, buttons([["Take this row", () => (rows.length < 8 && rows.push([m, a]), draw())], ["Take the last one away", () => (rows.pop(), draw())]]));
    dial();
    tell();
    draw();
  },

  cell(box) {
    let v = [2, 1], w = [-1, 2];
    const svg = used(box, "0 0 560 560", "Whole points, two vectors and their cell"), says = line(), U = 40, at = ([x, y]) => [280 + U * x, 280 - U * y], under = group(svg);
    const draw = () => {
      under.replaceChildren();
      arrow(under, "v");
      const N = X.area(v, w), L = N ? X.lots(v, w) : [];
      if (N) S("polygon", { points: [[0, 0], v, [v[0] + w[0], v[1] + w[1]], w].map((p) => at(p).join()).join(" "), class: "cell" }, under);
            // the corners of the cell are at most 6 steps away from the origin, so the whole cell is in the picture
      for (let x = -6; x <= 6; x++) for (let y = -6; y <= 6; y++) {
        const [px, py] = at([x, y]), k = N ? L.indexOf(X.lot(v, w, [x, y])) : -1;
        S("circle", { cx: px, cy: py, r: k === 0 ? 14 : 11, class: `point ${k === 0 ? "point--in" : ""}` }, under);
        if (k >= 0) label(under, px, py + 5, k, `tiny ${k === 0 ? "tiny--in" : ""}`);
      }
      for (const u of [v, w]) if (u[0] || u[1]) {
        const [x, y] = at(u);
        S("line", { x1: 280, y1: 280, x2: x, y2: y, class: "vector" }, under);
      }
      grips.forEach((g) => g.draw());
      say(says, `$v = (${v})$, $w = (${w})$. ${N ? `The cell has the area $${N}$, and there ${N === 1 ? "is one lot" : `are $${N}$ lots`}.` : "The two lie on one line. There are infinitely many lots."}`);
    };
    const set = (which) => ([px, py]) => {
      const p = [Math.round((px - 280) / U), Math.round((280 - py) / U)].map((t) => Math.max(-3, Math.min(3, t)) + 0);
      if (which === "v") v = p;
      else w = p;
      draw();
    };
    const grips = [grip(svg, { label: () => `The vector v, now ${v}`, cls: "grip--v", step: U, at: () => at(v), to: set("v") }), grip(svg, { label: () => `The vector w, now ${w}`, cls: "grip--w", step: U, at: () => at(w), to: set("w") })];
    box.append(says);
    draw();
  },

  four(box) {
    let p = 71, stage = 0, all = X.pairs(71), which = all.length - 1;
    const says = line(), lines = el('<div class="steps"></div>');
    const plus = (v) => v.map((x) => (x < 0 ? `(${x})^2` : `${x}^2`)).join(" + ");
    const draw = () => {
      const [a, b] = X.seed(p), f = all[which], k = X.sum(f.d) / p, r = X.repair(f.d, p);
      const text = [`$${a}^2 + ${b}^2 + 1 = ${a * a + b * b + 1} = ${(a * a + b * b + 1) / p} \\cdot ${p}$. So take $a = ${a}$ and $b = ${b}$.`, `There are $${p}^2 = ${p * p}$ lots and $${f.s + 1}^4 = ${(f.s + 1) ** 4}$ points with coordinates from $0$ to $${f.s}$. Two in one lot are $(${f.one})$ and $(${f.two})$.`, `Their difference is $(${f.d})$, and $${plus(f.d)} = ${X.sum(f.d)}${k === 1 ? "" : ` = ${k} \\cdot ${p}`}$. ${k === 1 ? "Nothing needs to be repaired." : `Repaired: $${plus([...r].sort((x, y) => y - x))} = ${p}$.`}`];
      lines.replaceChildren(...text.map((t, i) => el(`<p class="${i < stage ? "" : "later"}">${i < stage ? inline(t) : `Step ${i + 1}`}</p>`)));
      say(says, stage === 3 ? `$${p}$ is a sum of four squares.` : `$p = ${p}$. ${["First find the two numbers a and b.", "Now look for two points in one lot.", "Now subtract, and repair if needed."][stage]}`);
    };
    box.append(says, lines, buttons([["The next step", () => ((stage = Math.min(3, stage + 1)), draw())], ["Two other points", () => ((which = (which + all.length - 1) % all.length), (stage = Math.max(stage, 2)), draw())]]), caption("The prime $p$:"), choice([7, 11, 23, 41, 71, 79, 103, 127, 173].map((q) => [q, `$${q}$`]), p, (v) => ((p = v), (all = X.pairs(p)), (which = all.length - 1), (stage = 0), draw())));
    draw();
  },
};
