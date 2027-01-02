// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, press, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
/** Draw anew without losing the keyboard's place. */
const keep = (svg, draw) => {
  const f = svg.contains(focused(svg)) && focused(svg).dataset.at;
  draw();
  if (f) (svg.querySelector(`[data-at="${f}"]`) ?? svg.querySelector(".press"))?.focus({ preventScroll: true });
};
const times = (k, one, more = `${one}s`) => `${k} ${k === 1 ? one : more}`;

export const pieces = {
  heaps(box) {
    const svg = picture(box, "0 0 720 250", "Heaps of coins"), says = line(), log = el('<p class="log" aria-live="polite"></p>'), row = el('<div class="buttons"></div>');
    let heaps, points, open, games = [], sums;
    const start = () => ((heaps = [10]), (points = 0), (open = 0), (sums = []));
    const draw = () => {
      svg.replaceChildren();
      const total = heaps.reduce((s, h) => s + Math.max(1, Math.min(3, h)) * 34 + 26, 0);
      let x = 360 - total / 2 + 13;
      heaps.forEach((h, i) => {
        const wide = Math.min(3, h), w = wide * 34, high = Math.ceil(h / 3), g = S("g", { "data-at": i }, svg);
        S("rect", { x: x - 9, y: 24, width: w + 18, height: 196, rx: 8, class: `heap ${i === open ? "heap--open" : ""}` }, g);
        for (let c = 0; c < h; c++) S("circle", { cx: x + 17 + (c % 3) * 34, cy: 196 - Math.floor(c / 3) * 34, r: 15, class: "coin" }, g);
        text(g, [x + w / 2, 196 - high * 34 + 4], "heap__num", h);
        if (h > 1) press(g, `Heap with ${h} coins`, () => ((open = i), keep(svg, draw)));
        x += w + 26;
      });
      const done = heaps.every((h) => h === 1), h = heaps[open];
      row.replaceChildren(...(done ? [] : [...buttons(Array.from({ length: h - 1 }, (_, a) => [`${a + 1} + ${h - a - 1}`, () => {
        points += (a + 1) * (h - a - 1);
        sums.push(`${a + 1}·${h - a - 1}`);
        heaps = X.split(heaps, open, a + 1);
        open = heaps.findIndex((v) => v > 1);
        if (open < 0) games.push(points);
        draw();
      }])).children]));
      says.textContent = done ? `The game is over: ${sums.join(" + ")} = ${points} points.` : `${times(points, "point")} so far. The marked heap has ${h} coins. How should it be split?`;
      log.textContent = games.length ? `Your games: ${games.slice(-8).join(", ")}.` : "No game is finished yet.";
    };
    box.append(side(says, row, log, buttons([["New game", () => (start(), draw())]])));
    start(), draw();
  },

  merge(box) {
    const svg = picture(box, "0 0 720 120", "A row of signs with gaps between them"), says = line(), log = el('<p class="log" aria-live="polite"></p>');
    const first = [2, 2, 0, 1, 0, 0], words = { sum: "x + y, without multiples of 3", large: "the larger one, and for two equal signs the same sign", beats: "for two equal signs the same sign, and otherwise the one that beats the other: 1 beats 0, 2 beats 1, and 0 beats 2" };
    let table = "sum", row = [...first];
    const seen = { sum: [], large: [], beats: [] };
    const draw = () => {
      svg.replaceChildren();
      const at = (i) => 360 + (i - (row.length - 1) / 2) * 112;
      row.forEach((v, i) => (S("rect", { x: at(i) - 32, y: 28, width: 64, height: 64, rx: 10, class: `sign sign--${v}` }, svg), text(svg, [at(i), 73], "sign__num", v)));
      row.slice(1).forEach((_, i) => {
        const g = S("g", { "data-at": i }, svg), x = (at(i) + at(i + 1)) / 2;
        S("rect", { x: x - 23, y: 18, width: 46, height: 84, class: "gap" }, g);
        seg(g, [x - 9, 60], [x + 9, 60], "gap__line"), seg(g, [x, 51], [x, 69], "gap__line");
        press(g, `Between ${row[i]} and ${row[i + 1]}, place ${i + 1}`, () => {
          row = X.together(row, i, table);
          if (row.length === 1) seen[table].push(row[0]);
          keep(svg, draw);
        });
      });
      says.textContent = row.length > 1 ? `The table gives ${words[table]}.` : `The last sign is ${row[0]}.`;
      log.textContent = seen[table].length ? `Last signs with this table: ${seen[table].slice(-8).join(", ")}.` : "No row is finished with this table yet.";
    };
    box.append(side(choice([["sum", "Sum"], ["large", "Larger"], ["beats", "Beats"]], table, (t) => ((table = t), (row = [...first]), draw())), says, log, buttons([["The row again", () => ((row = [...first]), draw())]])));
    draw();
  },

  sand(box) {
    const n = 4, svg = picture(box, "0 0 440 440", "A board with grains of sand on its squares"), says = line(), log = el('<p class="log" aria-live="polite"></p>');
    let which = 0, sand, falls, count, games = [];
    const start = () => ((sand = [...X.heapsOfSand[which]]), (falls = 0), (count = sand.map(() => 0)));
    const draw = () => {
      svg.replaceChildren();
      const high = X.tooHigh(sand);
      sand.forEach((v, i) => {
        const x = 12 + (i % n) * 104, y = 12 + Math.floor(i / n) * 104, g = S("g", { "data-at": i }, svg), top = v >= 4;
        S("rect", { x, y, width: 100, height: 100, class: `plot plot--${Math.min(v, 4)}` }, g);
        text(g, [x + 50, y + 62], top ? "plot__num plot__num--high" : "plot__num", v);
        if (count[i]) text(g, [x + 82, y + 90], top ? "plot__falls plot__num--high" : "plot__falls", count[i]);
        if (top) press(g, `Square ${(i % n) + 1}, ${Math.floor(i / n) + 1} with ${v} grains`, () => drop(i));
      });
      if (!high.length && falls && games.at(-1)?.done !== count) games.push({ done: count, falls, end: sand.join("") });
      says.textContent = high.length ? `${times(falls, "fall")} so far. ${high.length === 1 ? "One square is" : `${high.length} squares are`} too high.` : `The sand is at rest after ${times(falls, "fall")}. The small numbers say how often each square fell.`;
      log.textContent = games.length ? `Finished: ${games.slice(-6).map((g) => times(g.falls, "fall")).join(", ")}. ${games.length > 1 ? (games.every((g) => g.end === games[0].end && g.done.join() === games[0].done.join()) ? "The sand lay the same each time, and each square fell as often as in the other games." : "The sand did not lie the same each time.") : ""}` : "Nothing is at rest yet.";
    };
    const drop = (i) => ((sand = X.fall(sand, n, i)), falls++, (count = count.map((c, j) => c + (i === j))), keep(svg, draw));
    const any = (pick) => () => {
      const h = X.tooHigh(sand);
      if (h.length) drop(pick(h));
    };
    box.append(side(says, buttons([["Let the first one fall", any((h) => h[0])], ["Let the last one fall", any((h) => h.at(-1))], ["The same heap again", () => (start(), draw())]]), log, choice([[0, "A heap"], [1, "A flat one"]], 0, (k) => ((which = k), (games = []), start(), draw()))));
    start(), draw();
  },

  routes(box) {
    const svg = picture(box, "0 0 640 460", "The groups below the twelve motions of the hexagon"), says = line(), log = el('<p class="log" aria-live="polite"></p>');
    let way = ["all"], found = [];
    const draw = () => {
      svg.replaceChildren();
      const here = way.at(-1), open = X.next(here);
      for (const [a, b] of X.steps) {
        const [p, q] = [X.groups[a].at, X.groups[b].at], on = way.some((g, i) => g === a && way[i + 1] === b);
        seg(svg, p, q, `step ${on ? "step--on" : ""}`);
        const m = [p[0] + 0.5 * (q[0] - p[0]), p[1] + 0.5 * (q[1] - p[1])];
        S("circle", { cx: m[0], cy: m[1], r: 17, class: `step__spot ${on ? "step__spot--on" : ""}` }, svg);
        text(svg, [m[0], m[1] + 8], `step__num ${on ? "step__num--on" : ""}`, X.groups[a].size / X.groups[b].size);
      }
      for (const [k, g] of Object.entries(X.groups)) {
        const can = open.includes(k), node = S("g", { "data-at": k }, svg), [x, y] = g.at, w = k === "nothing" ? 56 : 148;
        S("rect", { x: x - w / 2, y: y - 26, width: w, height: 52, rx: 26, class: `group ${way.includes(k) ? "group--on" : can ? "group--open" : ""}` }, node);
        text(node, [x, y + 8], `group__name ${way.includes(k) ? "group__name--on" : ""}`, g.name);
        if (can) press(node, `Go to ${g.name}`, () => {
          way = [...way, k];
          if (k === "nothing" && !found.some((f) => f.join() === way.join())) found.push(way);
          keep(svg, draw);
        });
      }
      const list = X.piecesOf(way).join(", ");
      says.textContent = here === "nothing" ? `The pieces have ${list} elements.` : way.length > 1 ? `Pieces so far: ${list}. The group that is left has ${X.groups[here].size} elements.` : "The whole group has 12 elements. Choose the first step.";
      log.textContent = found.length ? `Ways found: ${found.map((f) => `${f.slice(1, -1).map((g) => X.groups[g].name).join(", ")} (${X.piecesOf(f).join("·")})`).join("; ")}.` : "No way is found yet.";
    };
    box.append(side(says, log, buttons([["From the top again", () => ((way = ["all"]), draw())]])));
    draw();
  },

  change(box) {
    const svg = picture(box, "0 0 640 400", "Four motions of a rectangle, three groups with two elements, and two painted pieces"), says = line();
    const names = ["turn", "reflection 1", "reflection 2"], at = [[120, 200], [320, 200], [520, 200]];
    let mid = 0, up = "red", walk = [0];
    const draw = () => {
      svg.replaceChildren();
      const top = [320, 45], low = [320, 355], down = up === "red" ? "blue" : "red";
      at.forEach((p, i) => (seg(svg, top, p, `step ${i === mid ? `paint paint--${up}` : ""}`), seg(svg, p, low, `step ${i === mid ? `paint paint--${down}` : ""}`)));
      const node = (p, name, on, w) => {
        const g = S("g", {}, svg);
        S("rect", { x: p[0] - w / 2, y: p[1] - 27, width: w, height: 54, rx: 27, class: `group ${on ? "group--on" : "group--open"}` }, g);
        text(g, [p[0], p[1] + 8], `group__name ${on ? "group__name--on" : ""}`, name);
        return g;
      };
      node(top, "all four", true, 150), node(low, "1", true, 60);
      at.forEach((p, i) => {
        const g = node(p, names[i], i === mid, 172);
        g.dataset.at = i;
        if (i !== mid) press(g, `Change to ${names[i]}`, () => ((mid = i), (up = down), walk.push(i), keep(svg, draw)));
      });
      const n = walk.length - 1;
      says.textContent = n === 0 ? "The upper piece is red, and the lower one is blue." : `${times(n, "change")}. The ${up} piece is now the upper one.${mid === 0 ? " You are back on the first way." : ""}`;
    };
    box.append(side(says, buttons([["Begin again", () => ((mid = 0), (up = "red"), (walk = [0]), draw())]])));
    draw();
  },

  table(box) {
    const svg = picture(box, "0 0 640 330", "Four numbers in two rows and two columns, with their products"), says = line();
    let p = X.puzzles[0], v = [1, 1, 1, 1];
    const draw = () => {
      svg.replaceChildren();
      const ok = X.fits(p, v), xs = [170, 330], ys = [70, 180];
      v.forEach((n, i) => {
        const x = xs[i % 2], y = ys[i >> 1], g = S("g", { "data-at": i }, svg), list = X.choices(p, i >> 1);
        S("rect", { x: x - 68, y: y - 46, width: 136, height: 92, rx: 10, class: "cellbox" }, g);
        text(g, [x, y + 16], "cellbox__num", n);
        press(g, `Row ${(i >> 1) + 1}, column ${(i % 2) + 1}: ${n}`, () => ((v[i] = list[(list.indexOf(n) + 1) % list.length]), keep(svg, draw)));
      });
      const show = (at, is, want, good) => text(svg, at, `product ${good ? "product--good" : ""}`, good ? `= ${want}` : `${is} ≠ ${want}`);
      [0, 1].forEach((r) => show([510, ys[r] + 12], v[2 * r] * v[2 * r + 1], p.rows[r], ok[r]));
      [0, 1].forEach((c) => show([xs[c], 282], v[c] * v[c + 2], p.columns[c], ok[c + 2]));
      const good = ok.filter(Boolean).length;
      says.textContent = good === 4 ? "All four products are right. Both consist of the same four numbers." : `${good === 0 ? "None" : good} of the four products ${good < 2 ? "is" : "are"} right.`;
    };
    box.append(side(says, choice([[0, "12 · 35 = 20 · 21"], [1, "30 · 77 = 42 · 55"], [2, "9 · 49 = 21 · 21, only 1, 5, 9, 13, …"]], 0, (k) => ((p = X.puzzles[k]), (v = [1, 1, 1, 1]), draw()))));
    draw();
  },

  grid(box) {
    const svg = picture(box, "0 0 720 400", "A table with a row for each step of one way and a column for each step of the other"), says = line();
    const ways = X.waysDown(), names = ways.map((w) => w.slice(1, -1).map((g) => X.groups[g].name).join(", "));
    let pick = [0, 3];
    const draw = () => {
      svg.replaceChildren();
      const [H, K] = pick.map((k) => ways[k]), q = X.refine(H, K), a = X.piecesOf(H), b = X.piecesOf(K);
      text(svg, [130, 48], "grid__word", "pieces");
      q.forEach((r, i) => {
        text(svg, [130, 142 + i * 100], "cellbox__num", a[i]);
        text(svg, [280 + i * 150, 54], "cellbox__num", b[i]);
        r.forEach((v, j) => {
          S("rect", { x: 209 + j * 150, y: 80 + i * 100, width: 142, height: 92, rx: 10, class: `share ${v > 1 ? `share--${v}` : ""}` }, svg);
          text(svg, [280 + j * 150, 142 + i * 100], `cellbox__num ${v > 1 ? "share__num" : "share__one"}`, v);
        });
      });
      says.textContent = `Rows: the way over ${names[pick[0]]}. Columns: the way over ${names[pick[1]]}.`;
    };
    const chooser = (k, word) => {
      const d = el(`<div><p class="which">${word}</p></div>`);
      d.append(choice(names.map((n, i) => [i, n]), pick[k], (i) => ((pick[k] = i), draw())));
      return d;
    };
    box.append(side(says, chooser(0, "The way for the rows"), chooser(1, "The way for the columns")));
    draw();
  },

  glue(box) {
    const svg = picture(box, "0 0 640 408", "A table with a row and a column for each units digit and the carry in each place"), says = line(), log = el('<p class="log"></p>');
    let c = [0, 0, 0, 0, 0, 1, 0, 1, 0];
    const draw = () => {
      svg.replaceChildren();
      const bad = X.misfits(c);
      [0, 1, 2].forEach((k) => (text(svg, [240 + k * 130, 46], "cellbox__num", k), text(svg, [130, 132 + k * 116], "cellbox__num", k)));
      c.forEach((v, i) => {
        const a = Math.floor(i / 3), b = i % 3, g = S("g", { "data-at": i }, svg);
        S("rect", { x: 181 + b * 130, y: 64 + a * 116, width: 118, height: 104, rx: 10, class: "cellbox" }, g);
        text(g, [240 + b * 130, 132 + a * 116], `cellbox__num ${v ? "" : "share__one"}`, v);
        press(g, `Carry for ${a} + ${b}: ${v}`, () => ((c = c.map((x, j) => (j === i ? (x + 1) % 3 : x))), keep(svg, draw)));
      });
      const [a, b, d, l, r] = bad[0] ?? [];
      says.textContent = bad.length ? `In ${bad.length} of the 27 sums of three digits the brackets matter. For example (${a} + ${b}) + ${d} has the tens digit ${l}, and ${a} + (${b} + ${d}) has ${r}.` : "In none of the 27 sums of three digits do the brackets matter. This table fits.";
      log.textContent = bad.length ? "" : `Adding 01 again and again: ${X.walk(c).map((x) => x.join("")).join(", ")}, and then 01 again.`;
    };
    box.append(side(says, log, buttons([["Usual carry", () => ((c = X.carries.usual), draw())], ["All zero", () => ((c = X.carries.zeros), draw())]])));
    draw();
  },

  line(box) {
    const m = 6, svg = picture(box, "0 0 720 250", "A row of places with coins"), says = line();
    let n = 5, row, count;
    const start = () => ((row = Array.from({ length: 2 * m + 1 }, (_, i) => (i === m ? n : 0))), (count = 0));
    const draw = () => {
      svg.replaceChildren();
      const high = X.tooHigh(row, 2);
      row.forEach((v, i) => {
        const x = 24 + i * 56, g = S("g", { "data-at": i }, svg);
        S("rect", { x: x - 25, y: 12, width: 50, height: 188, class: `place ${v > 1 ? "place--high" : ""}` }, g);
        for (let c = 0; c < v; c++) S("circle", { cx: x, cy: 184 - c * 19, r: 13, class: "coin" }, g);
        text(g, [x, 234], "place__num", `${i - m}`.replace("-", "−"));
        if (v > 1) press(g, `Place ${i - m} with ${v} coins`, () => ((row = X.push(row, i)), count++, keep(svg, draw)));
      });
      says.textContent = high.length ? `${times(count, "push", "pushes")} so far. Press a place with two coins or more.` : `At rest after ${times(count, "push", "pushes")}.`;
    };
    box.append(side(says, choice([2, 3, 4, 5, 6, 7, 8, 9].map((k) => [k, `${k}`]), n, (k) => ((n = k), start(), draw())), buttons([["Begin again", () => (start(), draw())]])));
    start(), draw();
  },
};
