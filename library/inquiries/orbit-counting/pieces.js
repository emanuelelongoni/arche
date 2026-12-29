// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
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
const count = (n, one, many) => `$${n}$ ${n === 1 ? one : many}`;

export const pieces = {
  sudoku(box) {
    const all = X.squares();
    let s = [0, 1, 2, 3, 2, 3, 0, 1, 1, 0, 3, 2, 3, 2, 1, 0], first = null, shown = false, seen;
    const svg = used(box, "0 0 400 400", "A square with four digits"), says = line();
    const draw = () => {
      svg.replaceChildren();
      seen.add(s.join(""));
      const at = (k) => [50 + 100 * (k & 3), 50 + 100 * (k >> 2)];
      if (shown) [0, 2, 8, 10].forEach((o, i) => {
        const d = X.diagonals(s)[i], [x, y] = at(o);
        for (const [p, q] of [[[0, 0], [1, 1]], [[1, 0], [0, 1]]]) S("line", { x1: x + 100 * p[0], y1: y + 100 * p[1], x2: x + 100 * q[0], y2: y + 100 * q[1], class: `tie tie--${d}` }, svg);
      });
      s.forEach((v, k) => {
        const [x, y] = at(k), g = group(svg, { class: `digit${first === v ? " digit--on" : ""}` });
        S("circle", { cx: x, cy: y, r: 31, class: "disc" }, g);
        label(g, x, y + 11, v + 1, "tag big");
        press(g, `Digit ${v + 1} in row ${(k >> 2) + 1}, column ${(k & 3) + 1}`, () => {
          if (first === null) first = v;
          else {
            s = X.rename(s, first, v);
            first = null;
          }
          draw();
        });
      });
      for (const c of [0, 100, 200, 300, 400]) for (const d of [`M${c} 0V400`, `M0 ${c}H400`]) S("path", { d, class: `rule ${c % 200 ? "" : "rule--thick"}` }, svg);
      const d = X.diagonals(s), same = new Set(d).size === 1;
      say(says, `${count(seen.size, "square", "different squares")} seen on this way. ${shown ? `On the diagonals $1$ stands with ${d.map((v) => `$${v + 1}$`).join(", ")}: ${same ? "the same pairing in all four blocks." : "two pairings, each in two blocks."}` : ""}`);
    };
    const go = (f) => () => ((s = f(s)), draw());
    const begin = (x) => ((s = x), (seen = new Set()), (first = null), draw());
    box.append(says, buttons([["Rows 1 and 2", go((x) => X.swapRows(x, 0, 1))], ["Rows 3 and 4", go((x) => X.swapRows(x, 2, 3))], ["Upper and lower half", go(X.swapHalves)], ["Rows become columns", go(X.turnOver)]]), buttons([["A square by chance", () => begin(all[Math.floor(Math.random() * all.length)])], ["Look at the diagonals", () => ((shown = !shown), draw())]]));
    begin(s);
  },

  cube(box) {
    let x = 1, how = "turns";
    const seen = new Set(), svg = used(box, "0 0 420 360", "A cube with eight corners"), says = line(), tally = el('<p class="quiet tally"></p>');
    const at = (c) => [70 + 190 * (c & 1) + 95 * ((c >> 1) & 1), 310 - 190 * (c >> 2) - 65 * ((c >> 1) & 1)];
    const draw = () => {
      svg.replaceChildren();
      seen.add(x);
      for (const c of upto(8)) for (const b of [1, 2, 4]) if (!(c & b)) {
        const [p, q] = [at(c), at(c | b)];
        S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: `edge ${c === 2 || (c | b) === 2 ? "edge--back" : ""}` }, svg);
      }
      for (const c of upto(8)) {
        const [cx, cy] = at(c), on = (x >> c) & 1, g = group(svg, { class: `corner${on ? " corner--in" : ""}` });
        S("circle", { cx, cy, r: 19, class: "disc" }, g);
        press(g, `Corner ${c + 1}, ${on ? "inside" : "outside"}`, () => ((x ^= 1 << c), draw()));
      }
      const kind = X.kindOf(x, how), inside = upto(8).filter((c) => (x >> c) & 1).length;
      say(says, `${count(inside, "corner is", "corners are")} inside. ${kind.length === 1 ? "This pattern is a kind by itself." : `This kind has $${kind.length}$ patterns.`}`);
      const found = new Set([...seen].map((y) => X.kindOf(y, how)[0])).size;
      say(tally, `Kinds found: $${found}$ of $${X.KINDS[how]}$.`);
    };
    box.append(says, tally, choice([["turns", "Turns only"], ["exchange", "Turns and exchange"], ["mirror", "Turns and reflections"]], how, (v) => ((how = v), draw())), buttons([["Nothing inside", () => ((x = 0), draw())], ["By chance", () => ((x = Math.floor(Math.random() * 256)), draw())]]));
    draw();
  },

  face(box) {
    const inside = [true, false, false, false];
    const svg = used(box, "0 0 640 250", "One face, seen from two cubes"), says = line();
    const square = [[0, 0], [140, 0], [140, 140], [0, 140]], mid = [[70, 0], [140, 70], [70, 140], [0, 70]];
    const draw = () => {
      svg.replaceChildren();
      const L = X.faceLines(inside, "inside"), R = X.faceLines(inside, "outside");
      [["The left cube", [L]], ["Both", [L, R]], ["The right cube", [null, R]]].forEach(([name, sets], i) => {
        const g = group(svg, { transform: `translate(${40 + 210 * i} 30)` });
        S("rect", { width: 140, height: 140, class: "wall" }, g);
        sets.forEach((lines, k) => (lines ?? []).forEach(([a, b]) => S("line", { x1: mid[a][0], y1: mid[a][1], x2: mid[b][0], y2: mid[b][1], class: `cut cut--${k}` }, g)));
        square.forEach(([cx, cy], c) => {
          const h = group(g, { class: `corner${inside[c] ? " corner--in" : ""}` });
          S("circle", { cx, cy, r: i === 1 ? 17 : 11, class: "disc" }, h);
          if (i === 1) press(h, `Corner ${c + 1}, ${inside[c] ? "inside" : "outside"}`, () => ((inside[c] = !inside[c]), draw()));
        });
        label(g, 70, 196, name, "small");
      });
      say(says, String(L.map(String).sort()) === String(R.map(String).sort()) ? (L.length ? "The two surfaces meet along the same line." : "No surface passes through this face.") : "The two surfaces begin at the same four points, but they join them by different lines. Between them there is a hole.");
    };
    box.append(says);
    draw();
  },

  nets(box) {
    let n = 5;
    const kinds = upto(20).map((i) => X.nets(i + 1)), wrong = kinds.map((k, i) => X.mistake(i + 1, k));
    const svg = picture(box, "0 0 640 250", "How many times too small the quotient is, for one to twenty points"), says = line(), text = el('<div class="numbers"></div>');
    const spaced = (k) => String(k).replace(/\B(?=(\d{3})+$)/g, "\\,"), plain = (x) => (x < 1e6 ? x.toFixed(x < 100 ? 2 : 0) : spaced(BigInt(Math.round(x))));
    const draw = () => {
      svg.replaceChildren();
      for (const v of [1, 2, 3, 4]) {
        S("line", { x1: 40, x2: 630, y1: 220 - 48 * v, y2: 220 - 48 * v, class: "edge edge--back" }, svg);
        label(svg, 22, 226 - 48 * v, v, "small");
      }
      wrong.forEach((w, i) => {
        S("rect", { x: 46 + 29 * i, y: 220 - 48 * w, width: 23, height: 48 * w, class: `bar ${i + 1 === n ? "bar--now" : ""}` }, svg);
        if (!(i % 5) || i === 19) label(svg, 57 + 29 * i, 242, i + 1, "small");
      });
            const w = wrong[n - 1], rounded = w.toFixed(w < 1.1 ? 4 : 2);
      say(says, w === 1 ? "With $1$ point the quotient is right." : `With $${n}$ points the quotient is too small, by the factor $${rounded}$${+rounded === w ? "" : ", rounded"}.`);
      text.innerHTML = `<p>Kinds: ${String(kinds[n - 1]).replace(/\B(?=(\d{3})+$)/g, " ")}</p><p>${inline(`$2^{${(n * (n - 1)) / 2}} : ${n}!$ is ${n > 14 ? "nearly" : "about"} $${n > 14 ? X.plain(n).toExponential(4).replace(/e\+(\d+)/, " \\cdot 10^{$1}") : plain(X.plain(n))}$`)}</p>`;
    };
    box.append(says, text, slider("Points", 1, 20, 1, n, (v) => ((n = v), draw())));
    draw();
  },

  fair(box) {
    let x = [1, 1, 1, 1], how = "walk", tally, last = null;
    const svg = picture(box, "0 0 640 300", "Four coins, and how often each number of heads has occurred"), says = line();
    const step = () => {
      if (how === "walk") {
        last = X.round(x, Math.random);
        x = last.x;
      } else x = x.map(() => (Math.random() < 0.5 ? 0 : 1));
      tally[x.reduce((a, b) => a + b, 0)]++;
    };
    const draw = () => {
      svg.replaceChildren();
      x.forEach((v, i) => {
        S("circle", { cx: 185 + 90 * i, cy: 45, r: 34, class: `coin ${v ? "coin--heads" : ""}` }, svg);
        label(svg, 185 + 90 * i, 52, v ? "H" : "T");
      });
      const all = tally.reduce((a, b) => a + b, 0);
      tally.forEach((t, h) => {
        const share = all ? t / all : 0;
                S("rect", { x: 90 + 100 * h, y: 265 - 175 * share, width: 60, height: 175 * share, class: "bar" }, svg);
        label(svg, 120 + 100 * h, 290, h, "small");
      });
      if (all) {
                S("line", { x1: 70, x2: 570, y1: 230, y2: 230, class: "aim" }, svg);
        label(svg, 600, 236, "⅕", "small");
      }
      const move = last?.cycles.map((c) => `(${c.map((i) => i + 1).join("\\,")})`).join("");
      say(says, `${all ? `${count(all, "round", "rounds")}, so far with $0, 1, 2, 3, 4$ heads: ${tally.map((t) => `$${t}$`).join(", ")}.` : "Four coins, all heads."} ${how === "walk" && last ? `Last move: $${move}$.` : ""}`);
    };
    const begin = () => ((x = [1, 1, 1, 1]), (tally = [0, 0, 0, 0, 0]), (last = null), draw());
    const go = (n) => () => (upto(n).forEach(step), draw());
    box.append(says, choice([["walk", "The walk"], ["throws", "Throw four coins"]], how, (v) => ((how = v), begin())), buttons([["One round", go(1)], ["A thousand rounds", go(1000)], ["Begin again", begin]]));
    begin();
  },

  minus(box) {
    let which = "domino", k = 2;
    const svg = picture(box, "0 0 640 255", "All kinds of colourings"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const F = X.FIGURES[which], all = X.colourings(F, k), minus = Math.abs(X.polynomial(F, -k));
      all.forEach(({ x, odd }, i) => {
        const g = group(svg, { transform: `translate(${80 * (i % 8)} ${85 * Math.floor(i / 8)})`, class: odd ? "kind kind--odd" : "kind" });
        S("rect", { x: 4, y: 4, width: 72, height: 76, rx: 7, class: "frame" }, g);
        x.forEach((c, j) => {
          const a = (2 * Math.PI * j) / F.n, [cx, cy] = which === "domino" ? [26 + 28 * j, 42] : which === "bag" ? [21 + 19 * j, 42] : [40 + 20 * Math.sin(a), 42 - 20 * Math.cos(a)];
          if (which === "domino") S("rect", { x: cx - 13, y: cy - 13, width: 26, height: 26, class: `bead bead--${c}` }, g);
          else S("circle", { cx, cy, r: 9, class: `bead bead--${c}` }, g);
        });
      });
      say(says, `$P(${k}) = ${all.length}$ ${all.length === 1 ? "kind" : "kinds"}. $P(-${k}) = ${X.polynomial(F, -k)}$. Without its sign this is $${minus}$, and ${minus === 1 ? "one frame is" : `$${minus}$ frames are`} not dashed.`);
    };
    box.append(says, choice(Object.entries(X.FIGURES).map(([id, F]) => [id, F.name]), which, (v) => ((which = v), draw())), choice([[1, "One colour"], [2, "Two"], [3, "Three"]], k, (v) => ((k = v), draw())));
    draw();
  },

  stay(box) {
    let which = "square";
    const svg = picture(box, "0 0 640 260", "How many moves leave how many places alone"), says = line(), more = el('<p class="quiet tally"></p>');
    const draw = () => {
      svg.replaceChildren();
      const G = X.GROUPS[which], f = G.moves.map(X.rests), N = G.moves.length;
      upto(9).forEach((v) => {
        const m = f.filter((x) => x === v).length, h = (190 * m) / N, cx = 60 + 65 * v;
        if (v <= G.n) label(svg, cx, 250, v, "small");
        if (!m) return;
        S("rect", { x: cx - 22, y: 225 - h, width: 44, height: h, class: `bar ${v ? "" : "bar--now"}` }, svg);
        label(svg, cx, 217 - h, m, "small");
      });
      S("line", { x1: 30, x2: 610, y1: 225, y2: 225, class: "edge" }, svg);
      const none = f.filter((x) => !x).length, squares = f.reduce((a, x) => a + x * x, 0) / N;
      say(says, `$${none}$ of $${N}$ moves leave no place alone. The law asks for at least the ${["", "", "half", "third", "fourth", "fifth", "sixth", "seventh", "eighth"][G.n]} part, $${N / G.n}$.`);
      say(more, `The mean of $f$ is $1$, the mean of $f^2$ is $${squares}$.`);
    };
    box.append(says, more, choice(Object.entries(X.GROUPS).map(([id, G]) => [id, G.name]), which, (v) => ((which = v), draw())));
    draw();
  },
};
