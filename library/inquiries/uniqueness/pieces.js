import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  forms(box) {
    let P = m.PAIRS[0], a, b, r;
    const says = line(), sheet = el('<div class="forms"><p class="forms__a"></p><p class="forms__b"></p></div>');
    const draw = () => { sheet.children[0].textContent = m.print(a); sheet.children[1].textContent = m.print(b); say(says, m.formSays(r)); };
    const begin = () => { ({ a, b } = P); r = null; draw(); };
    const next = () => { if (r?.end) return; r = m.step(a, b); if (!r.end) ({ a, b } = r); draw(); };
    box.append(choice(m.PAIRS.map((p) => [p, p.name]), P, (p) => ((P = p), begin())), buttons([["Next step", next], ["From the beginning", begin]]), says, sheet);
    begin();
  },

  lists(box) {
    const at = [[0, 0, 1, 2], [0, 0, 1, 2]], says = line(), art = picture(box, "0 0 640 330", "People on the left, clubs on the right, towns in the middle"), rows = el('<p class="lists__rows"></p>');
    const Y = (i) => 45 + 80 * i, T = (t) => 65 + 100 * t;
    const draw = () => {
      const had = focused(box)?.dataset?.key;
      art.replaceChildren();
      at.forEach((list, side) => list.forEach((t, i) => S("line", { x1: side ? 500 : 140, y1: Y(i), x2: side ? 372 : 268, y2: T(t), class: `lists__line lists__line--${t}` }, art)));
      m.TOWNS.forEach((n, t) => { S("rect", { x: 268, y: T(t) - 24, width: 104, height: 48, rx: 24, class: `lists__town lists__town--${t}` }, art); text({ x: 320, y: T(t) + 8, class: "lists__in" }, n, art); });
      [m.PEOPLE, m.CLUBS].forEach((names, side) => names.forEach((n, i) => {
        const x = side ? 500 : 10, key = `${side} ${i}`, g = S("g", { "data-key": key }, art);
        S("rect", { x, y: Y(i) - 26, width: 130, height: 52, rx: 8, class: "lists__box" }, g);
        text({ x: x + 65, y: Y(i) + 8, class: "lists__name" }, n, g);
        press(g, `${n}, ${m.TOWNS[at[side][i]]}`, () => ((at[side][i] = (at[side][i] + 1) % 3), draw()));
        if (had === key) g.focus();
      }));
      const J = m.join(...at);
      rows.textContent = J.length ? J.map(([i, j]) => `${m.PEOPLE[i]} and ${m.CLUBS[j]}`).join(", ") : "No row.";
      say(says, m.joinSays(...at));
    };
    box.prepend(says);
    box.append(rows);
    draw();
  },

  weights(box) {
    let f = m.FUNCTIONS[0][1], p = 0.5, n = 1;
    const says = line(), art = picture(box, "0 0 640 360", "The function, its pieces and their weights");
    const X = (x) => 20 + 600 * x, Y = (y) => 290 - 260 * y;
    const draw = () => {
      const c = m.cut(f, p, n), top = Math.max(...c.map((q) => q.weight));
      art.replaceChildren();
      for (const q of c) {
        S("rect", { x: X(q.x), y: Y(q.high), width: 600 * q.w, height: Math.max(1, 260 * (q.high - q.low)), class: "weights__box" }, art);
        S("rect", { x: X(q.x), y: 305, width: 600 * q.w, height: 40, class: "weights__bar", style: `fill-opacity:${(q.weight / top).toFixed(3)}` }, art);
      }
      S("path", { d: `M${Array.from({ length: 121 }, (_, i) => `${X(i / 120).toFixed(1)} ${Y(f(i / 120)).toFixed(1)}`).join("L")}`, class: "weights__f" }, art);
      S("rect", { x: 20, y: 305, width: 600, height: 40, class: "weights__frame" }, art);
      say(says, m.weightSays(c));
    };
    box.prepend(choice(m.FUNCTIONS.map(([name, g]) => [g, `$${name}$`]), f, (g) => ((f = g), draw())), slider("$p$", 0, 1, 0.05, p, (v) => ((p = v), draw())), slider("Steps", 0, 8, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  strip(box) {
    let n = 1, a = 120;
    const says = line(), art = picture(box, "0 0 640 400", "The strip from the side");
    const draw = () => {
      const P = m.strip(n, a), xs = P.map((q) => q[0]), ys = P.map((q) => q[1]), x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
      const k = Math.min(590 / Math.max(x1 - x0, 1e-9), 350 / Math.max(y1 - y0, 1e-9), 420), at = ([x, y]) => [320 + k * (x - (x0 + x1) / 2), 200 - k * (y - (y0 + y1) / 2)].map((v) => v.toFixed(1));
      art.replaceChildren();
      S("path", { d: `M${P.map((q) => at(q).join(" ")).join("L")}`, class: "strip__path", style: `stroke-width:${n < 5 ? 6 : n < 8 ? 4 : 2.5}` }, art);
      const [x, y] = at(P[0]);
      S("circle", { cx: x, cy: y, r: 8, class: "strip__start" }, art);
      if (n < 5) P.slice(1, -1).forEach((q, i) => { const [cx, cy] = at(q); S("circle", { cx, cy, r: 7, class: `strip__${m.crease(i + 1)}` }, art); });
      say(says, m.stripSays(n, a));
    };
    box.prepend(slider("Folds", 1, 11, 1, n, (v) => ((n = v), draw())), slider("Angle", 90, 180, 5, a, (v) => ((a = v), draw())), says);
    draw();
  },

  twins(box) {
    let pairs = [], last = null;
    const L = m.tossed(3), R = m.tossed(7), says = line(), art = picture(box, "0 0 700 380", "The matched points of both networks"), list = el('<p class="twins__list"></p>');
    const draw = () => {
      art.replaceChildren();
      const N = Math.max(pairs.length, 1);
      [[175, L, 0], [525, R, 1]].forEach(([cx, near, side]) => {
        const at = (i) => [cx + 125 * Math.sin((2 * Math.PI * i) / N), 190 - 125 * Math.cos((2 * Math.PI * i) / N)];
        pairs.forEach((p, i) => pairs.forEach((q, j) => { if (i < j && near(p[side], q[side])) { const [x1, y1] = at(i), [x2, y2] = at(j); S("line", { x1, y1, x2, y2, class: "twins__line" }, art); } }));
        pairs.forEach((p, i) => { const [x, y] = at(i); S("circle", { cx: x, cy: y, r: 31, class: i === pairs.length - 1 ? "twins__dot twins__dot--new" : "twins__dot" }, art); text({ x, y: y + 8, class: "twins__n" }, p[side], art); });
      });
      list.textContent = pairs.length ? `Pairs: ${pairs.map((p) => p.join(" and ")).join(", ")}` : "";
      say(says, pairs.length === 8 ? `${m.twinSays(pairs, last)} It could go on like this.` : m.twinSays(pairs, last));
    };
    const next = (side) => () => { if (pairs.length < 8) { const p = m.partner(side ? R : L, side ? L : R, pairs, side); pairs.push(p); last = [p, side]; } draw(); };
    box.prepend(buttons([["Next from the left", next(0)], ["Next from the right", next(1)], ["Begin again", () => ((pairs = []), (last = null), draw())]]), says);
    box.append(list);
    draw();
  },
};
