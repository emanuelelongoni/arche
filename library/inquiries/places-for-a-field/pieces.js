import { inline, el, S, picture, line, buttons, choice, slider } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
const RATIO = Math.SQRT2;

export const pieces = {
  dictionary(box) {
    let b = 2;
    const says = line(), out = el('<div class="dictionary__out"></div>');
    const draw = () => {
      const d = m.dictionary(b), bad = m.wrong(b).length > 0;
      out.replaceChildren(...d.map((v, a) => el(`<p><span>${inline(`$${m.word(a, "x")}$`)}</span><span class="dictionary__to${bad ? "" : " dictionary__to--good"}">${inline(`$${m.word(v, "y")}$`)}</span></p>`)));
      say(says, m.dictionarySays(b));
    };
    box.append(label("Ada's $x$ is called"), choice([0, 1, 2, 3, 4, 5, 6, 7].map((v) => [v, `$${m.word(v, "y")}$`]), b, (v) => ((b = v), draw())), says, out);
    draw();
  },

  strips(box) {
    let k = [1, 2], show = 0;
    const says = line(), row = el('<div class="strips__row"></div>'), pics = el('<div class="strips__pics"></div>'), art = picture(pics, "-4 -4 408 408", "The square and its rectangles"), dots = picture(pics, "0 0 300 300", "The solutions of the equation in the complex plane");
    const draw = () => {
      const s = m.real(k), r = s.length ? s[show % s.length] : 0;
      art.replaceChildren(), dots.replaceChildren();
      S("rect", { x: 0, y: 0, width: 400, height: 400, class: "strips__ground" }, art);
      if (r) for (const [x, y, w, h] of m.tiles(k.map((c) => [c, 1]), r)) S("rect", { x: 400 * x, y: 400 * y, width: 400 * w, height: 400 * h, class: `strips__tile strips__tile--${h > w ? "up" : "across"}` }, art);
      S("line", { x1: 0, x2: 300, y1: 150, y2: 150, class: "strips__axis" }, dots), S("line", { x1: 100, x2: 100, y1: 0, y2: 300, class: "strips__axis strips__axis--main" }, dots);
      text({ x: 92, y: 20, class: "strips__name strips__name--end" }, "0", dots);
      const all = m.roots(m.equation(k)), far = Math.max(1, ...all.map(([p, q]) => Math.max(Math.abs(p) / 1.8, Math.abs(q) / 1.35)));
      for (const [p, q] of all) S("circle", { cx: 100 + (100 * p) / far, cy: 150 - (100 * q) / far, r: 8, class: `strips__root${q ? "" : " strips__root--real"}` }, dots);
      say(says, m.stripsSay(k, show));
    };
    const names = ["Upright", "Across", "Upright", "Across"];
    const lots = () => {
      row.replaceChildren(...k.map((c, i) => slider(`${names[i]}: ${c}`, 1, 6, 1, c, (v) => {
        k[i] = v, show = 0;
        row.children[i].querySelector("span").textContent = `${names[i]}: ${v}`;
        draw();
      })));
    };
    box.append(label("How many lots"), choice([1, 2, 3, 4].map((n) => [n, `${n}`]), 2, (n) => ((k = Array.from({ length: n }, (_, i) => k[i] ?? 1)), (show = 0), lots(), draw())), row, buttons([["Draw the next shape", () => (show++, draw())]]), says, pics, label("The dots are all solutions, the gold ones are real. The upright line passes through $0$."));
    lots(), draw();
  },

  cuts(box) {
    let h = 1;
    const says = line(), art = picture(box, "-4 -4 408 408", "The square and its rectangles");
    const draw = () => {
      const c = m.cuts(h);
      art.replaceChildren();
      S("rect", { x: 0, y: 0, width: 400, height: 400, class: "cuts__ground" }, art);
      if (c) for (const [x, y, w, t] of m.tiles(c, h / 2 + RATIO)) S("rect", { x: 400 * x, y: 400 * y, width: 400 * w, height: 400 * t, class: "cuts__tile" }, art);
      say(says, m.cutsSay(h));
    };
    box.prepend(slider("$q$", 0, 8, 1, h, (v) => ((h = v), draw())), says);
    draw();
  },

  quadrant(box) {
    let k = 3;
    const says = line(), art = picture(box, "0 0 600 420", "Numbers drawn by their two values, with the rays of two squares");
    const draw = () => {
      art.replaceChildren();
      const at = ([x, y]) => [50 + 90 * x, 380 - 90 * y];
      const [a, b] = [m.square(k, 1), m.square(k, -1)], long = ([x, y]) => { const f = 20 / Math.hypot(x, y); return at([x * f, y * f]); };
      const [p, q] = [long(a), long(b)];
      S("path", { d: `M50 380L${p}L${q}Z`, class: "quadrant__between" }, art);
      for (const e of [p, q]) S("line", { x1: 50, y1: 380, x2: e[0], y2: e[1], class: "quadrant__ray" }, art);
      S("line", { x1: 0, x2: 600, y1: 380, y2: 380, class: "quadrant__axis" }, art), S("line", { x1: 50, x2: 50, y1: 0, y2: 420, class: "quadrant__axis" }, art);
      const [u, v] = at(m.TARGET);
      S("circle", { cx: u, cy: v, r: 9, class: `quadrant__target${m.between(k) ? " quadrant__target--in" : ""}` }, art);
      text({ x: u + 14, y: v - 12, class: "quadrant__name" }, "3 + √2", art);
      say(says, m.quadrantSays(k));
    };
    box.prepend(slider("$t$", 1, 48, 1, k, (v) => ((k = v), draw())), says);
    box.append(label("To the right: the value with $\\sqrt2$. Upwards: the value with $-\\sqrt2$."));
    draw();
  },

  window(box) {
    let i = 0;
    const says = line(), art = picture(box, "0 0 800 400", "The posts on the line, and the points of the grid with the band");
    const draw = () => {
      art.replaceChildren();
      const [a0, b0] = m.POSTS[i], here = a0 + b0 * RATIO, X = (u) => 200 + 44 * (u - here), Y = (v) => 270 - 90 * v;
      S("rect", { x: 0, y: Y(1), width: 800, height: 90, class: "window__band" }, art);
      S("line", { x1: 0, x2: 800, y1: 70, y2: 70, class: "window__line" }, art);
      for (let b = b0 - 8; b <= b0 + 8; b++) for (let a = a0 - 14; a <= a0 + 20; a++) {
        const u = a + b * RATIO, v = a - b * RATIO;
        if (X(u) < -5 || X(u) > 805 || Y(v) < 110 || Y(v) > 395) continue;
        const inside = v >= -1e-9 && v < 1 - 1e-9, on = a === a0 && b === b0;
        S("circle", { cx: X(u), cy: Y(v), r: on ? 10 : 6, class: `window__dot${inside ? " window__dot--in" : ""}${on ? " window__dot--on" : ""}` }, art);
        if (!inside) continue;
        S("line", { x1: X(u), x2: X(u), y1: 70, y2: Y(v), class: "window__drop" }, art);
        S("rect", { x: X(u) - 4, y: 42, width: 8, height: 28, class: `window__post${on ? " window__post--on" : ""}` }, art);
      }
      say(says, m.windowSays(i));
    };
    box.prepend(buttons([["Next post", () => ((i = Math.min(i + 1, 380)), draw())], ["Ten posts on", () => ((i = Math.min(i + 10, 380)), draw())], ["Back to the start", () => ((i = 0), draw())]]), says);
    box.append(label("Upwards in the lower picture: the value in the other place. The band reaches from $0$ to $1$."));
    draw();
  },
};
