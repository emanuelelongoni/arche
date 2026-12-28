import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  seams(box) {
    let n = 6, x = 10, sign = 1;
    const says = line(), out = el('<div class="seams__out"></div>');
    const draw = () => {
      out.replaceChildren(...m.seams(n, sign).map((c) => {
        const v = m.value(c, x), p = m.product(m.primes(v));
        return el(`<p>${inline(`$${m.show(c)}$`)}<span>${inline(`$${v}${p === String(v) ? "" : ` = ${p}`}$`)}</span></p>`);
      }));
      say(says, m.seamsSay(n, x, sign));
    };
    box.append(slider("Exponent", 1, 12, 1, n, (v) => ((n = v), draw())), choice([[1, "$X^n + 1$"], [-1, "$X^n - 1$"]], sign, (v) => ((sign = v), draw())), choice([[2, "$X = 2$"], [3, "$X = 3$"], [10, "$X = 10$"]], x, (v) => ((x = v), draw())), says, out);
    draw();
  },

  plusone(box) {
    let f = m.PLUS[0], at = 32;
    const says = line(), art = picture(box, "0 0 800 440", "The numbers from 1 to 100");
    art.removeAttribute("role");
    const cells = Array.from({ length: 100 }, (_, i) => {
      const g = S("g", {}, art), x = 40 * (i % 20), y = 88 * Math.floor(i / 20);
      S("rect", { x: x + 2, y: y + 2, width: 36, height: 84, rx: 5 }, g), text({ x: x + 20, y: y + 51 }, i + 1, g);
      press(g, `X = ${i + 1}`, () => ((at = i + 1), draw()));
      return g;
    });
    const draw = () => {
      cells.forEach((g, i) => g.setAttribute("class", `press plusone__cell plusone__cell--${m.kind(f.a, i + 1)}${i + 1 === at ? " plusone__cell--at" : ""}`));
      say(says, m.plusSays(f.a, at));
    };
    box.prepend(choice(m.PLUS.map((v) => [v, `$${v.name}$`]), f, (v) => ((f = v), draw())), says);
    box.append(label("Dark: a prime. Gold: the seam is open. Press a number."));
    draw();
  },

  breaks(box) {
    let f = m.FAMILIES[0];
    const says = line(), art = picture(box, "0 0 680 330", "The values of t from -50 to 50, and those at which the polynomial comes apart");
    const draw = () => {
      art.replaceChildren();
      m.RANGE.forEach((t, i) => {
        const x = 40 * (i % 17), y = 55 * Math.floor(i / 17), on = f.at(t);
        S("rect", { x: x + 2, y: y + 2, width: 36, height: 50, rx: 5, class: `breaks__cell${on ? " breaks__cell--on" : ""}` }, art), text({ x: x + 20, y: y + 34, class: "breaks__name" }, String(t).replace("-", "−"), art);
      });
      say(says, m.breakSays(f));
    };
    box.prepend(choice(m.FAMILIES.map((v) => [v, `$${v.name}$`]), f, (v) => ((f = v), draw())), says);
    draw();
  },

  grid(box) {
    let N = 8, r = 2;
    const says = line(), art = picture(box, "0 0 600 600", "The square of the pairs b, c, with the polynomials that come apart");
    const draw = () => {
      art.replaceChildren();
      const w = 600 / (2 * N + 1);
      S("rect", { x: 0, y: 0, width: 600, height: 600, class: "grid__ground" }, art);
      for (let b = -N; b <= N; b++) for (let c = -N; c <= N; c++) if (m.apart(b, c)) S("rect", { x: (b + N) * w + w * 0.08, y: (N - c) * w + w * 0.08, width: w * 0.84, height: w * 0.84, rx: w * 0.15, class: `grid__cell${c === -r * b - r * r ? " grid__cell--line" : ""}` }, art);
      S("line", { x1: 0, x2: 600, y1: 300, y2: 300, class: "grid__axis" }, art), S("line", { x1: 300, x2: 300, y1: 0, y2: 600, class: "grid__axis" }, art);
      say(says, `${m.gridSays(N)} Gold: those with the zero $${r}$.`);
    };
    box.prepend(slider("$N$", 4, 25, 1, N, (v) => ((N = v), draw())), slider("Zero", -5, 5, 1, r, (v) => ((r = v), draw())), says);
    box.append(label("To the right: $b$. Upwards: $c$. In the middle both are $0$."));
    draw();
  },

  arrows(box) {
    let s = m.SHAPES[0], take = [];
    const says = line(), sliders = el('<div class="arrows__sliders"></div>'), art = picture(box, "0 0 800 330", "The outline, and the ways of the two heaps of arrows");
    const path = (w, x, cls, whole) => {
      const X = w.map((p) => p[0]), Y = w.map((p) => p[1]), at = ([u, v]) => [x + 34 * (u - Math.min(...X)), 300 - 34 * (v - Math.min(...Y))];
      if (whole) for (let i = Math.min(...X); i <= Math.max(...X); i++) for (let j = Math.min(...Y); j <= Math.max(...Y); j++) S("circle", { cx: at([i, j])[0], cy: at([i, j])[1], r: 3.5, class: "arrows__dot" }, art);
      S("polyline", { points: w.map(at).join(" "), class: `arrows__way ${cls}` }, art);
      const [a, b] = [at(w[0]), at(w.at(-1))];
      S("circle", { cx: a[0], cy: a[1], r: 9, class: "arrows__end" }, art);
      if (a[0] !== b[0] || a[1] !== b[1]) S("circle", { cx: b[0], cy: b[1], r: 9, class: "arrows__end arrows__end--open" }, art);
    };
    const draw = () => {
      art.replaceChildren();
      const a = m.arrows(s.corners);
      path([...s.corners, s.corners[0]], 30, "arrows__way--whole", true);
      path(m.way(a, take), 300, "arrows__way--first"), path(m.way(a, a.map((k, i) => k[2] - take[i])), 570, "arrows__way--second");
      say(says, m.arrowsSay(s, take));
    };
    const start = () => {
      const a = m.arrows(s.corners);
      take = a.map(() => 0);
      sliders.replaceChildren(...a.map(([u, v, n], i) => slider(`$(${u}, ${v})$`, 0, n, 1, 0, (k) => ((take[i] = k), draw()))));
      draw();
    };
    box.prepend(label("Shape"), choice(m.SHAPES.map((v) => [v, v.name]), s, (v) => ((s = v), start())), sliders, says);
    box.append(label("From left to right: the outline, the way of the first heap, the way of the second. An empty circle marks an end that has not come back."));
    start();
  },

  pencil(box) {
    let k = 2;
    const says = line(), art = picture(box, "0 0 800 560", "The parabola and a second curve through the same four points"), at = (x, y) => `${(400 + 88 * x).toFixed(1)} ${(430 - 34 * y).toFixed(1)}`;
    const draw = () => {
      art.replaceChildren();
      S("line", { x1: 0, x2: 800, y1: 430, y2: 430, class: "pencil__axis" }, art), S("line", { x1: 400, x2: 400, y1: 0, y2: 560, class: "pencil__axis" }, art);
      S("path", { d: `M${Array.from({ length: 151 }, (_, i) => (i - 75) / 20).map((x) => at(x, x * x)).join("L")}`, class: "pencil__fixed" }, art);
      const xs = [...Array.from({ length: 921 }, (_, i) => (i - 460) / 100), ...m.ends(k)].sort((a, b) => a - b);
      for (const s of [0, 1]) {
        let d = "", on = false;
        for (const x of xs) {
          const y = m.under(k, x)?.[s], fits = y !== undefined && y > -30 && y < 40;
          if (fits) d += `${on ? "L" : "M"}${at(x, y)}`;
          on = fits;
        }
        S("path", { d, class: `pencil__curve${m.LINES[k] ? " pencil__curve--lines" : ""}` }, art);
      }
      for (const x of m.SOLUTIONS) S("circle", { cx: 400 + 88 * x, cy: 430 - 34 * x * x, r: 11, class: "pencil__point" }, art);
      say(says, m.pencilSays(k));
    };
    box.prepend(slider("$m$", -11, 5, 0.5, k, (v) => ((k = v), draw())), says);
    box.append(label("Pale: the parabola $y = x^2$. The four points stay where they are."));
    draw();
  },

  tables(box) {
    let t = m.TABLES[0];
    const says = line(), out = el('<div class="tables__out"></div>');
    const fresh = () => {
      const v = [];
      while (v.length < t.letters) {
        const a = 1 + Math.floor(Math.random() * 9);
        if (!t.different || !v.includes(a)) v.push(a);
      }
      const rows = t.make(v);
      out.style.setProperty("--n", rows.length);
      out.replaceChildren(...rows.flat().map((a) => el(`<span>${String(a).replace("-", "−")}</span>`)));
      say(says, m.tableSays(t, v));
    };
    box.append(label("Kind of table"), choice(m.TABLES.map((k) => [k, k.name]), t, (k) => ((t = k), fresh())), buttons([["Other numbers", fresh]]), says, out);
    fresh();
  },
};
