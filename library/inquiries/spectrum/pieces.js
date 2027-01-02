import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  colour(box) {
    const red = new Set([0]), says = line(), grid = el('<div class="colour"></div>');
    const keys = Array.from({ length: m.TOP + 1 }, (_, n) => { const b = el(`<button type="button" aria-pressed="false">${n}</button>`); b.addEventListener("click", () => { red.has(n) ? red.delete(n) : red.add(n); draw(); }); grid.append(b); return b; });
    const draw = () => { keys.forEach((b, n) => b.setAttribute("aria-pressed", String(red.has(n)))); say(says, m.colourSays(red)); };
    box.prepend(buttons([["Begin again", () => { red.clear(); red.add(0); draw(); }]]), says);
    box.append(grid);
    draw();
  },

  shapes(box) {
    let i = 0, k = null;
    const says = line(), art = picture(box, "0 0 560 300", "A shape with three dots"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const [, dots, links] = m.SHAPES[i], at = ([x, f]) => [140 + 140 * x, 250 - 100 * f];
      for (const [a, b] of links) { const [x1, y1] = at(dots[a]), [x2, y2] = at(dots[b]); S("line", { x1, y1, x2, y2, class: "shapes__line" }, g); }
      dots.forEach((d, j) => { const [cx, cy] = at(d), p = S("g", { class: j === k ? "is-on" : "" }, g); S("circle", { cx, cy, r: 24, class: "shapes__dot" }, p); if (m.SHAPES[i][3]) press(p, `Dot ${j + 1}`, () => ((k = j), draw())); });
      say(says, m.shapeSays(i, k));
    };
    box.prepend(choice(m.SHAPES.map((_, j) => [j, `Shape ${j + 1}`]), i, (j) => ((i = j), (k = null), draw())), says);
    draw();
  },

  network(box) {
    const links = [[true, true, false], [false, true, true], [false, false, false]], values = [1.1, -0.7, 0.6], wild = [0.35, -0.4, 0.8];
    const says = line(), art = picture(box, "0 0 700 450", "Lines below, stations above, and one element of the ring"), g = S("g", {}, art);
    const X = [130, 350, 570], keys = [];
    for (let a = 0; a < 3; a++) for (let s = 0; s < 3; s++) { const o = S("g", {}, art), k = S("g", {}, o), t = 0.25; o.prepend(S("line", { x1: X[a], y1: 200, x2: X[s], y2: 40, class: "network__edge" }, o)); S("circle", { cx: X[a] + t * (X[s] - X[a]), cy: 200 - t * 160, r: 24, class: "network__knob" }, k); press(k, `Line ${a + 1}, station ${s + 1}`, () => { links[a][s] = !links[a][s]; draw(); }); keys.push([o, a, s]); }
    const top = S("g", {}, art);
    const draw = () => {
      g.replaceChildren(), top.replaceChildren();
      keys.forEach(([k, a, s]) => k.classList.toggle("is-on", links[a][s]));
      X.forEach((x, s) => { const used = links.some((l) => l[s]); S("circle", { cx: x, cy: 40, r: 20, class: `network__station${used ? "" : " is-idle"}` }, top); text({ x, y: 48, class: "network__name" }, "ABC"[s], top); });
      X.forEach((x) => S("circle", { cx: x, cy: 208, r: 13, class: "network__line" }, top));
      const f = m.element(links, values, wild);
      X.forEach((x0, a) => {
        const at = (x, y) => [x0 - 90 + (x - 0.4) * (180 / 3.2), 342 - 34 * y];
        S("rect", { x: x0 - 95, y: 237, width: 190, height: 205, rx: 6, class: "network__paper" }, g);
        const [ax, ay] = at(0.4, 0), [bx] = at(3.6, 0); S("line", { x1: ax, y1: ay, x2: bx, y2: ay, class: "network__axis" }, g);
        let d = ""; for (let i = 0; i <= 64; i++) { const x = 0.4 + i * 0.05, [u, v] = at(x, Math.max(-2.8, Math.min(2.9, f[a](x)))); d += `${i ? "L" : "M"}${u.toFixed(1)} ${v.toFixed(1)}`; }
        S("path", { d, class: "network__graph" }, g);
        links[a].forEach((on, s) => { if (!on) return; const [u, v] = at(s + 1, values[s]); S("circle", { cx: u, cy: v, r: 11, class: "network__value" }, g); text({ x: u, y: v + 5.5, class: "network__mark" }, "ABC"[s], g); });
      });
      say(says, m.netSays(links));
    };
    box.prepend(says);
    draw();
  },

  collapse(box) {
    let pair = [12, 10], k = 0, b = 0;
    const says = line(), draw = () => say(says, m.collapseSays(...pair, k, b));
    box.append(choice([[[12, 10], "$12$ and $10$"], [[35, 6], "$35$ and $6$"], [[72, 30], "$72$ and $30$"], [[50, 20], "$50$ and $20$"]], pair, (p) => ((pair = p), draw())), slider("$m$", 0, 4, 1, k, (v) => ((k = v), draw())), slider("$b$", -12, 12, 1, b, (v) => ((b = v), draw())), says);
    draw();
  },

  tail(box) {
    const bits = [1, 0, 1, 1, 0, 1, 0, 1]; let end = 1;
    const says = line(), art = picture(box, "0 0 700 190", "Places one after the other, and one at the end"), g = S("g", {}, art);
    const P = [42, 124, 200, 270, 334, 392, 444, 490], R = [34, 33, 31, 29, 27, 25, 23, 21], X = (i) => (i < 8 ? P[i] : 640 - 120 / (1 + (i - 8) * 0.35));
    const draw = () => {
      g.replaceChildren();
      S("line", { x1: 40, y1: 100, x2: 660, y2: 100, class: "tail__axis" }, g);
      for (let i = 60; i >= 8; i--) S("circle", { cx: X(i), cy: 100, r: Math.max(2, 13 / (1 + (i - 8) * 0.3)), class: `tail__dot ${end ? "" : "is-red"}` }, g);
      bits.forEach((v, i) => { const p = S("g", { class: v ? "" : "is-red" }, g), r = R[i]; S("circle", { cx: X(i), cy: 100, r, class: "tail__dot" }, p); text({ x: X(i), y: 100 + r * 0.33, class: "tail__num", "font-size": r }, v, p); press(p, `Place ${i + 1}`, () => { bits[i] = 1 - bits[i]; draw(); }); });
      const p = S("g", { class: end ? "" : "is-red" }, g); S("circle", { cx: 666, cy: 100, r: 22, class: "tail__dot tail__end" }, p); text({ x: 666, y: 108, class: "tail__num", "font-size": 24 }, end, p); press(p, "The end", () => { end = 1 - end; draw(); });
      say(says, m.seqSays(bits, end));
    };
    box.prepend(says);
    draw();
  },
};
