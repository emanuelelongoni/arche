import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const note = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  digits(box) {
    let i = 0, n = 6;
    const says = line(), out = el('<div class="digits__out"></div>');
    const draw = () => {
      const same = m.common(i, n);
      out.replaceChildren(...[0, 1].map((side) => {
        const [w, f] = m.shown(i, side, n), row = el(`<div class="digits__row"><p class="digits__what">${inline(m.SENTENCES[i][side])}</p><p class="digits__number"></p></div>`);
        row.lastChild.append(w, ...[...f].map((c, k) => { const b = el(`<b class="digits__one${k === same ? " digits__one--off" : ""}"></b>`); b.textContent = c; return b; }));
        return row;
      }));
      say(says, m.digitsSay(i, n));
    };
    box.append(choice([[0, "The first sentence"], [1, "The second sentence"]], i, (v) => ((i = v), draw())), slider("Digits", 1, 30, 1, n, (v) => ((n = v), draw())), says, out);
    draw();
  },

  cancel(box) {
    const k = [3, -2, 0];
    let best = [...k];
    const says = line(), names = ["x", "y", "z"], unit = [1, Math.SQRT2, Math.sqrt(5)];
    const row = el('<div class="cancel__row"></div>'), art = picture(box, "0 0 800 150", "Three steps one after the other on a line");
    const draw = () => {
      if (k.some(Boolean) && Math.abs(m.total(k)) < Math.abs(m.total(best))) best = [...k];
      art.replaceChildren();
      const X = (v) => 400 + 5.5 * v;
      S("line", { x1: 0, x2: 800, y1: 20, y2: 20, class: "cancel__axis" }, art), S("line", { x1: 400, x2: 400, y1: 8, y2: 146, class: "cancel__zero" }, art);
      let at = 0;
      k.forEach((c, i) => {
        const to = at + c * unit[i], y = 48 + 36 * i;
        S("rect", { x: Math.min(X(at), X(to)), y: y - 9, width: Math.max(2, Math.abs(X(to) - X(at))), height: 18, class: `cancel__bar cancel__bar--${i}` }, art);
        S("line", { x1: X(to), x2: X(to), y1: y, y2: i < 2 ? y + 36 : 20, class: "cancel__drop" }, art);
        at = to;
      });
      S("circle", { cx: X(at), cy: 20, r: 8, class: "cancel__end" }, art);
      say(says, m.cancelSays(k, best));
    };
    k.forEach((c, i) => {
      const s = slider(`$${names[i]} = ${c}$`, -15, 15, 1, c, (v) => { k[i] = v; say(s.querySelector("span"), `$${names[i]} = ${v}$`); draw(); });
      row.append(s);
    });
    box.prepend(row, says);
    box.append(label("From $0$ first $x$ steps of length $1$, then $y$ of length $\\sqrt2$, then $z$ of length $\\sqrt5$. The gold point is the sum."));
    draw();
  },

  scales(box) {
    const n = [2, 3, 1, 5], says = line(), row = el('<div class="scales__row"></div>'), art = picture(box, "0 0 800 170", "Scales with two roots on each side");
    const draw = () => {
      const [a, b, c, d] = n.map(Math.sqrt), v = a + b - c - d, tilt = Math.sign(v) * Math.min(26, 26 * Math.abs(v) ** 0.35);
      art.replaceChildren();
      S("path", { d: "M400 60L372 165H428Z", class: "scales__foot" }, art), S("line", { x1: 90, x2: 710, y1: 60 + tilt, y2: 60 - tilt, class: "scales__beam" }, art);
      [[90, [a, b], [n[0], n[1]], tilt], [710, [c, d], [n[2], n[3]], -tilt]].forEach(([x, w, t, s]) => {
        let at = x - (w[0] + w[1]) * 6;
        w.forEach((r, i) => {
          S("rect", { x: at, y: 50 + s, width: 12 * r, height: 20, class: `scales__weight scales__weight--${i}` }, art);
          at += 12 * r;
        });
        note({ x: x < 400 ? 4 : 796, y: 120 + s, class: `scales__name${x < 400 ? "" : " scales__name--end"}` }, `√${t[0]} + √${t[1]}`, art);
      });
      say(says, m.scalesSay(n));
    };
    n.forEach((v, i) => {
      const side = i < 2 ? "Left" : "Right", s = slider(`${side}: $\\sqrt{${v}}$`, 1, 50, 1, v, (w) => { n[i] = w; say(s.querySelector("span"), `${side}: $\\sqrt{${w}}$`); draw(); });
      row.append(s);
    });
    box.prepend(row, says);
    draw();
  },

  nested(box) {
    let a = 4, b = 9;
    const says = line(), art = picture(box, "0 0 800 430", "A rectangle whose sides have the sum a and whose area is a quarter of b");
    const draw = () => {
      art.replaceChildren();
      const s = m.sides(a, b), U = 62;
      for (let i = 0; i <= 12; i++) S("line", { x1: 20 + i * U, x2: 20 + i * U, y1: 15, y2: 15 + 6 * U, class: "nested__grid" }, art);
      for (let i = 0; i <= 6; i++) S("line", { y1: 15 + i * U, y2: 15 + i * U, x1: 20, x2: 20 + 12 * U, class: "nested__grid" }, art);
      if (s) {
        S("rect", { x: 20, y: 15, width: s[0] * U, height: Math.max(1, s[1] * U), class: `nested__sheet${Number.isInteger(Math.sqrt(a * a - b)) ? " nested__sheet--good" : ""}` }, art);
        note({ x: 20 + (s[0] * U) / 2, y: 32 + s[1] * U, class: "nested__name" }, "x", art), note({ x: 30 + s[0] * U, y: 24 + (s[1] * U) / 2, class: "nested__name" }, "y", art);
      }
      say(says, m.nestedSays(a, b));
    };
    const A = slider(`$a = ${a}$`, 1, 12, 1, a, (v) => ((a = v), say(A.querySelector("span"), `$a = ${v}$`), draw())), B = slider(`$b = ${b}$`, 1, 144, 1, b, (v) => ((b = v), say(B.querySelector("span"), `$b = ${v}$`), draw()));
    const step = buttons([["$b$ less by one", () => move(-1)], ["$b$ more by one", () => move(1)]]);
    const move = (d) => { b = Math.min(144, Math.max(1, b + d)); B.querySelector("input").value = b; B.querySelector("input").dispatchEvent(new Event("input", { bubbles: true })); };
    box.prepend(A, B, step, says);
    draw();
  },

  recover(box) {
    let u = 1, v = -3;
    const says = line(), out = el('<p class="recover__test quiet"></p>'), c = Math.cbrt(2);
    const draw = () => {
      say(says, m.recoverSays(u, v));
      const s = m.back(u, v), b = u * c + v * c * c, f = (x) => x.toFixed(6).replace("-", "−");
      say(out, s ? `With numbers: $b = ${f(b)}$, and the way back gives $${f((s[0][0] + s[0][1] * b + s[0][2] * b * b) / s[1])}$.` : "With numbers: $b = 0$.");
    };
    const A = slider("Times $a$", -5, 5, 1, u, (x) => ((u = x), draw())), B = slider("Times $a^2$", -5, 5, 1, v, (x) => ((v = x), draw()));
    box.append(A, B, says, out);
    draw();
  },

  marks(box) {
    let r = 0, on = [[0, 2], [0], [0], [0]];
    const says = line(), art = picture(box, "0 0 640 640", "The ring with its places"), row = el('<div class="marks__row"></div>');
    const draw = () => {
      const [n, k] = m.RINGS[r], spot = focused(art)?.getAttribute?.("data-place");
      art.replaceChildren();
      const at = (i, R = 270) => [320 + R * Math.sin((2 * Math.PI * i) / n), 320 - R * Math.cos((2 * Math.PI * i) / n)];
      S("circle", { cx: 320, cy: 320, r: 270, class: "marks__ring" }, art);
      on[r].forEach((i, a) => on[r].slice(a + 1).forEach((j) => { const [p, q] = [at(i), at(j)]; S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "marks__chord" }, art); }));
      for (let i = 0; i < n; i++) {
        const [x, y] = at(i), set = on[r].includes(i), g = S("g", { class: `marks__place${set ? " marks__place--on" : ""}`, "data-place": i, "aria-pressed": set }, art);
        S("circle", { cx: x, cy: y, r: Math.min(34, 800 / n), class: "marks__dot" }, g), note({ x, y: y + 6, class: "marks__name" }, i, g);
        press(g, `Place ${i}${set ? ", marked" : ""}`, () => { on[r] = set ? on[r].filter((j) => j !== i) : on[r].length < k ? [...on[r], i] : on[r]; draw(); });
        if (spot === `${i}`) g.focus();
      }
      row.replaceChildren(...m.distances(n, on[r]).map((c, i) => { const b = el(`<span class="marks__cell marks__cell--${Math.min(c, 2)}"></span>`); b.textContent = i + 1; return b; }));
      say(says, m.marksSay(n, k, on[r]));
    };
    const clear = buttons([["Take all marks away", () => ((on[r] = []), draw())]]);
    box.prepend(choice(m.RINGS.map(([n], i) => [i, `$${n}$ places`]), r, (v) => ((r = v), draw())), clear, says);
    box.append(label("The distances. Filled: once. Gold: more than once."), row);
    draw();
  },
};
