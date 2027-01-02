import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
const NAMES = ["is-red", "is-green", "is-blue"];

export const pieces = {
  five(box) {
    let e = 0.5, f = 0.5, k = 0.5;
    const says = line(), art = picture(box, "0 0 520 520", "A square cut into five triangles"), g = S("g", {}, art), at = ([x, y]) => [20 + 480 * x, 500 - 480 * y];
    const draw = () => {
      g.replaceChildren();
      const A = [0, 0], B = [1, 0], C = [1, 1], D = [0, 1], E = [e, 0], F = [1, f], M = [k, 1 + k * (f - 1)], a = m.five(e, f, k), hi = Math.max(...a), lo = Math.min(...a);
      [[A, E, D], [E, B, F], [F, C, D], [E, M, D], [E, F, M]].forEach((T, i) => {
        const P = T.map(at), c = [0, 1].map((j) => (P[0][j] + P[1][j] + P[2][j]) / 3);
        S("polygon", { points: P.map((p) => p.join()).join(" "), class: `five__tile${a[i] - lo < 1e-9 ? " is-low" : hi - a[i] < 1e-9 ? " is-high" : ""}` }, g);
        if (a[i] > 0.035) text({ x: c[0], y: c[1] + 8, class: "five__num" }, a[i].toFixed(3), g);
      });
      for (const P of [E, F, M]) { const [cx, cy] = at(P); S("circle", { cx, cy, r: 9, class: "five__dot" }, g); }
      say(says, m.fiveSays(e, f, k));
    };
    box.prepend(slider("Below", 0.05, 0.95, 0.01, e, (v) => ((e = v), draw())), slider("Right", 0.05, 0.95, 0.01, f, (v) => ((f = v), draw())), slider("Middle", 0.05, 0.95, 0.01, k, (v) => ((k = v), draw())), says);
    draw();
  },

  signs(box) {
    const s = Array(m.TERMS).fill(1), says = line(), grid = el('<div class="signs"></div>');
    const keys = s.map((_, i) => { const b = el('<button type="button"></button>'); b.addEventListener("click", () => { s[i] = s[i] === 1 ? -1 : s[i] === -1 ? 0 : 1; draw(); }); grid.append(b); return b; });
    const draw = () => { keys.forEach((b, i) => { b.className = s[i] ? "" : "is-out"; b.setAttribute("aria-label", `One over ${i + 1}: ${s[i] === 1 ? "plus" : s[i] ? "minus" : "left out"}`); b.innerHTML = inline(`$${s[i] < 0 ? "-" : "+"}${i ? `\\frac1{${i + 1}}` : "1"}$`); }); say(says, m.signsSays(s)); };
    box.prepend(buttons([["All plus", () => { s.fill(1); draw(); }], ["None", () => { s.fill(0); draw(); }]]), says);
    box.append(grid);
    draw();
  },

  apart(box) {
    let n = 7;
    const says = line(), art = picture(box, "0 0 700 210", "A fraction of a turn, and its parts"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      [[n, 60], ...m.parts60(n)].forEach(([a, b], i) => {
        const cx = [110, 300, 450, 600][i], r = i ? 60 : 90, cy = 105, t = (2 * Math.PI * a) / b, x = cx + r * Math.sin(t), y = cy - r * Math.cos(t);
        S("circle", { cx, cy, r, class: "apart__dial" }, g);
        if (a) S("path", { d: `M${cx} ${cy}V${cy - r}A${r} ${r} 0 ${t > Math.PI ? 1 : 0} 1 ${x} ${y}Z`, class: i ? "apart__part" : "apart__whole" }, g);
        for (let j = 0; j < b; j++) { const u = (2 * Math.PI * j) / b, q = i || j % 5 === 0 ? 10 : 5; S("line", { x1: cx + r * Math.sin(u), y1: cy - r * Math.cos(u), x2: cx + (r - q) * Math.sin(u), y2: cy - (r - q) * Math.cos(u), class: "apart__tick" }, g); }
        if (i) text({ x: cx - 75, y: cy + 9, class: "apart__sign" }, i > 1 ? "+" : "=", g);
      });
      say(says, m.apartSays(n));
    };
    box.prepend(slider("Sixtieths", 0, 59, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  colours(box) {
    let d = 4, T = [];
    const says = line(), art = picture(box, "0 0 520 520", "Points of the square in three colours"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const u = 460 / d, at = ([x, y]) => [30 + 460 * (x[0] / x[1]), 490 - 460 * (y[0] / y[1])], r = Math.min(20, u * 0.34);
      if (T.length) S("polygon", { points: T.map((P) => at(P).join()).join(" "), class: "colours__tile" }, g);
      for (let y = 0; y <= d; y++) for (let x = 0; x <= d; x++) {
        const P = [m.low([x, d]), m.low([y, d])], [cx, cy] = at(P), p = S("g", { class: NAMES[m.colour(P)] }, g), on = T.some((Q) => String(Q) === String(P));
        S("circle", { cx, cy, r: u / 2, class: "colours__touch" }, p), S("circle", { cx, cy, r: on ? r * 1.2 : r, class: on ? "dot is-on" : "dot" }, p);
        press(p, `The point ${m.plain(P[0])}, ${m.plain(P[1])}, ${m.COLOURS[m.colour(P)]}`, () => { T = on ? T.filter((Q) => String(Q) !== String(P)) : T.length > 2 ? [P] : [...T, P]; draw(); });
      }
      say(says, m.triangleSays(T));
    };
    box.prepend(slider("Parts of a side", 1, 12, 1, d, (v) => ((d = v), (T = []), draw())), says);
    draw();
  },

  doors(box) {
    let who = "P"; const at2 = { P: [2, 3], Q: [5, 2] };
    const says = line(), art = picture(box, "0 0 520 520", "A square cut into six triangles, with coloured corners"), g = S("g", {}, art);
    const at = ([x, y]) => [30 + (460 * x) / m.STEP, 490 - (460 * y) / m.STEP];
    const draw = () => {
      g.replaceChildren();
      const c = m.corners(at2.P, at2.Q), list = m.cut(at2.P, at2.Q);
      for (const t of list) { const pts = [...t.name].map((k) => at(c[k])); S("polygon", { points: pts.map((p) => p.join()).join(" "), class: `doors__tile${m.rainbow(t) ? " is-rainbow" : ""}` }, g); }
      for (let y = 1; y < m.STEP; y++) for (let x = 1; x < m.STEP; x++) {
        const next = { ...at2, [who]: [x, y] };
        if (!m.allowed(next.P, next.Q)) continue;
        const [cx, cy] = at([x, y]), p = S("g", {}, g); S("circle", { cx, cy, r: 34, class: "colours__touch" }, p), S("circle", { cx, cy, r: 5, class: "doors__free" }, p);
        press(p, `Put the corner at ${x}, ${y} sixths`, () => { at2[who] = [x, y]; draw(); });
      }
      for (const t of list) { const pts = [...t.name].map((k) => at(c[k])), [x, y] = [0, 1].map((j) => pts.reduce((s, p) => s + p[j], 0) / 3); text({ x, y: y + 7, class: "doors__num" }, m.plain(t.area), g); }
      for (const [k, P] of Object.entries(c)) { const [cx, cy] = at(P); S("circle", { cx, cy, r: k === who ? 18 : 14, class: `dot ${NAMES[m.colour([m.low([P[0], m.STEP]), m.low([P[1], m.STEP])])]}${k === who ? " is-on" : ""}` }, g); }
      say(says, m.cutSays(at2.P, at2.Q));
    };
    box.prepend(choice([["P", "Move the first inner corner"], ["Q", "Move the second"]], who, (v) => ((who = v), draw())), says);
    draw();
  },

  series(box) {
    let key = "sqrt";
    const says = line(), art = picture(box, "0 0 700 330", "Which primes stand in the denominators of a series"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const c = m.SERIES[key][1];
      m.PRIMES.forEach((p, i) => {
        text({ x: 30, y: 41 + 48 * i, class: "series__name" }, p, g);
        for (let n = 1; n <= 12; n++) { const k = m.inDenominator(c[n], p), x = 62 + 52 * (n - 1), y = 10 + 48 * i; S("rect", { x, y, width: 48, height: 44, rx: 5, class: k ? "series__cell is-on" : "series__cell" }, g); if (k) text({ x: x + 24, y: y + 30, class: "series__num" }, k, g); }
      });
      for (let n = 1; n <= 12; n++) text({ x: 86 + 52 * (n - 1), y: 320, class: "series__name" }, n, g);
      say(says, m.seriesSays(key));
    };
    box.prepend(choice(Object.entries(m.SERIES).map(([k, [name]]) => [k, name]), key, (k) => ((key = k), draw())), says);
    draw();
  },
};
