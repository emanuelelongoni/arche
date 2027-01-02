import { inline, el, S, picture, line, choice, slider } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const note = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  table(box) {
    let a = 2, b = 7;
    const says = line(), art = picture(box, "0 0 560 560", "A table of the numbers from 1 to 15, filled where two numbers go together"), U = 34, at = (i) => 46 + U * (i - 1);
    const draw = () => {
      art.replaceChildren();
      for (let i = 1; i <= m.SIZE; i++) {
        note({ x: 30, y: at(i) + 24, class: `table__name${i === a ? " table__name--now" : ""}` }, i, art), note({ x: at(i) + 15, y: 32, class: `table__name${i === b ? " table__name--now" : ""}` }, i, art);
        for (let j = 1; j <= m.SIZE; j++) S("rect", { x: at(j), y: at(i), width: 30, height: 30, class: `table__cell${m.TABLE[i - 1][j - 1] ? " table__cell--yes" : ""}${i === a && j === b ? " table__cell--now" : ""}` }, art);
      }
      say(says, m.tableSay(a, b));
    };
    box.prepend(slider("$a$", 1, m.SIZE, 1, a, (v) => ((a = v), draw())), slider("$b$", 1, m.SIZE, 1, b, (v) => ((b = v), draw())), says);
    draw();
  },

  squares(box) {
    let p = 11, f = 1;
    const says = line(), art = picture(box, "0 0 640 210", "The remainders, and what becomes of them after multiplying");
    const times = slider("Factor", 1, 22, 1, f, (v) => ((f = v), draw()));
    const draw = () => {
      const k = Math.max(1, f % p), W = Math.min(56, 630 / (p - 1)), X = (i) => 320 + (i - p / 2) * W;
      art.replaceChildren();
      for (let i = 1; i < p; i++) for (const [n, y] of [[i, 20], [(i * k) % p, 140]]) { const on = m.isSquareMod(n, p); S("rect", { x: X(i) - W / 2 + 1.5, y, width: W - 3, height: 50, class: `squares__cell${on ? " squares__cell--yes" : ""}` }, art); note({ x: X(i), y: y + 32, class: `squares__name${on ? " squares__name--yes" : ""}${p > 19 ? " squares__name--small" : ""}` }, n, art); }
      note({ x: 320, y: 112, class: "squares__times" }, `times ${k}`, art);
      say(says, m.squaresSay(p, k));
    };
    box.prepend(choice([5, 7, 11, 13, 17, 23].map((v) => [v, `$${v}$`]), p, (v) => ((p = v), draw())), times, says);
    draw();
  },

  boxes(box) {
    let w = 1, i = 0;
    const says = line(), art = picture(box, "0 0 640 300", "Drawers with the triples in them");
    const which = slider("Drawer", 1, 39, 1, 1, (v) => ((i = v - 1), draw()));
    const draw = () => {
      const pair = m.PAIRS[w], d = m.drawers(pair); i = Math.min(i, d.total - 1);
      art.replaceChildren();
      for (let j = 0; j < d.total; j++) { const x = 8 + (j % 8) * 78, y = 6 + Math.floor(j / 8) * 58, n = d.list[j]?.length ?? 0; S("rect", { x, y, width: 72, height: 52, class: `boxes__drawer${n > 1 ? " boxes__drawer--two" : ""}${j === i ? " boxes__drawer--open" : ""}` }, art); for (let t = 0; t < n; t++) S("circle", { cx: x + 36 + (t - (n - 1) / 2) * 20, cy: y + 26, r: 7, class: "boxes__triple" }, art); }
      say(says, m.boxSay(pair, i));
    };
    const limit = () => { const r = which.querySelector("input"), n = m.PAIRS[w][0] * m.PAIRS[w][1]; i = 0; r.max = n; r.value = 1; r.dispatchEvent(new Event("input", { bubbles: true })); };
    box.prepend(choice(m.PAIRS.map(([a, b], j) => [j, `$${a}$ and $${b}$`]), w, (v) => ((w = v), limit())), which, says);
    draw();
  },

  objectors(box) {
    let a = 3, b = 5;
    const says = line(), row = el('<div class="objectors__row"></div>');
    const draw = () => {
      const o = m.objectors(a, b);
      row.innerHTML = m.PLACES.map((p) => `<div class="objectors__one${o.includes(p) ? " objectors__one--no" : ""}">${p || "∞"}<small>${o.includes(p) ? "objects" : ""}</small></div>`).join("");
      say(says, m.objectSay(a, b));
    };
    const skip = (v, old) => (v === 0 ? (old > 0 ? -1 : 1) : v);
    const one = (name, get, set) => { const s = slider(`$${name} = ${get()}$`, -30, 30, 1, get(), (v) => { const n = skip(v, get()); set(n); if (v === 0) s.querySelector("input").value = n; say(s.querySelector("span"), `$${name} = ${n}$`); draw(); }); return s; };
    box.append(one("a", () => a, (v) => (a = v)), one("b", () => b, (v) => (b = v)), says, row);
    draw();
  },

  space(box) {
    const u = [1, 1, 0]; let turn = 25;
    const says = line(), art = picture(box, "0 0 560 420", "A rectangle with its corners on the dots of space"), low = (v) => Math.min(...v), high = (v) => Math.max(...v);
    const draw = () => {
      art.replaceChildren();
      say(says, m.spaceSay(u));
      if (!m.norm(u)) return;
      const { v, w } = m.sheet(u), corners = [[0, 0, 0], v, v.map((x, i) => x + w[i]), w], lo = [0, 1, 2].map((i) => low(corners.map((c) => c[i]))), hi = [0, 1, 2].map((i) => high(corners.map((c) => c[i]))), mid = lo.map((x, i) => (x + hi[i]) / 2);
      const t = (turn * Math.PI) / 180, flat = (c) => { const [x, y, z] = c.map((e, i) => e - mid[i]); const X = x * Math.cos(t) - y * Math.sin(t), Y = x * Math.sin(t) + y * Math.cos(t); return [X, -z * 0.9 + Y * 0.42]; };
      const far = Math.max(1.2, ...corners.map((c) => Math.hypot(...c.map((e, i) => e - mid[i])))), K = 185 / far, P = (c) => { const [x, y] = flat(c); return [280 + K * x, 210 + K * y]; };
      const edge = (a, b) => S("line", { x1: P(a)[0], y1: P(a)[1], x2: P(b)[0], y2: P(b)[1], class: "space__edge" }, art);
      for (const i of [0, 1, 2]) { const [j, k] = [0, 1, 2].filter((e) => e !== i); for (const s of [lo, hi]) for (const r of [lo, hi]) { const a = [...lo], b = [...hi]; a[j] = b[j] = s[j]; a[k] = b[k] = r[k]; edge(a, b); } }
      for (let x = lo[0]; x <= hi[0]; x++) for (let y = lo[1]; y <= hi[1]; y++) for (let z = lo[2]; z <= hi[2]; z++) { const [X, Y] = P([x, y, z]); S("circle", { cx: X, cy: Y, r: 3, class: "space__dot" }, art); }
      S("polygon", { points: corners.map((c) => P(c).map((e) => e.toFixed(1)).join()).join(" "), class: "space__sheet" }, art);
      for (const c of corners) S("circle", { cx: P(c)[0], cy: P(c)[1], r: 7, class: "space__corner" }, art);
    };
    box.prepend(...["p", "q", "r"].map((n, i) => { const s = slider(`$${n} = ${u[i]}$`, 0, 3, 1, u[i], (v) => { u[i] = v; say(s.querySelector("span"), `$${n} = ${v}$`); draw(); }); return s; }), slider("Turn", 0, 90, 5, turn, (v) => ((turn = v), draw())), says);
    draw();
  },

  every(box) {
    let n = 10;
    const says = line(), row = el('<div class="every__row"></div>');
    const draw = () => {
      say(says, m.everySay(n));
      const w = m.which(n);
      row.innerHTML = [2, 17, 34].map((c, i) => `<div class="every__one${w[i] ? " every__one--yes" : ""}">${inline(`$${c}$`)}<small>${w[i] ? "is a square" : "is no square"} modulo ${n}</small></div>`).join("");
    };
    box.append(slider("$n$", 2, 150, 1, n, (v) => ((n = v), draw())), says, row);
    draw();
  },
};
