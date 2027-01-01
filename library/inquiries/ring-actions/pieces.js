import { inline, el, S, picture, line, buttons, choice, slider, press, grip } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
const round = (n, k, r, x0, y0) => [x0 + r * Math.sin((2 * Math.PI * k) / n), y0 - r * Math.cos((2 * Math.PI * k) / n)];
const TABLE = ["#84322b", "#b9791f", "#40698a"];

export const pieces = {
  seats(box) {
    let n = 5, seats = [], now = 0;
    const says = line(), art = picture(box, "0 0 460 400", "The players and their tables"), lines = S("g", {}, art), dots = S("g", {}, art);
    const at = (x) => (n === 9 ? [90 + 140 * (x % 3), 60 + 140 * Math.floor(x / 3)] : round(n, x, 165, 230, 200));
    const draw = () => {
      lines.replaceChildren();
      const full = seats.length === n - 1, who = (x) => (full ? m.add(n, x, now) : x);
      for (let i = 0; i < seats.length; i += 4) {
        const t = seats.slice(i, i + 4).map((x) => at(who(x))), cls = TABLE[i / 4];
        if (t.length === 4) for (const [p, q] of [[0, 2], [2, 1], [1, 3], [3, 0]]) S("line", { x1: t[p][0], y1: t[p][1], x2: t[q][0], y2: t[q][1], class: "seat__against", stroke: cls }, lines);
        for (const [p, q] of [[0, 1], [2, 3]]) if (t[q]) S("line", { x1: t[p][0], y1: t[p][1], x2: t[q][0], y2: t[q][1], class: "seat__with", stroke: cls }, lines);
      }
      [...dots.children].forEach((g, x) => {
        const i = full ? seats.findIndex((v) => who(v) === x) : seats.indexOf(x), out = i < 0 && x === (full ? now : 0);
        g.firstChild.setAttribute("fill", i < 0 ? "#fff" : TABLE[i >> 2]);
        g.firstChild.setAttribute("stroke-dasharray", out ? "7 7" : "none");
        g.lastChild.classList.toggle("is-on", i >= 0);
      });
      say(says, m.seatsSay(n, seats, now));
    };
    const begin = () => {
      seats = [], now = 0;
      dots.replaceChildren();
      for (let x = 0; x < n; x++) {
        const [cx, cy] = at(x), g = S("g", {}, dots);
        S("circle", { cx, cy, r: n === 13 ? 25 : 32, class: "seat__dot" }, g);
        text({ x: cx, y: cy + 10, class: "seat__name" }, n === 9 ? `${x % 3} ${Math.floor(x / 3)}` : x, g);
        press(g, `Player ${n === 9 ? `${x % 3} ${Math.floor(x / 3)}` : x}`, () => { if (x && seats.length < n - 1 && !seats.includes(x)) seats.push(x), draw(); });
      }
      draw();
    };
    box.prepend(
      choice(m.PARTIES.map((p) => [p, `$${p}$ players`]), n, (p) => ((n = p), begin())),
      buttons([["Next round", () => { if (seats.length === n - 1) now = (now + 1) % n, draw(); }], ["One seat back", () => { now = 0; seats.pop(); draw(); }], ["Begin again", begin]]), says,
    );
    begin();
  },

  turns(box) {
    let n = 5, step = 1;
    const says = line(), art = picture(box, "0 0 460 400", "A clock, and where each hour goes"), g = S("g", {}, art);
    const draw = () => {
      g.replaceChildren();
      const good = (step * step + 1) % n === 0;
      S("circle", { cx: 230, cy: 200, r: 165, class: "turn__rim" }, g);
      for (let x = 0; x < n; x++) {
        const y = (x * step) % n;
        if (x === y) continue;
        const [a, b] = round(n, x, 165, 230, 200), [e, f] = round(n, y, 165, 230, 200), k = Math.min(x, y, n - x, n - y, (y * step) % n, n - ((y * step) % n || n) || n);
        S("line", { x1: a, y1: b, x2: e, y2: f, class: `turn__way${good ? " is-good" : ""}`, stroke: good ? TABLE[k % 3] : "#9aa5b1" }, g);
      }
      for (let x = 0; x < n; x++) {
        const [cx, cy] = round(n, x, 165, 230, 200);
        S("circle", { cx, cy, r: n > 26 ? 9 : 16, class: "turn__dot" }, g);
        if (n <= 26) text({ x: cx, y: cy + 6, class: "turn__name" }, x, g);
      }
      say(says, m.turnsSay(n, step));
    };
    let second;
    const steps = () => { const s = slider("Times", 0, n - 1, 1, step, (v) => ((step = v), draw())); second?.replaceWith(s); second = s; };
    steps();
    box.prepend(slider("Hours", 2, 41, 1, n, (v) => { n = v; step = Math.min(step, n - 1); steps(); draw(); }), second, says);
    draw();
  },

  grid(box) {
    let g = m.GRIDS[0], z = [1, 0];
    const U = 52, says = line(), art = picture(box, "0 0 640 480", "A grid of dots, and where it goes"), rings = S("g", {}, art), dots = S("g", {}, art), arrow = S("g", {}, art);
    const px = ([x, y]) => [320 + U * x, 240 - U * y], inside = ([x, y]) => x > 8 && x < 632 && y > 8 && y < 472;
    const draw = () => {
      rings.replaceChildren(), arrow.replaceChildren();
      const w = m.dot(g, ...z);
      if (z[0] || z[1]) for (let q = -14; q <= 14; q++) for (let p = -20; p <= 20; p++) {
        const at = px(m.C.mul(w, m.dot(g, p, q)));
        if (inside(at)) S("circle", { cx: at[0], cy: at[1], r: 13, class: `grid__ring${m.fits(g, ...z) ? "" : " is-off"}` }, rings);
      }
      const [x, y] = px(w);
      S("line", { x1: 320, y1: 240, x2: x, y2: y, class: "grid__arrow" }, arrow);
      say(says, m.gridSays(g, ...z));
    };
    const begin = () => {
      dots.replaceChildren();
      for (let q = -5; q <= 5; q++) for (let p = -9; p <= 9; p++) {
        const v = m.dot(g, p, q), at = px(v);
        if (!inside(at)) continue;
        const d = S("g", {}, dots);
        S("circle", { cx: at[0], cy: at[1], r: 22, class: "grid__hit" }, d);
        S("circle", { cx: at[0], cy: at[1], r: 5.5, class: "grid__dot" }, d);
        const act = () => ((z = [p, q]), draw());
        if (Math.hypot(...v) < 3.3) press(d, `The dot ${p} and ${q}`, act);
        else d.addEventListener("click", act);
      }
      z = [1, 0];
      draw();
    };
    box.prepend(choice(m.GRIDS.map((x) => [x, x[0]]), g, (x) => ((g = x), begin())), says);
    begin();
  },

  maps(box) {
    let a = m.BUTTONS[0][1], b = m.BUTTONS[0][1];
    const says = line(), art = picture(box, "0 0 460 460", "The eighty-one maps of the square of nine dots"), cells = S("g", {}, art);
    const vec = (i) => [i % 3, Math.floor(i / 3)], cell = 44, x0 = 58, y0 = 58;
    const little = (i, x, y) => { for (let k = 0; k < 9; k++) S("circle", { cx: x + 9 * (vec(k)[0] - 1), cy: y - 9 * (vec(k)[1] - 1), r: k === i ? 5 : 2, class: k === i ? "maps__here" : "maps__there" }, art); };
    for (let i = 0; i < 9; i++) little(i, x0 + cell * i + cell / 2, 30), little(i, 30, y0 + cell * i + cell / 2);
    const draw = () => {
      const have = new Set(m.closure([a, b]).map(String));
      cells.replaceChildren();
      for (let i = 0; i < 9; i++) for (let j = 0; j < 9; j++) {
        const [p, r] = vec(i), [q, s] = vec(j);
        S("rect", { x: x0 + cell * i + 2, y: y0 + cell * j + 2, width: cell - 4, height: cell - 4, rx: 3, class: `maps__cell${have.has(String([p, q, r, s])) ? " is-on" : ""}` }, cells);
      }
      say(says, m.mapsSay([a, b]));
    };
    const row = (get, set) => choice(m.BUTTONS.map(([t, v]) => [v, t]), get, (v) => (set(v), draw()));
    box.prepend(row(a, (v) => (a = v)), row(b, (v) => (b = v)), says);
    box.querySelectorAll(".choice, .row")[1]?.classList.add("maps__second");
    draw();
  },

  tear(box) {
    let d = 3, start = 2, rows;
    const says = line(), art = picture(box, "0 0 700 260", "Two rows of sheets"), g = S("g", {}, art), W = 690;
    const draw = () => {
      g.replaceChildren();
      const same = rows[0].length === rows[1].length;
      rows.forEach((r, i) => {
        let x = 5;
        const y = i ? 170 : 12, all = r.reduce((s, v) => s + v, 0);
        r.forEach((w, k) => {
          const wide = (W * w) / all, p = S("rect", { x: x + 1.5, y, width: Math.max(2, wide - 3), height: 76, rx: 3, class: `tear__sheet${i ? " tear__sheet--low" : ""}` }, g);
          const mid = x + wide / 2, at = k;
          press(p, `Tear sheet ${k + 1} of the ${i ? "lower" : "upper"} row`, () => { if (r.length + d - 1 > 15 || w < 0.02) return; r.splice(at, 1, ...Array(d).fill(w / d)); draw(); });
          if (same && !i) { let low = 5; const s2 = rows[1].reduce((s, v) => s + v, 0); for (let h = 0; h < k; h++) low += (W * rows[1][h]) / s2; S("line", { x1: mid, y1: 90, x2: low + (W * rows[1][k]) / s2 / 2, y2: 168, class: "tear__tie" }, g); }
          x += wide;
        });
      });
      say(says, m.tearSays(rows[0].length, rows[1].length, d));
    };
    const begin = () => { rows = [[1], Array(start).fill(1)]; draw(); };
    box.prepend(
      choice([[3, "Tear into $3$"], [2, "Tear into $2$"]], d, (v) => ((d = v), begin())),
      choice([[2, "$1$ against $2$"], [3, "$1$ against $3$"], [4, "$1$ against $4$"]], start, (v) => ((start = v), begin())),
      buttons([["Begin again", begin]]), says,
    );
    begin();
  },

  knot(box) {
    let k = 0, tr, pl, third = [0.5, 0.4];
    const says = line(), two = el('<div class="knot__two"></div>'), rope = picture(two, "0 0 380 380", "A knot, drawn as arcs with numbers"), art = picture(two, "0 0 380 380", "The colours of the arcs as points of the plane"), knot = S("g", {}, rope), plane = S("g", {}, art);
    const U = 68, X0 = 155, px = ([x, y]) => [X0 + U * x, 190 - U * y], to = ([x, y]) => { const c = k === 3 ? 56 : 62; return [190 + c * x, 190 - c * y]; };
    const factor = () => [1 - third[0], -third[1]];
    const begin = () => {
      tr = m.trace(m.KNOTS[k][1]), pl = m.plan(tr);
      knot.replaceChildren();
      const N = tr.points.length, cut = 11, path = (from, len) => Array.from({ length: Math.max(2, len) }, (_, i) => to(tr.points[(((from + i) % N) + N) % N])).map((p, i) => `${i ? "L" : "M"}${p.map((v) => v.toFixed(1))}`).join("");
      const lines = S("g", {}, knot), names = S("g", {}, knot);
      tr.hits.forEach((h, i) => {
        const prev = tr.hits[(i + tr.k - 1) % tr.k].under, a = Math.ceil(prev) + cut, len = (((Math.floor(h.under) - cut - a) % N) + N) % N;
        S("path", { d: path(a, len), class: "knot__arc" }, lines);
        const [x, y] = to(tr.points[(a + Math.round(len * (tr.k > 5 ? 0.24 : 0.27))) % N]);
        S("circle", { cx: x, cy: y, r: 14, class: "knot__tag" }, names);
        text({ x, y: y + 7, class: "knot__name" }, pl.name.get(i), names);
      });
      third = [0.5, 0.4];
      draw(), hand.draw?.();
    };
    const draw = () => {
      const { at, gap } = m.colours(pl, factor());
      plane.replaceChildren();
      S("rect", { x: 2, y: 2, width: 376, height: 376, rx: 4, class: "knot__plane" }, plane);
      const ps = at.map(px), ok = gap < 1e-9, clip = ([x, y]) => x > 14 && x < 366 && y > 14 && y < 366;
      for (const x of tr.crossings) {
        const [o, y, z] = [x.over, x.from, x.to].map((v) => ps[pl.name.get(v)]);
        if ([o, y, z].every(clip)) S("path", { d: `M${y}L${o}L${z}`, class: `knot__link${ok ? " is-ok" : ""}` }, plane);
      }
      ps.forEach((p, i) => { if (!clip(p)) return; S("circle", { cx: p[0], cy: p[1], r: i === 2 ? 1 : 13, class: "knot__tag" }, plane); if (i !== 2) text({ x: p[0], y: p[1] + 7, class: "knot__name" }, i, plane); });
      say(says, m.knotSays(gap));
    };
    const hand = grip(art, {
      label: () => `Colour 2, at ${third.map((v) => v.toFixed(2)).join(" and ")}`, cls: "", step: 5,
      at: () => px(third),
      to: ([x, y]) => {
        let p = [Math.min(3, Math.max(-2, (x - X0) / U)), Math.min(2.6, Math.max(-2.6, (190 - y) / U))];
        for (const t of m.closing(k)) { const q = [1 - t[0], -t[1]]; if (Math.hypot(q[0] - p[0], q[1] - p[1]) < 0.09) p = q; }
        if (Math.hypot(1 - p[0], p[1]) < 0.12) return;
        third = p;
        draw(), hand.draw();
      },
    });
    box.append(two);
    box.prepend(choice(m.KNOTS.map((x, i) => [i, x[0]]), k, (v) => ((k = v), begin())), says);
    begin();
    hand.draw();
  },
};
