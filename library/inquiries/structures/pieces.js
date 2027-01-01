import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
/** Grains of sand on a field of the size w. */
const sand = (g, x, y, w, k) => {
  const spot = { 1: [[1, 1]], 2: [[0, 0], [2, 2]], 3: [[0, 0], [1, 1], [2, 2]] }[k] ?? [];
  for (const [a, b] of spot) S("circle", { cx: x + w * (0.25 + 0.25 * a), cy: y + w * (0.25 + 0.25 * b), r: w * 0.12, class: "sand__grain" }, g);
  if (k > 3) text({ x: x + w / 2, y: y + w * 0.66, class: "sand__many", "font-size": w * 0.5 }, k, g);
};

export const pieces = {
  sand(box) {
    let n = 2, p = [3, 2, 2, 1], q = [0, 0, 0, 0];
    const says = line(), art = picture(box, "0 0 840 250", "Two boards and their sum");
    const draw = () => {
      const had = focused(box)?.dataset?.key, W = 210 / n, r = m.sum(p, q, n);
      art.replaceChildren();
      [[p, 15, "First board"], [q, 315, "Second board"], [r, 615, null]].forEach(([v, x0, name]) => v.forEach((k, f) => {
        const x = x0 + W * (f % n), y = 20 + W * Math.floor(f / n), g = S("g", { "data-key": `${name} ${f}` }, art);
        S("rect", { x, y, width: W, height: W, class: name ? "sand__field" : "sand__field sand__field--sum" }, g);
        sand(g, x, y, W, k);
        if (!name) return;
        press(g, `${name}, field ${f + 1}: ${k}`, () => ((v[f] = (k + 1) % 4), draw()));
        if (had === `${name} ${f}`) g.focus();
      }));
      text({ x: 270, y: 142, class: "sand__sign" }, "⊕", art);
      text({ x: 570, y: 142, class: "sand__sign" }, "=", art);
      say(says, m.sandSays(p, q, n));
    };
    box.prepend(choice([[2, "4 fields"], [3, "9 fields"]], 2, (v) => {
      n = v;
      p = n === 2 ? [3, 2, 2, 1] : [3, 2, 3, 2, 1, 2, 3, 2, 3];
      q = Array(n * n).fill(0);
      draw();
    }), buttons([["Empty the second board", () => ((q = q.map(() => 0)), draw())]]), says);
    draw();
  },

  powers(box) {
    let n = 12, a = 2;
    const says = line(), art = picture(box, "0 0 700 400", "The path of the powers"), pick = el("<div></div>");
    const draw = () => {
      const { list, tail, ring } = m.powers(a, n), e = m.still(a, n), R = ring === 1 ? 0 : ring < 5 ? 80 : 150, cx = 500, cy = 200, small = ring > 18;
      const at = (i) => { if (i < tail) return [cx - R - 75 * (tail - i), cy]; const w = Math.PI + (2 * Math.PI * (i - tail)) / ring; return [cx + R * Math.cos(w), cy + R * Math.sin(w)]; };
      art.replaceChildren();
      if (R) S("circle", { cx, cy, r: R, class: "powers__way" }, art);
      else S("circle", { cx: cx + 36, cy, r: 30, class: "powers__way" }, art);
      if (tail) S("line", { x1: at(0)[0], y1: cy, x2: cx - R, y2: cy, class: "powers__way" }, art);
      list.forEach((v, i) => {
        const [x, y] = at(i), g = S("g", { class: `powers__dot${v === e && i >= tail ? " powers__dot--still" : ""}` }, art), r = small ? 13 : 25;
        S("circle", { cx: x, cy: y, r }, g);
        text({ x, y: y + (small ? 5 : 8), "font-size": small ? 14 : 23 }, v, g);
      });
      say(says, m.powersSay(a, n));
    };
    const second = () => pick.replaceChildren(slider("$a$", 0, n - 1, 1, a, (v) => ((a = v), draw())));
    box.prepend(slider("$n$, from $2$ to $40$", 2, 40, 1, n, (v) => ((n = v), (a = Math.min(a, n - 1)), second(), draw())), pick, says);
    second();
    draw();
  },

  forget(box) {
    let way = m.WAYS[0], col = Array.from({ length: 12 }, (_, i) => (i < 6 ? 0 : 1));
    const says = line(), row = el('<div class="forget"></div>'), art = picture(box, "0 0 390 390", "The colours of all results");
    const draw = () => {
      [...row.children].forEach((b, i) => { b.className = `forget__n forget__n--${col[i]}`; b.setAttribute("aria-label", `${i}, ${m.COLOURS[col[i]]}`); });
      const bad = m.clash(col, way.of)?.map(String) ?? [];
      art.replaceChildren();
      for (let a = 0; a < 12; a++) {
        S("rect", { x: 30 * a + 30, y: 0, width: 29, height: 22, class: `forget__f--${col[a]}` }, art);
        S("rect", { x: 0, y: 30 * a + 30, width: 22, height: 29, class: `forget__f--${col[a]}` }, art);
        for (let b = 0; b < 12; b++) S("rect", { x: 30 * b + 30, y: 30 * a + 30, width: 29, height: 29, class: `forget__f--${col[way.of(a, b)]}${bad.includes(String([a, b])) ? " forget__bad" : ""}` }, art);
      }
      for (const v of bad) { const [a, b] = v.split(",").map(Number); S("rect", { x: 30 * b + 30, y: 30 * a + 30, width: 29, height: 29, class: "forget__ring" }, art); }
      say(says, m.forgetSays(col, way));
    };
    for (let i = 0; i < 12; i++) {
      const b = el(`<button type="button">${i}</button>`);
      b.addEventListener("click", () => ((col[i] = (col[i] + 1) % 4), draw()));
      row.append(b);
    }
    box.prepend(choice(m.WAYS.map((w) => [w, w.name]), way, (v) => ((way = v), draw())), row, says);
    draw();
  },

  clocks(box) {
    let p = [1, 0, 0, 0];
    const says = line(), art = picture(box, "0 0 780 300", "A board with four fields and two clocks");
    const face = (cx, n, h, name) => {
      const at = (k, r) => [cx + r * Math.sin((2 * Math.PI * k) / n), 140 - r * Math.cos((2 * Math.PI * k) / n)];
      S("circle", { cx, cy: 140, r: 112, class: "clocks__face" }, art);
      for (let k = 0; k < n; k++) {
        const [x1, y1] = at(k, 112), [x2, y2] = at(k, 103);
        S("line", { x1, y1, x2, y2, class: "clocks__mark" }, art);
        if (n === 8 || k % 3 === 0) { const [x, y] = at(k, 86); text({ x, y: y + 7, class: "clocks__n" }, k, art); }
      }
      const [x2, y2] = at(h, 66);
      S("line", { x1: cx, y1: 140, x2, y2, class: "clocks__hand" }, art);
      text({ x: cx, y: 288, class: "clocks__name" }, name, art);
    };
    const draw = () => {
      const had = focused(box)?.dataset?.key, h = m.hours(p);
      art.replaceChildren();
      p.forEach((k, f) => {
        const x = 15 + 110 * (f % 2), y = 30 + 110 * Math.floor(f / 2), g = S("g", { "data-key": f }, art);
        S("rect", { x, y, width: 110, height: 110, class: `sand__field${k > 3 ? " sand__field--full" : ""}` }, g);
        sand(g, x, y, 110, k);
        press(g, `Field ${"abcd"[f]}: ${k}`, () => (k < 99 && p[f]++, draw()));
        if (had === String(f)) g.focus();
      });
      face(385, 24, h[0], `hour ${h[0]} of 24`);
      face(645, 8, h[1], `hour ${h[1]} of 8`);
      say(says, m.clocksSay(p));
    };
    box.prepend(buttons([["Topple one field", () => { const f = m.ready(p); if (f >= 0) p = m.topple(p, 2, f); draw(); }], ["Empty the board", () => ((p = [0, 0, 0, 0]), draw())]]), says);
    draw();
  },

  cubes(box) {
    let on = Array(27).fill(true);
    const says = line(), layers = el('<div class="cubes"></div>'), art = picture(box, "0 0 660 245", "Three shadows");
    const draw = () => {
      layers.querySelectorAll("button").forEach((b) => b.setAttribute("aria-pressed", on[+b.dataset.at]));
      art.replaceChildren();
      const [side, front, top] = m.shadows(on);
      [[top, "from above"], [front, "from the front"], [side, "from the side"]].forEach(([s, name], k) => {
        s.forEach((v, i) => S("rect", { x: 20 + 220 * k + 60 * (i % 3), y: 10 + 60 * Math.floor(i / 3), width: 59, height: 59, class: v ? "cubes__dark" : "cubes__light" }, art));
        text({ x: 110 + 220 * k, y: 225, class: "cubes__name" }, name, art);
      });
      say(says, m.cubesSay(on));
    };
    for (let z = 0; z < 3; z++) {
      const g = el(`<div><p>Layer ${z + 1}</p><div class="cubes__layer"></div></div>`);
      for (let x = 0; x < 3; x++) for (let y = 0; y < 3; y++) {
        const i = 9 * x + 3 * y + z, b = el(`<button type="button" data-at="${i}" aria-label="Layer ${z + 1}, row ${x + 1}, column ${y + 1}"></button>`);
        b.addEventListener("click", () => ((on[i] = !on[i]), draw()));
        g.lastElementChild.append(b);
      }
      layers.append(g);
    }
    box.prepend(buttons([["All cubes", () => ((on = on.map(() => true)), draw())], ["No cubes", () => ((on = on.map(() => false)), draw())]]), says, layers);
    draw();
  },

  network(box) {
    let n = 4, net = [];
    const MOST = 12, says = line(), art = picture(box, "0 0 760 260", "Wires with bridges"), adds = el("<div></div>");
    const draw = () => {
      const y = (i) => 30 + (200 / (n - 1)) * i, x = (k) => 75 + (610 / MOST) * (k + 0.5), bad = m.unsorted(net, n), v = bad[Math.floor(bad.length / 2)] ?? null;
      art.replaceChildren();
      const on = v ?? [];
      let w = on, from = 45;
      const part = (w, a, b) => { for (let i = 0; i < n; i++) S("line", { x1: a, x2: b, y1: y(i), y2: y(i), class: `network__wire${v ? ` network__wire--${w[i]}` : ""}` }, art); };
      net.forEach((b, k) => { part(w, from, x(k)); from = x(k); if (v) w = m.run([b], w); });
      part(w, from, 715);
      net.forEach(([i, j], k) => { S("line", { x1: x(k), x2: x(k), y1: y(i), y2: y(j), class: "network__bridge" }, art); for (const u of [i, j]) S("circle", { cx: x(k), cy: y(u), r: 7, class: "network__end" }, art); });
      for (let i = 0; i < n; i++) { text({ x: 22, y: y(i) + 9, class: "network__n" }, v ? on[i] : "", art); text({ x: 738, y: y(i) + 9, class: "network__n" }, v ? w[i] : "", art); }
      say(says, `${m.networkSays(net, n)}${v ? " Here is one that does not." : ""}`);
    };
    const begin = (k) => {
      n = k;
      net = [];
      const pairs = [];
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) pairs.push([i, j]);
      adds.replaceChildren(buttons(pairs.map(([i, j]) => [`${i + 1} and ${j + 1}`, () => (net.length < MOST && net.push([i, j]), draw())])));
      draw();
    };
    box.prepend(choice([3, 4, 5].map((k) => [k, `${k} wires`]), 4, begin), adds, buttons([["Take the last bridge away", () => (net.pop(), draw())], ["Begin again", () => ((net = []), draw())]]), says);
    begin(4);
  },

  rings(box) {
    let a = 4, b = 6, found;
    const says = line(), art = picture(box, "0 0 400 400", "Pairs, in colours by their ring");
    const draw = () => {
      const had = focused(box)?.dataset?.key, W = 400 / Math.max(a, b);
      art.replaceChildren();
      for (let x = 0; x < a; x++) for (let y = 0; y < b; y++) {
        const k = found.findIndex((w) => w.some(([u, v]) => u === x && v === y)), g = S("g", { "data-key": `${x} ${y}` }, art);
        S("rect", { x: y * W + 1, y: x * W + 1, width: W - 2, height: W - 2, class: k < 0 ? "rings__free" : "rings__on", ...(k < 0 ? {} : { style: `fill:hsl(${(25 + k * 137) % 360} 58% ${k % 2 ? 72 : 62}%)` }) }, g);
        if (k >= 0) text({ x: (y + 0.5) * W, y: (x + 0.5) * W + W * 0.13, "font-size": W * 0.36, class: "rings__n" }, found[k].findIndex(([u, v]) => u === x && v === y), g);
        press(g, `Pair ${x}, ${y}`, () => { if (k < 0) found.push(m.walk(x, y, a, b)); else found.push(...found.splice(k, 1)); draw(); });
        if (had === `${x} ${y}`) g.focus();
      }
      say(says, m.ringsSay(found, a, b));
    };
    const begin = () => ((found = [m.walk(0, 0, a, b)]), draw());
    box.prepend(slider("first ring, $1$ to $8$", 1, 8, 1, a, (v) => ((a = v), begin())), slider("second ring, $1$ to $8$", 1, 8, 1, b, (v) => ((b = v), begin())), says);
    begin();
  },
};
