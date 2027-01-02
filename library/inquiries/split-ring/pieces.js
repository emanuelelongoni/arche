import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  ending(box) {
    let digits = [6];
    const says = line(), art = picture(box, "0 0 700 200", "An ending and its square"), pad = el('<div class="ending__pad"></div>');
    const draw = () => {
      art.replaceChildren();
      const good = m.keeps(digits), sq = m.squareTail(digits), word = m.write(digits), W = 46, x = (i) => 690 - W * (digits.length - i);
      text({ x: 8, y: 66, class: "ending__tag" }, "x", art), text({ x: 8, y: 166, class: "ending__tag" }, "x · x", art);
      [...word].forEach((d, i) => {
        S("rect", { x: x(i) + 3, y: 18, width: W - 6, height: 70, rx: 4, class: "ending__cell" }, art);
        text({ x: x(i) + W / 2, y: 67, class: "ending__digit" }, d, art);
        S("rect", { x: x(i) + 3, y: 118, width: W - 6, height: 70, rx: 4, class: `ending__cell ${sq[i] === d ? "is-same" : "is-other"}` }, art);
        text({ x: x(i) + W / 2, y: 167, class: "ending__digit" }, sq[i], art);
      });
      say(says, m.endingSays(digits));
      pad.classList.toggle("is-off", !good || digits.length >= 12);
    };
    pad.append(buttons(Array.from({ length: 10 }, (_, d) => [`${d}`, () => { if (m.keeps(digits) && digits.length < 12) digits = [...digits, d], draw(); }])));
    box.prepend(
      buttons([["Begin with 5", () => ((digits = [5]), draw())], ["Begin with 6", () => ((digits = [6]), draw())], ["Take the first digit away", () => { if (digits.length > 1) digits = digits.slice(0, -1); draw(); }]]), says,
    );
    box.append(pad);
    draw();
  },

  table(box) {
    let pair = m.PAIRS[0], k = 1;
    const says = line(), art = picture(box, "0 0 660 500", "A table of two remainders");
    const draw = () => {
      art.replaceChildren();
      const [a, b] = pair, w = Math.min(600 / b, 70), h = Math.min(440 / a, 70), x0 = 50 + (600 - w * b) / 2, y0 = 46, all = (a * b) / m.gcd(a, b);
      for (let i = 0; i < a; i++) text({ x: x0 - 12, y: y0 + h * (i + 0.5) + 8, class: "table__tag", "text-anchor": "end" }, i, art);
      for (let j = 0; j < b; j++) text({ x: x0 + w * (j + 0.5), y: 32, class: "table__tag", "text-anchor": "middle" }, j, art);
      for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) S("rect", { x: x0 + w * j + 1.5, y: y0 + h * i + 1.5, width: w - 3, height: h - 3, rx: 3, class: "table__cell" }, art);
      for (let v = 0; v < Math.min(k, all); v++) {
        const i = v % a, j = v % b;
        S("rect", { x: x0 + w * j + 1.5, y: y0 + h * i + 1.5, width: w - 3, height: h - 3, rx: 3, class: `table__cell is-on${v === k - 1 ? " is-last" : ""}` }, art);
        text({ x: x0 + w * (j + 0.5), y: y0 + h * (i + 0.5) + Math.min(h, w) * 0.15, class: "table__num", "font-size": Math.min(h, w) * 0.42 }, v, art);
      }
      say(says, m.tableSays(a, b, k));
    };
    const go = (d) => { const all = (pair[0] * pair[1]) / m.gcd(...pair); k = Math.max(1, Math.min(all, k + d)); draw(); };
    box.prepend(choice(m.PAIRS.map((p) => [p, `$${p[0]}$ and $${p[1]}$`]), pair, (p) => ((pair = p), (k = 1), draw())), buttons([["Next number", () => go(1)], ["Ten more", () => go(10)], ["Begin again", () => ((k = 1), draw())]]), says);
    draw();
  },

  walk(box) {
    let [n, p] = m.NUMBERS[0], rounds = 0, shown = false;
    const says = line(), art = picture(box, "0 0 460 400", "The shadow of the walk on the clock of a divisor");
    const draw = () => {
      art.replaceChildren();
      S("circle", { cx: 230, cy: 200, r: 180, class: "walk__rim" }, art);
      if (shown) {
        const [list, back] = m.shadow(p), at = (x) => { const a = (2 * Math.PI * Number(x)) / Number(p); return [230 + 180 * Math.sin(a), 200 - 180 * Math.cos(a)]; };
        list.forEach((x, i) => { const [a, b] = at(x), [c, d] = at(list[i + 1] ?? list[back]); S("line", { x1: a, y1: b, x2: c, y2: d, class: `walk__way${i >= back ? " is-round" : ""}` }, art); });
        list.forEach((x, i) => { const [cx, cy] = at(x); S("circle", { cx, cy, r: list.length > 40 ? 4 : 8, class: `walk__dot${i >= back ? " is-round" : ""}` }, art); });
        const [a, b] = m.walkers(n, rounds);
        for (const [x, c] of [[a, "slow"], [b, "fast"]]) { const [cx, cy] = at(x % p); S("circle", { cx, cy, r: c === "slow" ? 19 : 13, class: `walk__man walk__man--${c}` }, art); }
      }
      text({ x: 230, y: 196, class: "walk__name" }, shown ? `${p} hours` : "", art);
      say(says, m.walkSays(n, rounds));
    };
    const go = (k) => { for (let i = 0; i < k; i++) { const [a, b] = m.walkers(n, rounds); if (rounds && m.bgcd(b - a, n) !== 1n) break; rounds++; } draw(); };
    box.prepend(
      choice(m.NUMBERS.map((x) => [x, `$${x[0]}$`]), m.NUMBERS[0], (x) => (([n, p] = x), (rounds = 0), draw())),
      buttons([["One round", () => go(1)], ["Ten rounds", () => go(10)], ["Begin again", () => ((rounds = 0), draw())]]),
      choice([[false, "Hide the shadow"], [true, "Show the shadow"]], shown, (v) => ((shown = v), draw())), says,
    );
    draw();
  },

  cube(box) {
    let c = m.CLOCKS[0], e = null, f = null, way = 0;
    const says = line(), art = picture(box, "0 0 640 460", "The numbers equal to their own square"), lines = S("g", {}, art), dots = S("g", {}, art);
    let nums = [], marks = [];
    const begin = () => {
      const k = c[1].length, size = (s) => [...Array(k).keys()].filter((i) => (s >> i) & 1).length;
      nums = m.corners(...c), e = f = null;
      const rows = Array.from({ length: k + 1 }, (_, r) => nums.map((_, s) => s).filter((s) => size(s) === r));
      const at = (s) => { const r = size(s), i = rows[r].indexOf(s); return [320 + (i - (rows[r].length - 1) / 2) * (rows[r].length > 4 ? 104 : 150), 424 - (388 * r) / k]; };
      lines.replaceChildren(), dots.replaceChildren();
      nums.forEach((_, s) => { for (let i = 0; i < k; i++) if (!((s >> i) & 1)) { const [x1, y1] = at(s), [x2, y2] = at(s | (1 << i)); S("line", { x1, y1, x2, y2, class: "cube__edge" }, lines); } });
      marks = nums.map((v, s) => {
        const [x, y] = at(s), g = S("g", {}, dots);
        S("rect", { x: x - 42, y: y - 27, width: 84, height: 54, rx: 27, class: "cube__node" }, g);
        text({ x, y: y + 9, class: "cube__num" }, v, g);
        press(g, `The number ${v}`, () => { if (e === null || f !== null) (e = v), (f = null); else f = v; draw(); });
        return g;
      });
      draw();
    };
    const draw = () => {
      const r = e !== null && f !== null ? m.WAYS[way][1](c[0], e, f) : null;
      marks.forEach((g, s) => { g.classList.toggle("is-in", nums[s] === e || nums[s] === f); g.classList.toggle("is-out", nums[s] === r); });
      say(says, m.cubeSays(c[0], e, f, way));
    };
    box.prepend(choice(m.CLOCKS.map((x) => [x, `$${x[0]}$ hours`]), c, (x) => ((c = x), begin())), choice(m.WAYS.map((w, i) => [i, w[0]]), way, (i) => ((way = i), draw())), says);
    begin();
  },

  repair(box) {
    let x = 0.4;
    const says = line(), art = picture(box, "0 0 520 440", "The curve that repairs, and a walk along it"), X = (v) => 160 + 200 * v, Y = (v) => 290 - 200 * v;
    const fixed = S("g", {}, art), g = S("g", {}, art);
    S("path", { d: `M${Array.from({ length: 101 }, (_, i) => -0.8 + 0.026 * i).map((v) => `${X(v).toFixed(1)} ${Y(m.repair(v)).toFixed(1)}`).join("L")}`, class: "repair__curve" }, fixed);
    S("line", { x1: X(-0.6), y1: Y(-0.6), x2: X(1.4), y2: Y(1.4), class: "repair__line" }, fixed);
    for (const v of [0, 1]) { S("circle", { cx: X(v), cy: Y(v), r: 8, class: "repair__goal" }, fixed); text({ x: X(v) + (v ? -22 : 22), y: Y(v) + (v ? -14 : 28), class: "repair__name" }, v, fixed); }
    const draw = () => {
      g.replaceChildren();
      let a = x, d = `M${X(a)} ${Y(a)}`;
      for (let i = 0; i < 12 && Math.abs(a) < 2; i++) { const b = Math.max(-1, Math.min(2, m.repair(a))); d += `L${X(a)} ${Y(b)}L${X(b)} ${Y(b)}`; a = b; }
      S("path", { d, class: "repair__walk" }, g);
      S("circle", { cx: X(x), cy: Y(x), r: 9, class: "repair__start" }, g);
      say(says, m.repairSays(x));
    };
    box.prepend(slider("$x$", -0.65, 1.65, 0.01, x, (v) => ((x = v), draw())), says);
    draw();
  },

  band(box) {
    let k = 1, a = 0;
    const says = line(), art = picture(box, "0 0 640 380", "A line that turns while it goes round a circle"), g = S("g", {}, art);
    // the line at the angle t of the way turns in the plane spanned by the outward direction and the vertical
    const at = (t, s) => { const u = (t * Math.PI) / 180, w = (k * u) / 2, r = 2 + s * Math.cos(w), z = s * Math.sin(w); return [320 + 105 * r * Math.sin(u), 190 + 105 * (0.52 * r * Math.cos(u)) - 92 * z, r * Math.cos(u)]; };
    const poly = (ps, cls) => S("path", { d: `M${ps.map((p) => `${p[0].toFixed(1)} ${p[1].toFixed(1)}`).join("L")}Z`, class: cls }, g);
    const draw = () => {
      g.replaceChildren();
      const N = 96, strips = Array.from({ length: N }, (_, i) => { const t = (360 * i) / N, u = (360 * (i + 1)) / N; return { t, u, deep: at((t + u) / 2, 0)[2] }; }).sort((p, q) => p.deep - q.deep);
      for (const { t, u } of strips) poly([at(t, -0.7), at(u, -0.7), at(u, 0.7), at(t, 0.7)], `band__strip${t < a ? " is-past" : ""}`);
      const arrow = (t, cls) => { const p = at(t, 0), q = at(t, 0.7); S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, g); S("circle", { cx: q[0], cy: q[1], r: 8, class: `${cls} band__tip` }, g); };
      arrow(0, "band__first"), arrow(a, "band__arrow");
      say(says, m.bandSays(k, a));
    };
    const s = slider("The way", 0, 360, 2, a, (v) => ((a = v), draw()));
    box.prepend(choice([[1, "Half a turn"], [2, "A whole turn"], [0, "No turn"]], k, (v) => ((k = v), draw())), s, says);
    draw();
  },
};
