// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "tag mid") => (S("text", { x, y, class: cls }, to).textContent = text);
const seg = (to, p, q, cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, to);
const dot = (to, [cx, cy], r, cls) => S("circle", { cx, cy, r, class: cls }, to);
const times = (n, one, many) => `$${n}$ ${n === 1 ? one : many}`;

export const pieces = {
  globe(box) {
    const svg = picture(box, "0 0 620 560", "The earth from above the north pole, with its hours"), says = line(), o = [310, 285];
    let line0 = 11, at = 0, watch = 0, line1 = 0;
    // noon at the place 0, drawn to the right; east is anticlockwise
    const on = (h, r) => [o[0] + r * Math.cos((Math.PI * h) / 12), o[1] - r * Math.sin((Math.PI * h) / 12)];
    const wedge = (h, r, R) => `M${on(h - 0.5, r)}L${on(h - 0.5, R)}A${R} ${R} 0 0 0 ${on(h + 0.5, R)}L${on(h + 0.5, r)}A${r} ${r} 0 0 1 ${on(h - 0.5, r)}Z`;
    const day = (h) => Math.floor((12 + X.ahead(h, line0)) / 24);
    const draw = () => {
      svg.replaceChildren();
      dot(svg, [596, o[1]], 15, "sun");
      dot(svg, o, 132, "earth");
      for (let h = 0; h < 24; h++) {
        S("path", { d: wedge(h, 132, 205), class: `zone zone--${day(h) < 0 ? "mon" : day(h) > 0 ? "wed" : "tue"}` }, svg);
        const [x, y] = on(h, 168);
        word(svg, [x, y + 6], String((12 + h) % 24), "tag mid small light");
      }
      seg(svg, on(line0 + 0.5, 120), on(line0 + 0.5, 232), "dateline");
      const [x, y] = on(at, 104);
      dot(svg, [x, y], 13, "you");
      word(svg, [o[0], o[1] - 6], "hours", "tag mid small");
      word(svg, [o[0], o[1] + 16], "of the day", "tag mid small");
      for (const [k, name, cls] of [[0, "Monday", "mon"], [1, "Tuesday", "tue"], [2, "Wednesday", "wed"]]) S("rect", { x: 12, y: 14 + 28 * k, width: 20, height: 20, class: `zone zone--${cls}` }, svg), word(svg, [40, 31 + 28 * k], name, "tag small");
      const turns = watch / 24, home = at === 0;
      say(says, `You are $${Math.abs(at > 12 ? at - 24 : at)}$ hours to the ${at > 12 ? "west" : "east"} of $0$. Watch: $${watch > 0 ? "+" : ""}${watch}$ hours in all. Date line: $${line1 > 0 ? "+" : ""}${line1}$ days in all.${home && watch ? ` You are back, after ${times(Math.abs(turns), "turn", "turns")} to the ${turns > 0 ? "east" : "west"}.` : ""}`);
    };
    const step = (d) => () => {
      const next = X.mod(at + d, 24), jump = (X.ahead(next, line0) - X.ahead(at, line0) - d) / 24;
      at = next;
      watch += d;
      line1 += jump;
      draw();
    };
    const go = (d) => () => { do step(d)(); while (at !== 0); };
    box.append(says, buttons([["One hour to the east", step(1)], ["One hour to the west", step(-1)], ["On to 0, by the east", go(1)], ["On to 0, by the west", go(-1)], ["Begin again", () => ((at = 0), (watch = 0), (line1 = 0), draw())]]),
      slider("Date line", 0, 22, 1, line0, (v) => ((line0 = Number(v)), (at = 0), (watch = 0), (line1 = 0), draw())));
    draw();
  },

  bells(box) {
    const svg = picture(box, "0 0 640 330", "The hours of a week, a row for each day"), says = line();
    let k = 7, d = 0;
    const spot = document.createElement("div");
    const draw = () => {
      svg.replaceChildren();
      const ring = X.bells(d, k), at = (t) => [62 + 24 * (t % 24), 52 + 33 * Math.floor(t / 24)];
      for (let h = 0; h < 24; h += 3) word(svg, [at(h)[0], 24], String(h), "tag mid small pale");
      for (let t = 0; t < 24 * k; t++) S("rect", { x: at(t)[0] - 11, y: at(t)[1] - 14, width: 22, height: 28, rx: 3, class: "hour" }, svg);
      for (let r = 0; r < k; r++) word(svg, [22, at(24 * r)[1] + 6], String(r + 1), "tag mid small");
      ring.slice(0, 24).forEach((t, i) => dot(svg, at(t), i ? 8 : 10, i ? "bell" : "bell bell--first"));
      const [x, y] = at(ring[24]);
      dot(svg, [x, y], 13, "last");
      const ok = ring[24] === 0;
      say(says, `A bell every ${d ? `$${1 + 24 * d}$ hours` : "hour"}. After $24$ bells it rings at $0$ o'clock on the day $${Math.floor(ring[24] / 24) + 1}$. ${ok ? "That is where it began, so the choice fits." : "It did not begin there, so the choice does not fit."}`);
    };
    const keys = () => spot.replaceChildren(slider("Days", 0, k - 1, 1, d, (v) => ((d = Number(v)), draw())));
    box.append(says, spot, choice([5, 6, 7, 8].map((n) => [n, `${n} days in a week`]), k, (v) => ((k = Number(v)), (d = 0), keys(), draw())));
    keys();
    draw();
  },

  signs(box) {
    const svg = used(box, "0 0 640 330", "Eight units, and two ways to multiply three of them"), says = line();
    let three = [];
    const seen = new Set();
    const name = (v) => `${v & 1}${(v >> 1) & 1}${(v >> 2) & 1}`;
    const unit = (to, x, y, v, minus = 0, cls = "") => {
      S("rect", { x: x - 34, y: y - 22, width: 68, height: 44, rx: 8, class: `unit ${cls}` }, to);
      word(to, [x, y + 7], v === 0 ? (minus ? "−1" : "1") : `${minus ? "−" : ""}${name(v)}`);
    };
    const draw = (focus) => {
      svg.replaceChildren();
      for (let v = 1; v < 8; v++) {
        const g = group(svg, { class: "key", "data-at": v });
        unit(g, 50 + 90 * (v - 1), 40, v);
        press(g, `Unit ${name(v)}`, () => {
          if (three.length === 3) three = [];
          three.push(v);
          if (three.length === 3) seen.add(String(three));
          draw(v);
        });
      }
      const [x, y, z] = three, full = three.length === 3;
      const row = (h, first) => {
        const spots = [60, 180, 300];
        S("rect", { x: first ? 16 : 136, y: h - 32, width: 208, height: 64, rx: 14, class: "bracket" }, svg);
        spots.forEach((s, i) => (three[i] ? unit(svg, s, h, three[i]) : S("rect", { x: s - 34, y: h - 22, width: 68, height: 44, rx: 8, class: "empty" }, svg)));
        word(svg, [368, h + 8], "=", "tag mid big");
        if (full) {
          const inner = first ? [x ^ y, X.sign(x, y)] : [y ^ z, X.sign(y, z)], all = first ? X.left(x, y, z) : X.right(x, y, z);
          word(svg, [455, h + 7], first ? `(${inner[1] ? "−" : ""}${name(inner[0])}) ${name(z)}` : `${name(x)} (${inner[1] ? "−" : ""}${name(inner[0])})`, "tag mid");
          word(svg, [532, h + 8], "=", "tag mid big");
          unit(svg, 590, h, x ^ y ^ z, all, X.left(x, y, z) === X.right(x, y, z) ? "same" : "other");
        }
      };
      row(140, true);
      row(250, false);
      if (focus) svg.querySelector(`[data-at="${focus}"]`).focus();
      say(says, full ? (X.left(x, y, z) === X.right(x, y, z) ? "Both brackets give the same." : "The two brackets give opposite results.") + ` Triples tried so far: $${seen.size}$.` : three.length ? "Go on, until there are three." : "Press one of the seven units. Here $110$ stands for $u_{110}$.");
    };
    box.append(says, buttons([["Begin again", () => ((three = []), seen.clear(), draw())]]));
    draw();
  },

  steps(box) {
    const svg = picture(box, "0 0 640 420", "A rule with hidden mistakes, and a straight line"), says = line(), rules = [0.618, 1.27, -0.45].map((a) => [a, X.noisy(a)]);
    let which = 0, k = 0;
    const draw = () => {
      svg.replaceChildren();
      const [, f] = rules[which], tall = 1.3 * 32, g = f(2 ** k) / 2 ** k, at = (n, v) => [40 + 18 * n, 210 - (v / tall) * 190];
      seg(svg, at(0, 0), at(32, 0), "axis");
      seg(svg, at(0, -tall), at(0, tall), "axis");
      const id = "steps-window";
      S("rect", { x: 40, y: 12, width: 590, height: 396 }, S("clipPath", { id }, svg));
      seg(S("g", { "clip-path": `url(#${id})` }, svg), at(0, 0), at(32, 32 * g), "guess");
      let worst = 0;
      for (let n = 0; n <= 32; n++) dot(svg, at(n, f(n)), n === 2 ** k ? 9 : 5, n === 2 ** k ? "chosen" : "ink"), (worst = Math.max(worst, Math.abs(f(n) - n * g)));
      for (const n of [8, 16, 24, 32]) word(svg, [at(n, 0)[0], 234], String(n), "tag mid small pale");
      say(says, `$f(${2 ** k}) = ${f(2 ** k)}$, so the line has the slope $${f(2 ** k)}/${2 ** k}${k ? ` \\approx ${g.toFixed(4)}` : ""}$. Up to $n = 32$ it misses the points by at most $${worst.toFixed(2)}$.`);
    };
    box.append(says, slider("k", 0, 12, 1, k, (v) => ((k = Number(v)), draw())), choice([[0, "First rule"], [1, "Second rule"], [2, "Third rule"]], 0, (v) => ((which = Number(v)), draw())));
    draw();
  },

  clicks(box) {
    const svg = picture(box, "0 0 640 330", "Two rules, one after the other, in both orders"), says = line();
    const sizes = [["1/2", 0.5, "½"], ["\\sqrt2", Math.SQRT2, "√2"], ["3/2", 1.5, "1½"], ["\\sqrt5", Math.sqrt(5), "√5"]];
    let i = 1, j = 3, n = 1, most = 0;
    const draw = () => {
      svg.replaceChildren();
      const f = X.floor(sizes[i][1]), g = X.floor(sizes[j][1]), gf = g(f(n)), fg = f(g(n)), top = Math.max(12, Math.ceil(sizes[i][1] * sizes[j][1] * 20), Math.ceil(20 * sizes[i][1]), Math.ceil(20 * sizes[j][1])), x = (v) => 30 + (580 * v) / top;
      most = Math.max(most, Math.abs(gf - fg));
      for (const y of [50, 165, 280]) {
        seg(svg, [30, y], [610, y], "axis");
        for (let v = 0; v <= top; v++) seg(svg, [x(v), y - (v % 10 ? 5 : 11)], [x(v), y + (v % 10 ? 5 : 11)], "tick");
      }
      for (const [mid, end, cls] of [[f(n), gf, "one"], [g(n), fg, "two"]]) {
        S("path", { d: `M${x(n)} 50L${x(mid)} 165L${x(end)} 280`, class: `way way--${cls}` }, svg);
        dot(svg, [x(mid), 165], 7, `fill--${cls}`);
        dot(svg, [x(end), 280], 7, `fill--${cls}`);
      }
      dot(svg, [x(n), 50], 8, "ink");
      word(svg, [x(n), 28], String(n));
      word(svg, [x(gf), 315], gf === fg ? String(gf) : "", "tag mid");
      if (gf !== fg) { const [lo, hi] = gf < fg ? [gf, fg] : [fg, gf]; word(svg, [x(lo) - 4, 315], String(lo), "tag end"); word(svg, [x(hi) + 4, 315], String(hi), "tag"); }
      say(says, `With $f(n) = \\lfloor ${sizes[i][0]}\\,n \\rfloor$ and $g(n) = \\lfloor ${sizes[j][0]}\\,n \\rfloor$: $g(f(${n})) = ${gf}$ and $f(g(${n})) = ${fg}$. Largest distance so far: $${most}$.`);
    };
    const pick = (get, set) => choice(sizes.map((s, q) => [q, `${get} with ${s[2]}`]), get === "f" ? i : j, (v) => (set(Number(v)), (most = 0), draw()));
    box.append(says, slider("n", 1, 20, 1, n, (v) => ((n = Number(v)), draw())), pick("f", (v) => (i = v)), pick("g", (v) => (j = v)));
    draw();
  },

  clocks(box) {
    const svg = picture(box, "0 0 640 470", "The average speed of a pushed clock"), says = line();
    let k = 0, w = 0.3;
    const at = (a, b) => [60 + 560 * a, 420 - 390 * b];
    const draw = () => {
      svg.replaceChildren();
      seg(svg, at(0, 0), at(1, 0), "axis");
      seg(svg, at(0, 0), at(0, 1), "axis");
      for (const [b, name] of [[0, "0"], [1 / 3, "⅓"], [1 / 2, "½"], [2 / 3, "⅔"], [1, "1"]]) seg(svg, at(0, b), at(1, b), "faint"), word(svg, [44, at(0, b)[1] + 6], name, "tag end small"), word(svg, [at(b, 0)[0], 446], name, "tag mid small");
      const points = Array.from({ length: 281 }, (_, i) => at(i / 280, X.speed(i / 280, k, 400)));
      S("polyline", { points: points.join(" "), class: "curve" }, svg);
      const r = X.speed(w, k, 4000);
      seg(svg, at(w, 0), at(w, r), "now");
      dot(svg, at(w, r), 8, "chosen");
      say(says, `$k = ${k.toFixed(2)}$ and $\\Omega = ${w.toFixed(3)}$. After $4000$ days the average speed is about $${Math.abs(r).toFixed(3)}$.`);
    };
    box.append(says, slider("k", 0, 0.99, 0.01, k, (v) => ((k = Number(v)), draw())), slider("Ω", 0, 1, 0.005, w, (v) => ((w = Number(v)), draw())));
    draw();
  },

  words(box) {
    const svg = picture(box, "0 0 640 290", "Two words and their product"), says = line(), show = { a: "a", b: "b", A: "a⁻¹", B: "b⁻¹" };
    let words = ["", ""], now = 0;
    const draw = () => {
      svg.replaceChildren();
      const all = [...words, X.reduce(words[0] + words[1])];
      all.forEach((w, r) => {
        const y = 50 + 95 * r, wide = Math.min(46, 560 / Math.max(w.length, 1));
        word(svg, [26, y + 7], ["u", "v", "uv"][r], `tag mid big ${r === now ? "is-now" : ""}`);
        [...w].forEach((c, i) => {
          const pair = w.slice(i, i + 2), x = 62 + wide * i;
          if (pair === "ab" || pair === "BA") S("rect", { x: x - 1, y: y - 27, width: 2 * wide - 4, height: 54, rx: 9, class: pair === "ab" ? "plus" : "minus" }, svg);
        });
        [...w].forEach((c, i) => word(svg, [60 + wide * (i + 0.5), y + 7], show[c], "tag mid"));
        if (!w) word(svg, [62, y + 7], "empty", "tag small pale");
      });
      const [p, q, s] = all.map(X.count);
      say(says, `$h(u) = ${p}$, $h(v) = ${q}$, $h(uv) = ${s}$. ${s === p + q ? "No mistake." : `The mistake $h(uv) - h(u) - h(v)$ is $${s - p - q}$.`}`);
    };
    const type = (c) => () => {
      const w = X.reduce(words[now] + c);
      if (w.length > 7) return say(says, "There is no room for more than seven letters.");
      words[now] = w;
      draw();
    };
    box.append(says, choice([[0, "Write u"], [1, "Write v"]], 0, (v) => ((now = Number(v)), draw())), buttons([["a", type("a")], ["b", type("b")], ["a⁻¹", type("A")], ["b⁻¹", type("B")], ["Delete this word", () => ((words[now] = ""), draw())]]));
    draw();
  },
};
