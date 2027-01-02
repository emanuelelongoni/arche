// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "word") => (S("text", { x, y, class: cls }, svg).textContent = text);
const names = (o) => Object.entries(o).map(([k, v]) => [k, v.name]);

export const pieces = {
  names(box) {
    let seed = 7, all = X.island(seed), g = 0;
    const svg = picture(box, "0 0 800 420", "Four hundred names, each with a disc as large as its number of people"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const now = all[g], sum = now.reduce((a, b) => a + b, 0), left = now.filter(Boolean).length, top = Math.max(...now);
      now.forEach((k, i) => {
        const x = 15 + (i % 28) * 28.5, y = 15 + Math.floor(i / 28) * 28;
        S("rect", { x: x - 12, y: y - 12, width: 24, height: 24, class: k ? "home" : "home home--gone" }, svg);
      });
      now.forEach((k, i) => k && S("circle", { cx: 15 + (i % 28) * 28.5, cy: 15 + Math.floor(i / 28) * 28, r: 4.2 * Math.sqrt(k), class: k === top ? "folk folk--top" : "folk" }, svg));
      says.innerHTML = inline(`Generation $${g}$: $${sum}$ people and $${left}$ ${left === 1 ? "name" : "names"}. ${left ? `So each name that is left has $${(sum / left).toFixed(1)}$ people on average. The largest has $${top}$.` : "The island is empty."}`);
    };
    const s = slider("The generation", 0, X.LAST, 1, g, (v) => ((g = v), draw()));
    box.append(says, s, buttons([["Another island", () => ((all = X.island(++seed)), draw())]]));
    draw();
  },

  roof(box) {
    let n = 4, M = 6;
    const svg = picture(box, "0 0 700 440", "The histories side by side, the largest numbers first"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const sx = (x) => 50 + 620 * x, sy = (y) => 400 - 380 * (y / 40), p = [[sx(0), sy(0)], [sx(0), 0]];
      let k = 400;
      while (k > 0 && X.more(n, k - 1) < 1e-4) k--;
      const up = [], low = [];
      for (; k > 0; k--) up.push([sx(X.more(n, k)), sy(k)], [sx(X.more(n, k - 1)), sy(k)]);
      const shape = [[sx(0), sy(0)], [sx(0), up.length ? up[0][1] : sy(0)], ...up, [up.length ? up.at(-1)[0] : sx(0), sy(0)]];
      for (const [x, y] of shape) low.push([x, Math.max(y, sy(M))]);
      S("polygon", { points: pts(shape.map(([x, y]) => [x, Math.max(-20, y)])), class: "above" }, svg);
      S("polygon", { points: pts(low), class: "below" }, svg);
      S("line", { x1: 40, x2: 680, y1: sy(0), y2: sy(0), class: "axis" }, svg), S("line", { x1: 50, x2: 50, y1: 0, y2: 410, class: "axis" }, svg);
      S("line", { x1: 40, x2: 680, y1: sy(M), y2: sy(M), class: "top" }, svg);
      word(svg, 675, Math.max(24, sy(M) - 10), "the roof", "word word--end"), word(svg, 675, 432, "all histories", "word word--end");
      const u = X.under(n, M);
      says.innerHTML = inline(`Generation $${n}$, roof $M = ${M}$. Under the roof there is the area $${u.toFixed(3)}$, and above it $${Math.max(0, 1 - u).toFixed(3)}$. Together it is always $1$.`);
    };
    box.append(says, slider("The generation", 0, 100, 1, n, (v) => ((n = v), draw())), slider("The roof $M$", 1, 36, 1, M, (v) => ((M = v), draw())));
    draw();
  },

  account(box) {
    let way = "side", p = 2, s = 0.5;
    const svg = picture(box, "0 0 700 430", "Two hills, one of which runs away, and the account"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const sx = (x) => 30 + 640 * ((x + 3) / 12), sy = (y) => 250 - 70 * y, a = [], b = [], c = X.ways[way].at(s), k = X.ways[way].k(s);
      const xs = [...Array.from({ length: 601 }, (_, i) => -3 + i / 50), ...Array.from({ length: 121 }, (_, i) => c + (i - 60) / 20 / k)].filter((x) => x <= 9).sort((v, w) => v - w);
      for (const x of xs) a.push([sx(x), sy(X.stay(x))]), b.push([sx(x), Math.max(-30, sy(X.stay(x) + X.run(way, x, s, p)))]);
      S("polygon", { points: pts([...b, [sx(9), sy(0)], [sx(-3), sy(0)]]), class: "runs" }, svg), S("polygon", { points: pts([...a, [sx(9), sy(0)], [sx(-3), sy(0)]]), class: "stays" }, svg);
      S("line", { x1: 20, x2: 680, y1: sy(0), y2: sy(0), class: "axis" }, svg);
      const t = X.account(way, s, p), u = 620 / 7;
      for (const [y, l] of [[300, [[t.all, "bar"]]], [350, [[t.kept, "bar bar--stays"], [t.gone, "bar bar--runs"]]]]) { let x = 30; for (const [v, cls] of l) S("rect", { x, y, width: v * u, height: 34, class: cls }, svg), (x += v * u); }
      word(svg, 30 + 8, 324, "together", "word word--on"), word(svg, 30, 416, "what stays, and what runs away");
      says.innerHTML = inline(`The integrals for $p = ${p}$: together $${t.all.toFixed(3)}$. What stays has $${t.kept.toFixed(3)}$, what runs away $${t.gone.toFixed(3)}$. The difference is $${Math.abs(t.all - t.kept - t.gone).toFixed(3)}$.`);
    };
    box.append(says, slider("How far it has run", 0, 6, 0.1, s, (v) => ((s = v), draw())), choice(names(X.ways), way, (w) => ((way = w), draw())), choice([["1", "$p = 1$"], ["2", "$p = 2$"], ["3", "$p = 3$"]], "2", (v) => ((p = +v), draw())));
    draw();
  },

  window(box) {
    let n = 1, near = "bare";
    const svg = picture(box, "0 0 700 380", "The function for n days"), says = line(), sizes = [1, 2, 3, 5, 10, 20, 50, 100, 200, 365, 1000];
    const draw = () => {
      svg.replaceChildren();
      const look = near === "glass", top = look ? 5 : 60, f = look ? X.glass : X.bare, sx = (x) => 40 + (630 * x) / top, sy = (y) => 330 - 290 * y, p = [], q = [], r = [];
      for (let i = 0; i <= 400; i++) { const x = (top * i) / 400; p.push([sx(x), sy(f(n, x))]); if (look) q.push([sx(x), sy(Math.exp((-x * x) / 2))]), r.push([sx(x), sy((1 + x) * Math.exp(-x))]); }
      if (look) S("polyline", { points: pts(r), class: "lid" }, svg);
      S("polygon", { points: pts([...p, [sx(top), sy(0)], [sx(0), sy(0)]]), class: "fill" }, svg);
      if (look) S("polyline", { points: pts(q), class: "bell" }, svg);
      S("polyline", { points: pts(p), class: "curve" }, svg);
      S("line", { x1: 30, x2: 680, y1: sy(0), y2: sy(0), class: "axis" }, svg), S("line", { x1: 40, x2: 40, y1: 20, y2: 340, class: "axis" }, svg);
      for (const v of look ? [1, 2, 3, 4, 5] : [10, 20, 30, 40, 50, 60]) S("line", { x1: sx(v), x2: sx(v), y1: 324, y2: 336, class: "axis" }, svg), word(svg, sx(v), 366, String(v), "word word--mid");
      const e = X.people(n);
      says.innerHTML = inline(look ? `$n = ${n}$. The area under the curve is $${(e / Math.sqrt(n)).toFixed(3)}$. The thin line above is the function for $n = 1$, and the golden one is the bell.` : `$n = ${n}$. The area under the whole curve is $${e.toFixed(2)}$: so many people come on average.`);
    };
    box.append(says, slider("Days in the year", 0, sizes.length - 1, 1, 0, (v) => ((n = sizes[v]), draw())), choice([["bare", "As it is"], ["glass", "Through the glass"]], near, (v) => ((near = v), draw())));
    draw();
  },

  print(box) {
    let n = 8, at = [0.3, 0.32];
    const sizes = [4, 6, 8, 12, 16, 24, 32, 48, 64, 96], W = 480, side = 0.3;
    const svg = picture(box, "0 0 1000 520", "On the left the print, on the right the original"), under = group(svg, {}), says = line();
    const paint = (f, w) => { const cv = el(`<canvas width="${w}" height="${w}"></canvas>`), c = cv.getContext("2d"), im = c.createImageData(w, w); for (let j = 0; j < w; j++) for (let i = 0; i < w; i++) { const v = 255 * (1 - f((i + 0.5) / w, (j + 0.5) / w)); im.data.set([v, v, v, 255], 4 * (j * w + i)); } c.putImageData(im, 0, 0); return cv.toDataURL(); };
    const original = paint(X.shade, 240), made = {};
    const clip = (v) => Math.max(side / 2, Math.min(1 - side / 2, v));
    const hand = grip(svg, { label: () => `The frame, ${at[0].toFixed(2)}, ${at[1].toFixed(2)}`, cls: "hand", step: 12, at: () => [10 + W * at[0], 10 + W * at[1]], to: ([x, y]) => ((at = [clip((x - 10) / W), clip((y - 10) / W)]), draw()) });
    const draw = () => {
      under.replaceChildren();
      // three samples a side in each point make the edges soft
      made[n] ??= paint((x, y) => { let s = 0; for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) s += +X.black(n, Math.min(0.99999, Math.max(0, x + a / 2160)), Math.min(0.99999, Math.max(0, y + b / 2160))); return s / 9; }, 720);
      S("image", { href: made[n], x: 10, y: 10, width: W, height: W }, under), S("image", { href: original, x: 510, y: 10, width: W, height: W }, under);
      for (const x of [10, 510]) S("rect", { x: x + W * (at[0] - side / 2), y: 10 + W * (at[1] - side / 2), width: W * side, height: W * side, class: "frame" }, under);
      hand.draw();
      const b = X.inFrame((x, y) => X.black(n, x, y), ...at, side), g = X.inFrame(X.shade, ...at, side);
      says.innerHTML = inline(`$${n}$ dots in a row. In the frame $${(100 * b).toFixed(1)}$ percent of the print is black. The original has $${(100 * g).toFixed(1)}$ percent of grey there.`);
    };
    box.append(says, slider("Dots in a row", 0, sizes.length - 1, 1, 2, (v) => ((n = sizes[v]), draw())));
    draw();
  },

  chain(box) {
    let n = 1, row = "odd";
    const svg = picture(box, "0 0 700 330", "From 1 to the left: the longest steps one after the other"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const a = Array.from({ length: n }, (_, i) => X.rows[row].a(i + 1)), sx = (x) => 60 + 560 * ((x + 1) / 2), sum = a.reduce((s, v) => s + v, 0);
      S("rect", { x: 0, y: 0, width: sx(0), height: 290, class: "far" }, svg);
      let x = 1;
      a.forEach((v, i) => { S("line", { x1: sx(x), x2: sx(x - v), y1: 30 + 28 * i, y2: 30 + 28 * i, class: x - v < -1e-12 ? "step step--past" : "step" }, svg), S("circle", { cx: sx(x), cy: 30 + 28 * i, r: 6, class: "joint" }, svg), (x -= v), S("circle", { cx: sx(x), cy: 30 + 28 * i, r: 6, class: "joint" }, svg); });
      S("line", { x1: 0, x2: 700, y1: 290, y2: 290, class: "axis" }, svg), S("line", { x1: sx(0), x2: sx(0), y1: 0, y2: 298, class: "zero" }, svg);
      for (const v of [-1, 0, 1]) word(svg, sx(v), 322, String(v).replace("-", "−"), "word word--mid");
      const q = X.past(a), v = (1 - 2 * q).toFixed(14);
      says.innerHTML = inline(`${n === 0 ? "No step yet" : `${n} ${n === 1 ? "step" : "steps"}, the last one up to $${X.rows[row].tex(n)}$`}. They reach $${sum.toFixed(4)}$ to the left at most. The integral is $\\frac\\pi2${q === 0 ? "$ exactly." : `$ times $${v}$.`}`);
    };
    box.append(says, slider("How many steps", 0, 9, 1, n, (v) => ((n = v), draw())), choice(names(X.rows), row, (v) => ((row = v), draw())));
    draw();
  },

  rings(box) {
    let t = 0;
    const svg = picture(box, "0 0 900 440", "Two rings with coloured parts, and the share where colour meets colour"), says = line(), n = X.CELLS, all = Array.from({ length: n + 1 }, (_, i) => X.meet(i));
    const arc = (r, s, from, to) => { const a = (v) => (2 * Math.PI * v) / n - Math.PI / 2, p = (q, v) => `${(210 + q * Math.cos(a(v))).toFixed(2)} ${(215 + q * Math.sin(a(v))).toFixed(2)}`; return `M${p(r, from)}A${r} ${r} 0 0 1 ${p(r, to)}L${p(s, to)}A${s} ${s} 0 0 0 ${p(s, from)}Z`; };
    const draw = () => {
      svg.replaceChildren();
      for (const [r, s] of [[195, 158], [152, 115]]) S("circle", { cx: 210, cy: 215, r: (r + s) / 2, class: "rim", style: `stroke-width:${r - s}` }, svg);
      X.ring.outer.forEach((v, i) => v && S("path", { d: arc(195, 158, i, i + 1.02), class: "paint" }, svg));
      X.ring.inner.forEach((v, i) => v && S("path", { d: arc(152, 115, i + t, i + t + 1.02), class: "paint paint--in" }, svg));
      const sx = (v) => 480 + (390 * v) / n, sy = (v) => 360 - 900 * v;
      S("line", { x1: 470, x2: 880, y1: sy(0), y2: sy(0), class: "axis" }, svg), S("line", { x1: 470, x2: 880, y1: sy(1 / 6), y2: sy(1 / 6), class: "mean" }, svg);
      S("polyline", { points: pts(all.map((v, i) => [sx(i), sy(v)])), class: "curve" }, svg), S("circle", { cx: sx(t), cy: sy(X.meet(t)), r: 9, class: "goal" }, svg);
      word(svg, 675, 404, "one full turn", "word word--mid");
      says.innerHTML = inline(`Colour meets colour on $${(100 * X.meet(t)).toFixed(1)}$ percent of the rim. Here $a = \\frac12$ and $b = \\frac13$, and the dashed line is at $ab = \\frac16$, that is $16.7$ percent.`);
    };
    box.append(says, slider("The turn", 0, n, 0.25, t, (v) => ((t = v), draw())));
    draw();
  },
};
