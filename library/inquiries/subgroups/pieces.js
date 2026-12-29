// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "small mid") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const push = (node, label, act) => (press(node, label, act), node);
const any = (n) => Math.floor(Math.random() * n);

export const pieces = {
  paint(box) {
    const c = [1, 0, 0, 0, 0, 0, 0, 0], met = new Set();
    const svg = used(box, "0 0 420 420", "A square tile cut into eight triangles"), says = line(), list = el('<ul class="moves"></ul>'), more = el('<p class="quiet"></p>');
    const edge = (k) => { const t = (Math.PI * k) / 4, m = Math.max(Math.abs(Math.cos(t)), Math.abs(Math.sin(t))); return [210 + (195 * Math.cos(t)) / m, 210 - (195 * Math.sin(t)) / m]; };
    const small = (t) => t.map((q) => q.map((v, i) => (0.95 * v + (0.05 * (t[0][i] + t[1][i] + t[2][i])) / 3).toFixed(1)).join()).join(" ");
    const tri = c.map((_, k) => push(S("polygon", { points: small([[210, 210], edge(k), edge(k + 1)]) }, svg), `Triangle ${k + 1}`, () => ((c[k] = 1 - c[k]), draw())));
    const items = X.MOVES.map(([name]) => { const i = el(`<li>${name}</li>`); list.append(i); return i; });
    const draw = () => {
      const k = X.kept(c);
      met.add(k.join());
      tri.forEach((t, i) => (t.setAttribute("class", `press tri${c[i] ? " tri--on" : ""}`), t.setAttribute("aria-pressed", !!c[i])));
      items.forEach((it, i) => it.classList.toggle("on", k.includes(i)));
      say(says, `This picture forgives $${k.length}$ of the $8$ movements${k.length === 1 ? ": only to do nothing" : ""}.`);
      say(more, `Different answers found so far: $${met.size}$.`);
    };
    box.append(says, list, more, buttons([["Blank tile", () => (c.fill(0), draw())]]));
    draw();
  },

  net(box) {
    let at = null, steps = 0;
    const N = ["1", "r", "rr", "s", "rs", "rrs"], names = [0, X.R, X.mul(X.R, X.R), X.F, X.mul(X.R, X.F), X.mul(X.mul(X.R, X.R), X.F)];
    const nm = (g) => N[names.indexOf(g)], pos = new Map(names.map((g, i) => { const t = (2 * Math.PI * (i % 3)) / 3, q = i < 3 ? 175 : 72; return [g, [210 + q * Math.sin(t), 232 - q * Math.cos(t)]]; }));
    // the order in which the points are fixed, each from one before it along an arrow
    const path = [[0, X.R], [X.R, X.R], [0, X.F], [X.F, X.R], [X.mul(X.F, X.R), X.R]].map(([x, s]) => [x, s, X.mul(x, s)]);
    const svg = used(box, "0 0 420 360", "The net of the six shuffles of three cards"), says = line(), under = group(svg);
    const way = (x, y, cls) => {
      const [p, q] = [pos.get(x), pos.get(y)], l = Math.hypot(q[0] - p[0], q[1] - p[1]), e = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], a = p.map((v, i) => v + 27 * e[i]), b = q.map((v, i) => v - 27 * e[i]);
      S("line", { x1: a[0], y1: a[1], x2: b[0] - (cls === "round" ? 9 * e[0] : 0), y2: b[1] - (cls === "round" ? 9 * e[1] : 0), class: `way way--${cls}` }, under);
      if (cls === "round") S("polygon", { points: [b, [b[0] - 17 * e[0] - 8 * e[1], b[1] - 17 * e[1] + 8 * e[0]], [b[0] - 17 * e[0] + 8 * e[1], b[1] - 17 * e[1] - 8 * e[0]]].map((v) => v.map((z) => z.toFixed(1)).join()).join(" "), class: "tip" }, under);
    };
    for (const x of names) {
      way(x, X.mul(x, X.R), "round");
      if (names.indexOf(x) < 3) way(x, X.mul(x, X.F), "swap");
    }
    const towns = new Map(names.map((g) => {
      const [cx, cy] = pos.get(g), t = group(svg);
      const d = S("circle", { cx, cy, r: 25 }, t), w = word(t, [cx, cy + 7], "", "tag");
      press(t, `Point ${nm(g)}`, () => ((at = g), (steps = 0), draw()));
      return [g, { t, d, w }];
    }));
    const draw = () => {
      const now = new Map();
      if (at !== null) { now.set(at, 0); path.slice(0, steps).forEach(([, , y]) => now.set(X.mul(at, y), y)); }
      towns.forEach(({ t, d, w }, g) => {
        w.textContent = at === null ? nm(g) : now.has(g) ? nm(now.get(g)) : "";
        t.setAttribute("class", "press spot");
        d.setAttribute("class", now.has(g) ? "town town--on" : "town");
        w.setAttribute("class", now.has(g) ? "tag tag--light" : "tag");
      });
      if (at === null) return say(says, "Press the point to which $1$ shall go.");
      const [x, s, y] = path[Math.max(0, steps - 1)];
      say(says, steps === 0 ? `The point $1$ now stands where $${nm(at)}$ was. Follow the arrows.` : `From $${nm(x)}$ ${s === X.R ? "an arrow" : "a thick line"} leads to $${nm(y)}$. So $${nm(y)}$ must go here.${steps === 5 ? " All six points have found their places, and every arrow is kept." : ""}`);
    };
    box.append(says, buttons([["Follow an arrow", () => { if (at !== null && steps < 5) steps++; draw(); }], ["As it was", () => ((at = null), draw())]]));
    draw();
  },

  sift(box) {
    let cards = X.play([1, 2, 3, 4, 5, 6], X.GROUP[77].p), hand = 0;
    const row = el('<div class="cards" aria-hidden="true"></div>'), says = line();
    const right = () => { let i = 0; while (i < 6 && cards[i] === i + 1) i++; return i; };
    const draw = (text) => {
      const k = right();
      row.replaceChildren(...cards.map((c, i) => el(`<span class="${i < k ? "ok" : ""}">${c}</span>`)));
      say(says, `${text} The row is $${cards.join("\\ ")}$.`);
    };
    const by = (p, l) => () => ((cards = X.play(cards, p)), hand++, draw(right() === 6 ? `In order after $${hand}$ moves.` : `Move $${l}$.`));
    const next = () => {
      const i = right();
      if (i === 6) return draw("Everything is in order.");
      const e = X.stair(i, cards.indexOf(i + 1));
      if (!e) return draw(`Cards $1$ to $${i}$ stand right, and no element that keeps them there brings card $${i + 1}$ to its place. This order cannot be reached.`);
      cards = X.play(cards, e.p);
      hand += e.w.length;
      draw(`$${e.w}$, read from left to right, brings card $${i + 1}$  to place $${i + 1}$.${i ? ` At the end ${i === 1 ? "card $1$ stands" : `cards $1$ ${i === 2 ? "and" : "to"} $${i}$ stand`} right again.` : ""}`);
    };
    const mix = () => {
      const c = [1, 2, 3, 4, 5, 6];
      for (let i = 5; i; i--) { const j = any(i + 1); [c[i], c[j]] = [c[j], c[i]]; }
      cards = c;
      hand = 0;
      draw("Any of the $720$ orders, at random.");
    };
    box.prepend(row);
    box.append(says, buttons([["Move a", by(X.A, "a")], ["Move b", by(X.B, "b")], ["Next step of the staircase", next]]), buttons([["Another order", mix]]));
    draw("Bring the cards into the order from $1$ to $6$.");
  },

  grid(box) {
    let u = [2, 1], v = [-1, 2];
    const svg = used(box, "0 0 460 460", "Points with whole coordinates, two arrows, and the points that they reach"), says = line(), under = group(svg), U = 36, to = ([x, y]) => [230 + U * x, 230 - U * y];
    const arrow = (w, cls) => {
      const [x, y] = to(w), l = Math.hypot(...w);
      if (!l) return;
      const e = [w[0] / l, -w[1] / l], b = [x - 13 * e[0], y - 13 * e[1]];
      S("line", { x1: 230, y1: 230, x2: b[0] - 10 * e[0], y2: b[1] - 10 * e[1], class: `arm arm--${cls}` }, under);
      S("polygon", { points: [b, [b[0] - 15 * e[0] - 8 * e[1], b[1] - 15 * e[1] + 8 * e[0]], [b[0] - 15 * e[0] + 8 * e[1], b[1] - 15 * e[1] - 8 * e[0]]].map((p) => p.map((z) => z.toFixed(1)).join()).join(" "), class: `head--${cls}` }, under);
    };
    const near = ([x, y]) => [Math.round((x - 230) / U), Math.round((230 - y) / U)].map((z) => Math.max(-3, Math.min(3, z)));
    const grips = [["first", () => u, (p) => (u = p)], ["second", () => v, (p) => (v = p)]].map(([name, get, set]) => grip(svg, { cls: `hand hand--${name}`, step: U, label: () => `Head of the ${name} arrow, at ${get().join(", ")}`, at: () => to(get()), to: (p) => (set(near(p)), draw()) }));
    const draw = () => {
      under.replaceChildren();
      S("polygon", { points: [[0, 0], u, [u[0] + v[0], u[1] + v[1]], v].map((p) => to(p).join()).join(" "), class: "field" }, under);
      for (let x = -6; x <= 6; x++) for (let y = -6; y <= 6; y++) { const m = X.marked(u, v, [x, y]), [cx, cy] = to([x, y]); S("circle", { cx, cy, r: m ? 9 : 3.5, class: m ? "lit" : "dim" }, under); }
      arrow(u, "first"), arrow(v, "second");
      grips.forEach((g) => g.draw());
      const D = Math.abs(X.det(u, v));
      say(says, `The arrows are $(${u})$ and $(${v})$, and the field has the area $${D}$. ${D ? (D === 1 ? "Every point is marked." : `One point in $${D}$ is marked.`) : "All marked points lie on one line, or there is only one."}`);
    };
    box.append(says);
    draw();
  },

  lines(box) {
    let p = 3, on = [];
    const says = line(), svg = used(box, "0 0 420 420", "A board with p times p points, and lines through the point at the lower left"), layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      const u = 400 / p, of = new Map();
      on.forEach((q, i) => X.lineOf(p, q).slice(1).forEach((z) => of.set(z.join(), i)));
      for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) {
        const k = of.get(`${x},${y}`), o = !x && !y, g = group(layer), [cx, cy] = [10 + u * (x + 0.5), 410 - u * (y + 0.5)];
        S("circle", { cx, cy, r: u * 0.4, class: o ? "home" : k === undefined ? "bare" : `line line--${k}` }, g);
        if (k !== undefined || o) word(g, [cx, cy + 8], o ? "0" : k + 1, "tag tag--light");
        if (!o) press(g, `Point ${x}, ${y}${k === undefined ? "" : `, on line ${k + 1}`}`, () => { if (k === undefined) on.push([x, y]); else on.splice(k, 1); draw(); layer.children[x * p + y].focus({ preventScroll: true }); });
      }
            const free = X.bare(p, on);
      say(says, `${on.length === 1 ? "$1$ line" : `$${on.length}$ lines`}. ${free ? `$${free}$ of the $${p * p}$ points ${free === 1 ? "lies" : "lie"} on none of them.` : "The board is covered."}`);
    };
    box.append(says, choice([2, 3, 5].map((q) => [q, `$p = ${q}$`]), p, (q) => ((p = q), (on = []), draw())), caption("Press a point again to take its line away."));
    draw();
  },

  sums(box) {
    let n = 12;
    const on = new Set([0, 1, 5]), says = line(), svg = used(box, "0 0 420 420", "A clock: inside the chosen hours, outside their sums"), layer = group(svg);
    const draw = () => {
      layer.replaceChildren();
      const s = X.sums(n, [...on]), at = (h, r) => [210 + r * Math.sin((2 * Math.PI * h) / n), 210 - r * Math.cos((2 * Math.PI * h) / n)];
      for (let h = 0; h < n; h++) {
        const [x, y] = at(h, 180), [cx, cy] = at(h, 122), g = group(layer);
        S("circle", { cx: x, cy: y, r: 13, class: s.includes(h) ? "sum" : "bare" }, layer);
        S("circle", { cx, cy, r: 25, class: on.has(h) ? "chosen" : "bare" }, g), word(g, [cx, cy + 7], h, on.has(h) ? "tag tag--light" : "tag");
        push(g, `Hour ${h}`, () => (on.has(h) ? on.delete(h) : on.add(h), draw(), layer.querySelectorAll("[role=button]")[h].focus({ preventScroll: true }))).setAttribute("aria-pressed", on.has(h));
      }
      word(layer, [210, 202], "sums outside", "small mid"), word(layer, [210, 228], "chosen inside", "small mid");
      const k = on.size, q = s.length / k;
      say(says, k ? `$${k}$ ${k === 1 ? "hour" : "hours"} chosen, $${s.length}$ ${s.length === 1 ? "sum" : "sums"}. That is ${Number.isInteger(q) ? `$${q}$` : `$\\frac{${s.length / X.gcd(s.length, k)}}{${k / X.gcd(s.length, k)}}$`} times as many.` : "Choose at least one hour.");
    };
    box.append(says, buttons([["Clear", () => (on.clear(), draw())]]));
    draw();
  },

  steps(box) {
    const A = { a: ["\\frac25", 0.4], b: ["\\frac{17}{12}", 17 / 12], c: ["\\sqrt2", Math.SQRT2], d: ["\\frac{1 + \\sqrt5}2", (1 + Math.sqrt(5)) / 2] };
    let key = "a", N = 3;
    const svg = picture(box, "0 0 640 130", "The line from 0 to 2, with the points that are reached"), says = line();
    const draw = () => {
      svg.replaceChildren();
      S("line", { x1: 20, x2: 620, y1: 60, y2: 60, class: "axis" }, svg);
      const r = X.reach(A[key][1], N);
      r.forEach((x) => S("line", { x1: 20 + 300 * x, x2: 20 + 300 * x, y1: 32, y2: 88, class: "mark" }, svg));
      [0, 1, 2].forEach((x) => word(svg, [20 + 300 * x, 120], x, "tag"));
      const gap = Math.min(...r.slice(1).map((x, i) => x - r[i]));
      say(says, `At most $${N}$ steps of each kind, in both directions: $${r.length}$ points between $0$ and $2$. The smallest gap is about $${gap.toFixed(4)}$.`);
    };
    box.append(says, caption("The second step:"), choice(Object.entries(A).map(([k, [t]]) => [k, `$${t}$`]), key, (k) => ((key = k), draw())), slider("Steps allowed", 1, 40, 1, N, (v) => ((N = v), draw())));
    draw();
  },
};
