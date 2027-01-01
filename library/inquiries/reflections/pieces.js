// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, press, grip, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
const n = (x) => String(x).replace("-", "−");
/** Draws anew and gives the focus back to what stood at the same place. */
const keep = (box, svg, draw) => () => {
  const at = focused(box)?.dataset?.key;
  draw();
  if (at !== undefined) (svg.querySelector(`[data-key="${at}"]`) ?? svg.querySelector("[data-key]"))?.focus({ preventScroll: true });
};
/** A number at a place. A negative one can be pressed. */
const place = (svg, [x, y], a, i, act, r = 27) => {
  const g = S("g", { class: `place ${a < 0 ? "place--bad" : ""}` }, svg);
  S("circle", { cx: x, cy: y, r }, g);
  text(g, [x, y + 7], String(a).length > 3 ? "num num--long" : "num", n(a));
  if (a < 0) press(g, `Press ${n(a)}, place ${i + 1}`, act), (g.dataset.key = i);
};
const stairs = (svg, h, [x0, x1, top, low], marks) => {
  const lo = Math.min(...h), hi = Math.max(...h), w = (x1 - x0) / h.length, y = (v) => (hi === lo ? (top + low) / 2 : low - ((v - lo) / (hi - lo)) * (low - top));
  h.forEach((v, i) => {
    const a = x0 + i * w;
    seg(svg, [a + 4, y(v)], [a + w - 4, y(v)], "step");
    if (i) seg(svg, [a, y(h[i - 1])], [a, y(v)], h[i - 1] > v ? "rise rise--down" : "rise");
    text(svg, [a + w / 2, y(v) - 9], "small", n(v));
    if (marks?.(i)) seg(svg, [a, top - 24], [a, low + 10], "round");
  });
};

export const pieces = {
  row(box) {
    const svg = picture(box, "0 0 640 300", "Numbers in a row. The heights of their walk can be shown below them"), says = line(), rows = { a: [2, -3, 1, -1], b: [-1, -1, -1], c: [2, -3, -1, 4, -5] };
    let k = "a", x = rows.a, count = 0, base = 0, show = false;
    const draw = keep(box, svg, () => {
      svg.replaceChildren();
      const at = (i) => [320 + (i - (x.length - 1) / 2) * 100, 46];
      x.forEach((_, i) => i && seg(svg, at(i - 1), at(i), "link"));
      x.forEach((a, i) => place(svg, at(i), a, i, () => ((base += X.lift("row", x.length, i, a)), (x = X.press(X.row(x.length), x, i)), count++, draw())));
      if (show) stairs(svg, X.heights(x).map((v) => v + base), [60, 580, 132, 282]);
      else text(svg, [320, 210], "small small--quiet", "Here a second picture can be shown.");
      says.textContent = X.rowSay(x, count);
    });
    const again = () => ((x = rows[k]), (count = 0), (base = 0), draw());
    box.append(side(says, choice([["a", "Four numbers"], ["b", "Three times −1"], ["c", "Five numbers"]], k, (v) => ((k = v), again())), buttons([["Begin again", again], ["Show or hide the heights", () => ((show = !show), draw())]])));
    draw();
  },

  ring(box) {
    const svg = picture(box, "0 0 640 520", "Five numbers in a ring, and a part of the endless staircase below"), says = line(), rings = { a: [1, -1, 2, -3, 2], b: [2, -3, 1, 2, -1], c: [1, -2, 1, -1, 1] };
    let k = "a", x = rings.a, count = 0, base = 0;
    const draw = keep(box, svg, () => {
      svg.replaceChildren();
      const at = (i) => { const t = (i / 5) * 2 * Math.PI - Math.PI / 2; return [320 + 118 * Math.cos(t), 152 + 110 * Math.sin(t)]; };
      x.forEach((_, i) => seg(svg, at(i), at((i + 1) % 5), "link"));
      const h = X.heights(x), S5 = h[5], all = [0, 1, 2].flatMap((r) => h.slice(0, 5).map((v) => v + r * S5 + base));
      x.forEach((a, i) => place(svg, at(i), a, i, () => ((base += X.lift("ring", 5, i, a)), (x = X.press(X.ring(5), x, i)), count++, draw())));
      stairs(svg, all, [20, 620, 344, 500], (i) => i % 5 === 0 && i > 0);
      says.textContent = X.ringSay(x, count);
    });
    const again = () => ((x = rings[k]), (count = 0), (base = 0), draw());
    box.append(side(says, choice([["a", "First ring"], ["b", "Second ring"], ["c", "Third ring"]], k, (v) => ((k = v), again())), buttons([["Begin again", again]])));
    draw();
  },

  rooms(box) {
    const svg = picture(box, "0 0 640 440", "A park with walls. Home and the room where you stand are marked"), says = line();
    const sheet = [[0, 0], [640, 0], [640, 440], [0, 440]], list = X.rooms(X.walls, sheet), mid = (p) => [0, 1].map((k) => p.reduce((s, a) => s + a[k], 0) / p.length), last = (l, d) => l.reduce((b, r) => (d(r) > d(b) ? r : b));
    const cup = (a, b) => Array.from({ length: 41 }, (_, i) => { const x = a + ((b - a) * i) / 40; return [x, 372 - ((x - 320) ** 2) / 200]; }), lo = 320 - Math.sqrt(200 * 142), hi = 320 + Math.sqrt(200 * 142), top0 = 320 - Math.sqrt(200 * 372), top1 = 320 + Math.sqrt(200 * 372);
    const p = { left: [[0, 0], ...cup(top0, lo), [0, 230]], right: [[640, 0], ...cup(hi, top1).reverse(), [640, 230]], top: [...cup(top0, lo), ...cup(hi, top1)], under: cup(lo, hi), below: [[0, 230], ...cup(lo, hi), [640, 230], [640, 440], [0, 440]] };
    const parks = {
      straight: { home: last(list, (r) => mid(r.p)[0] - mid(r.p)[1]).sign, start: last(list, (r) => mid(r.p)[1] - mid(r.p)[0]).sign, shape: Object.fromEntries(list.map((r) => [r.sign, r.p])), sign: (s) => s, near: (a, b) => X.differ(a, b) === 1 },
      bent: { home: "right", start: "left", shape: p, spot: { left: [54, 180], right: [586, 180], top: [320, 110], under: [320, 296], below: [320, 410] }, sign: (s) => X.bent.signs[s], near: (a, b) => X.bent.doors[a].includes(b) },
    };
    let k = "straight", me, count, change;
    const draw = keep(box, svg, () => {
      svg.replaceChildren();
      const P = parks[k], spot = (r) => P.spot?.[r] ?? mid(P.shape[r]), apart = (r) => X.differ(P.sign(r), P.sign(P.home));
      for (const r in P.shape) {
        const g = S("g", { class: `room ${r === P.home ? "room--home" : r === me ? "room--me" : ""}` }, svg);
        S("path", { d: `M${P.shape[r].map((q) => q.map((v) => v.toFixed(1)).join(" ")).join("L")}Z` }, g);
        if (P.near(me, r)) press(g, `Go to the next room${r === P.home ? ", which is home" : ""}`, () => ((change = apart(r) - apart(me)), (me = r), count++, draw())), (g.dataset.key = r), S("circle", { cx: spot(r)[0], cy: spot(r)[1], r: 6, class: "door" }, g);
      }
      text(svg, [spot(P.home)[0], spot(P.home)[1] - 16], "small", "home");
      S("circle", { cx: spot(me)[0], cy: spot(me)[1], r: 13, class: "me" }, svg);
      says.textContent = X.parkSay(apart(me), me === P.home, count, change);
    });
    const again = () => ((me = parks[k].start), (count = 0), (change = undefined), draw());
    box.append(side(says, choice([["straight", "Straight walls"], ["bent", "Bent walls"]], k, (v) => ((k = v), again())), buttons([["Begin again", again]])));
    again();
  },

  plane(box) {
    const svg = picture(box, "0 0 640 430", "A plane with three walls through one point. The point stands for a row of two numbers"), says = line(), u = 34, c = [320, 215], px = ([x, y]) => [c[0] + (u * (y - x)) / Math.sqrt(3), c[1] - u * (x + y)];
    let t = [-1, -1];
    for (const d of [[9, 0], [0, 9], [9, -9]]) seg(svg, px(d), px(d.map((v) => -v)), "wall");
    X.orders.forEach(([name, d]) => { const s = 4.6 / Math.max(Math.abs(d[0]), Math.abs(d[1]), Math.abs(d[0] + d[1]) / 1); text(svg, px(d.map((v) => v * s * (d[0] === d[1] ? 0.95 : 1))), "small", name); });
    text(svg, [320, 24], "small small--tag", "home");
    text(svg, [566, 60], "small small--quiet", "x and y");
    text(svg, [470, 24], "small small--quiet", "x = 0"), text(svg, [170, 24], "small small--quiet", "y = 0"), text(svg, [584, 206], "small small--quiet", "x + y = 0");
    const nums = S("g", {}, svg), here = (q) => t.every((v, i) => v === q[i]);
    const g = grip(svg, { label: () => `The point ${t.map(n).join(", ")}`, cls: "point", step: 34, at: () => px(t), to: ([X0, Y0]) => { const s = (c[1] - Y0) / u, d = ((X0 - c[0]) * Math.sqrt(3)) / u, q = [Math.round((s - d) / 2), Math.round((s + d) / 2)]; const [a, b] = px(q); if (!here(q) && Math.hypot(a - c[0], b - c[1]) < 185) (t = q), draw(); } });
    const draw = keep(box, svg, () => {
      nums.replaceChildren(), seg(nums, [530, 100], [602, 100], "link");
      t.forEach((a, i) => place(nums, [530 + 72 * i, 100], a, i, () => ((t = X.press(X.row(2), t, i)), draw())));
      g.draw(), (says.textContent = X.planeSay(t));
    });
    box.append(side(says, buttons([["Begin with −1, −1", () => ((t = [-1, -1]), draw())]])));
    draw();
  },

  six(box) {
    const svg = picture(box, "0 0 640 470", "Six pictures with a weight at each place"), says = line();
    X.six.forEach((k, i) => {
      const g = S("g", { transform: `translate(${(i % 2) * 320} ${6 + Math.floor(i / 2) * 156})` }, svg);
      k.L.forEach(([a, b]) => seg(g, k.P[a], k.P[b], "link link--thin"));
      if (k.dots) { const [a, b, y] = k.dots; seg(g, [a + 24, y], [b - 22, y], "link link--dots"); }
      k.P.forEach(([x, y, w], v) => { const q = S("g", { class: "weight" }, g); S("circle", { cx: x, cy: y, r: 17 }, q), text(q, [x, y + 7], "small", w), press(q, `Weight ${w} in the picture: ${k.name}`, () => (svg.querySelector(".weight--on")?.classList.remove("weight--on"), q.classList.add("weight--on"), (says.textContent = X.weightSay(k, v)))); });
      text(g, [160, 142], "small small--quiet", k.name);
    });
    says.textContent = "Press a weight to compare it with those beside it.";
    box.append(side(says));
  },

  fold(box) {
    const H = 92, L = (2 * H) / Math.sqrt(3), at = [[320, 240 - (2 * H) / 3], [320 + L / 2, 240 + H / 3], [320 - L / 2, 240 + H / 3]];
    const svg = picture(box, "0 0 640 480", "A plane of triangles between three families of mirrors, with home in the middle"), says = line();
    const px = (t) => [0, 1].map((k) => t.reduce((s, x, i) => s + x * at[i][k], 0)), inv = ([x, y]) => { const z = (240 + H / 3 - y) / H, u = (x - 320) / L; return [z, (1 - z) / 2 + u, (1 - z) / 2 - u]; };
    const starts = [[-1.55, 3.3, -0.75], [-1.7, 2.45, 0.25], [1.35, 1.75, -2.1]];
    let s = 0, t = starts[0], count = 0, way = [t];
    for (let i = 0; i < 3; i++) for (let c = -8; c <= 9; c++) { const a = [0, 0, 0], b = [0, 0, 0], j = (i + 1) % 3, l = (i + 2) % 3; (a[i] = c), (a[j] = 12), (a[l] = -11 - c), (b[i] = c), (b[j] = -11 - c), (b[l] = 12), seg(svg, px(a), px(b), "mirror"); }
    S("path", { d: `M${at.map((q) => q.join(" ")).join("L")}Z`, class: "homeroom" }, svg);
    [[0, [320, 240 + H / 3 + 21]], [1, [320 - L / 4 - 16, 240 - 8]], [2, [320 + L / 4 + 16, 240 - 8]]].forEach(([i, q]) => text(svg, q, "small small--tag", i + 1));
    const trail = S("g", {}, svg), nums = el('<p class="log" aria-live="polite"></p>');
    const g = grip(svg, { label: () => "The point", cls: "point", step: 12, at: () => px(t), to: ([x, y]) => { if (x > 12 && x < 628 && y > 12 && y < 468) (t = inv([x, y])), (count = 0), (way = [t]), draw(); } });
    const three = buttons([1, 2, 3].map((w, i) => [`Reflect in wall ${w}`, () => { if (t[i] < -1e-9) (t = X.fold(t, i)), way.push(t), count++, draw(); }]));
    const draw = () => {
      svg.setAttribute("viewBox", X.view(way.map(px)));
      trail.replaceChildren();
      way.slice(1).forEach((q, i) => seg(trail, px(way[i]), px(q), "trail")), way.slice(0, -1).forEach((q) => S("circle", { cx: px(q)[0], cy: px(q)[1], r: 5, class: "was" }, trail));
      g.draw();
      [...three.children].forEach((b, i) => b.setAttribute("aria-disabled", !(t[i] < -1e-9)));
      says.textContent = X.foldSay(t, count);
      nums.textContent = `Distances from the three walls of home, rounded, if home has the height 1, and with a minus behind the wall: ${t.map(X.distance).join(", ")}.`;
    };
    box.append(side(says, three, nums, buttons([["Another point", () => ((s = (s + 1) % 3), (t = starts[s]), (count = 0), (way = [t]), draw())]])));
    draw();
  },

  arms(box) {
    const svg = picture(box, "0 0 640 250", "Three arms of places with numbers, joined to a place in the middle"), says = line(), W = 66;
    const kinds = [[1, 1, 1], [1, 1, 3], [1, 2, 2], [2, 2, 2], [1, 2, 3], [1, 3, 3], [1, 2, 4], [1, 2, 5]];
    let k = "1, 1, 1", len, nb, x, count, lost;
    const at = (i) => { if (!i) return mid; const [p, q] = len; return i <= p ? [mid[0], mid[1] - i * 74] : i <= p + q ? [mid[0] - (i - p) * W, mid[1]] : [mid[0] + (i - p - q) * W, mid[1]]; };
    let mid;
    const draw = keep(box, svg, () => {
      svg.replaceChildren();
      nb.forEach((l, i) => l.forEach((j) => j > i && seg(svg, at(i), at(j), "link")));
      x.forEach((a, i) => place(svg, at(i), a, i, () => ((x = X.press(nb, x, i)), count++, draw()), 26));
      says.textContent = X.armSay(x, count, lost);
    });
    const begin = (f) => () => ((len = k.split(", ").map(Number)), (nb = X.arms(...len)), (mid = [320 - ((len[2] - len[1]) * W) / 2, 196]), (x = nb.map((_, i) => f(i))), (count = 0), (lost = false), draw());
    const go = (m) => () => { for (let c = 0; c < m; c++) { const l = X.bad(x); if (!l.length) break; (x = X.press(nb, x, l[Math.floor(Math.random() * l.length)])), count++; } lost = m > 1 && X.bad(x).length > 0; draw(); };
    const ones = begin(() => -1);
    box.append(side(says, choice(kinds.map((a) => [a.join(", "), a.join(", ")]), k, (v) => ((k = v), ones())), buttons([["Press once by chance", go(1)], ["Press 200 times by chance", go(200)], ["Begin with −1 everywhere", ones], ["Begin with one −1", begin((i) => (i ? 0 : -1))]])));
    ones();
  },

  pancakes(box) {
    const svg = picture(box, "0 0 640 330", "A stack of pancakes on a plate, with marks at the gaps"), says = line();
    let k = 0, s = X.stacks[0], count = 0, before;
    const draw = keep(box, svg, () => {
      svg.replaceChildren();
      const m = s.length, h = 42, top = 286 - m * h, g = X.gaps(s);
      S("rect", { x: 130, y: 288, width: 380, height: 12, rx: 6, class: "plate" }, svg);
      s.forEach((a, i) => {
        const w = 70 + (a * 250) / m, y = top + i * h, c = S("g", { class: "cake" }, svg);
        S("rect", { x: 320 - w / 2, y: y + 2, width: w, height: h - 5, rx: 17 }, c), text(c, [320, y + 28], "num num--cake", a);
        if (i) press(c, `Turn over the upper ${i + 1} pancakes, down to size ${a}`, () => ((before = g.length), (s = X.turn(s, i + 1)), count++, draw())), (c.dataset.key = i);
      });
      g.forEach((i) => { const y = top + (i + 1) * h; seg(svg, [94, y], [120, y], "gap"), seg(svg, [520, y], [546, y], "gap"), text(svg, [584, y + 7], "small small--gap", "gap"); });
      says.textContent = X.cakeSay(s, count, before);
    });
    const again = () => ((s = X.stacks[k]), (count = 0), (before = undefined), draw());
    box.append(side(says, choice(X.stacks.map((a, i) => [i, a.join(", ")]), k, (v) => ((k = v), again())), buttons([["Begin again", again]])));
    draw();
  },
};
