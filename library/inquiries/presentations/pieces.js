// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, choice, slider, press, focused, inline } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const f1 = (x) => x.toFixed(1);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);
const poly = (parent, pts, cls, closed = true) => S("path", { d: `M${pts.map(([x, y]) => `${f1(x)} ${f1(y)}`).join("L")}${closed ? "Z" : ""}`, class: cls }, parent);
const button = (words, act) => {
  const b = el(`<button type="button" class="once__key">${words}</button>`);
  b.addEventListener("click", act);
  return b;
};
const keys = (...list) => {
  const row = el('<div class="once__keys"></div>');
  row.append(...list);
  return row;
};
/** Draw anew, and give the focus back to the thing with the same name. */
const keep = (svg, draw) => {
  const name = focused(svg)?.dataset?.name;
  draw();
  if (name) svg.querySelector(`[data-name="${name}"]`)?.focus();
};
const show = (c) => (c === c.toLowerCase() ? c : `${c.toLowerCase()}<sup>−1</sup>`);
const spoken = (c) => (c === c.toLowerCase() ? c : `${c.toLowerCase()} backwards`);

/** Corners of cells on the screen: r is the side of a cell. */
const hexAt = (r, x0, y0) => ([x, y]) => [x0 + (x * r * Math.sqrt(3)) / 2, y0 + (y * r) / 2];
const NAMES = { bar: "a bar", up: "an upright clover", head: "a clover on its head" };

/** A tray and tiles to lay on it. */
function layTray(box, { mode, sizes, first, tools }) {
  const svg = picture(box, "-195 -32 390 346", "A tray of six-sided cells in the form of a triangle"), says = line();
  let n = first, tiles = [], what = tools[0], did = "";
  const show = mode === "clovers" ? button("Show one with clovers alone", () => { tiles = X.clovers(n); did = ""; draw(); }) : null;
  const draw = () => {
    if (show) { show.disabled = ![0, 2, 9, 11].includes(n % 12); show.style.visibility = show.disabled ? "hidden" : ""; }
    svg.replaceChildren();
    const r = 330 / (1.5 * n + 0.6), R = Math.min(r, 30), P = hexAt(R, 0, 140 - R * 0.75 * (n - 1));
    const cells = S("g", {}, svg), laid = S("g", { class: "once__laid" }, svg), on = new Map(tiles.flatMap((t) => t.cells.map((c) => [X.key(c), t])));
    for (const c of X.tray(n)) {
      const t = on.get(X.key(c)), node = poly(cells, X.corners(c).map(P), `once__cell once__cell--${t ? t.what : "free"}`);
      node.dataset.name = X.key(c);
      press(node, `Row ${c[0] + 1}, cell ${c[1] + 1}`, () => {
        const next = X.pressCell(what, c, n, tiles);
        tiles = next.tiles;
        did = next.did;
        keep(svg, draw);
      });
    }
    for (const t of tiles) {
      const m = t.cells.map((c) => P(X.centre(c)));
      poly(laid, m, `once__join once__join--${t.what}`, t.what !== "bar").style.strokeWidth = f1(R * (t.what === "bar" ? 0.9 : 0.75));
    }
    says.textContent = X.sayTray(n, tiles, did, mode);
  };
  const size = choice(sizes.map((k) => [k, `${k} rows`]), first, (k) => { n = Number(k); tiles = []; did = ""; draw(); });
  const tool = tools.length > 1 ? choice(tools.map((k) => [k, NAMES[k]]), what, (k) => { what = k; did = ""; }) : null;
  box.append(side(...[size, tool, says, keys(...[button("Clear the tray", () => { tiles = []; did = ""; draw(); }), show].filter(Boolean))].filter(Boolean)));
  draw();
}

const SHAPES = { right: [X.BARS[1], "bar, rising right"], left: [X.BARS[2], "bar, rising left"], lying: [X.BARS[0], "bar, lying"], one: [[[0, 0]], "single cell"], two: [X.tray(2), "tray, 2 rows"], three: [X.tray(3), "tray, 3 rows"], five: [X.tray(5), "tray, 5 rows"] };

/** An arrowhead in the middle of an edge. */
const arrow = (parent, [x, y], [dx, dy], r) => {
  const n = Math.hypot(dx, dy) / r, [u, v] = [dx / n, dy / n];
  return poly(parent, [[x + u, y + v], [x - 0.6 * u - 0.8 * v, y - 0.6 * v + 0.8 * u], [x - 0.6 * u + 0.8 * v, y - 0.6 * v - 0.8 * u]], "once__arrow");
};

/** The rim of a patch, and the same word on the floor with triangles and hexagons. */
function layFloors(box, names, gold) {
    const one = picture(box, "0 0 260 230", "A patch of cells and a walker on its rim"), two = picture(box, "0 0 260 230", "A floor of triangles and hexagons, and the same walk on it"), says = line(), word = el('<p class="once__word"></p>');
    let shape = names[0], t = 0;
    const draw = () => {
      one.replaceChildren();
      two.replaceChildren();
      const cells = SHAPES[shape][0], rim = X.rim(cells), xs = rim.map((p) => p[0]), ys = rim.map((p) => p[1]), r = shape === "five" ? 21 : 32;
      const mid = (l) => (Math.min(...l) + Math.max(...l)) / 2, P = hexAt(r, 130 - (mid(xs) * r * Math.sqrt(3)) / 2, 115 - (mid(ys) * r) / 2);
      for (const c of cells) poly(one, X.corners(c).map(P), "once__cell once__cell--free");
      if (t) poly(one, rim.slice(0, t + 1).map(P), "once__walked", false);
      const me = P(rim[t]);
      S("circle", { cx: f1(me[0]), cy: f1(me[1]), r: 7, class: "once__me" }, one);

      const letters = rim.slice(1).map((q, k) => X.letter(rim[k], q)), path = letters.reduce((l, c) => [...l, c ? X.step(l.at(-1), c) : l.at(-1)], [[1, 0]]);
      const f = path.map(X.flat), k = shape === "five" ? 34 : 40, m = [mid(f.map((p) => p[0])), mid(f.map((p) => p[1]))], Q = (p) => { const [x, y] = X.flat(p); return [130 + k * (x - m[0]), 115 + k * (y - m[1])]; };
      const net = S("g", {}, two);
      for (const d of X.fields(5)) {
        const at = d.at.map(Q);
        if (at.some(([x, y]) => x > -60 && x < 320 && y > -60 && y < 290)) poly(net, at, `once__floor once__floor--${d.kind}`);
      }
      for (const d of X.fields(5)) if (d.kind !== "six") {
        const at = d.at.map(Q), c = [0, 1].map((i) => at.reduce((s, p) => s + p[i], 0) / 3);
        if (c[0] < -20 || c[0] > 280 || c[1] < -20 || c[1] > 250) continue;
        const l = X.walk(d.kind.repeat(3), d.at[0]).map(Q);
        for (let i = 0; i < 3; i += 1) arrow(net, [(l[i][0] + l[i + 1][0]) / 2, (l[i][1] + l[i + 1][1]) / 2], [l[i + 1][0] - l[i][0], l[i + 1][1] - l[i][1]], 4.5);
        const n = gold && d.kind === "b" && t === letters.length ? X.round(path, X.middle(d.at)) : 0;
        text(two, [c[0], c[1] + (n ? 7 : 4)], n ? "once__count" : "once__end", n ? String(n).replace("-", "−") : d.kind);
      }
      if (t) poly(two, path.slice(0, t + 1).map(Q), "once__walked", false);
      const start = Q(path[0]), you = Q(path[t]);
      S("circle", { cx: f1(start[0]), cy: f1(start[1]), r: 9, class: "once__spot" }, two);
      S("circle", { cx: f1(you[0]), cy: f1(you[1]), r: 7, class: "once__me" }, two);
      word.innerHTML = letters.slice(0, t).filter(Boolean).map(show).join(" ") || "&nbsp;";
      says.textContent = t === 0 ? "Both walkers stand at their beginning." : t < letters.length ? (letters[t - 1] ? `A step ${spoken(letters[t - 1])}.` : "An upright edge: no letter.") : X.key(path[0]) === X.key(path.at(-1)) ? `Once round, and the walk is over. The walker on the second floor is back too.${gold ? ` The gold number is ${X.counts(path).b}.` : ""}` : "Once round, and the walk is over. The walker on the second floor is not back.";
      return letters.length;
    };
    const shapes = choice(names.map((k) => [k, SHAPES[k][1]]), shape, (k) => { shape = k; t = 0; draw(); });
    // after the last step the next press goes back to the beginning, and does not walk on
    const go = (to) => () => { const n = draw(); t = to(n); draw(); };
    box.append(side(shapes, says, word, keys(button("One step", go((n) => (t === n ? 0 : t + 1))), button("Once round", go((n) => n)), button("Begin again", go(() => 0)))));
    draw();
  }

export const pieces = {
  tray(box) { layTray(box, { mode: "bars", sizes: [5, 6, 8, 9], first: 8, tools: ["bar"] }); },
  clovers(box) { layTray(box, { mode: "clovers", sizes: [2, 3, 5, 8, 9, 11, 12], first: 5, tools: ["bar", "up", "head"] }); },
  middle(box) { layTray(box, { mode: "middle", sizes: [4, 7, 10], first: 4, tools: ["bar"] }); },

  /** Thirteen bars on the tray with eight rows. */
  thirteen(box) {
    const svg = picture(box, "-195 -32 390 346", "Thirteen bars on a tray with eight rows"), says = line(), P = hexAt(27, 0, 0), lifted = new Set();
    const g = S("g", {}, svg);
    const draw = () => {
      g.replaceChildren();
      const n = new Map();
      X.THIRTEEN.forEach((b, t) => !lifted.has(t) && b.forEach((c) => n.set(X.key(c), (n.get(X.key(c)) ?? 0) + 1)));
      for (const c of X.tray(8)) poly(g, X.corners(c).map(P), `once__cell once__cell--${[ "free", "once", "twice" ][n.get(X.key(c)) ?? 0]}`);
      X.THIRTEEN.forEach((b, t) => {
        const m = b.map((c) => P(X.centre(c))), node = S("g", { class: `once__lift${lifted.has(t) ? " once__lift--off" : ""}` }, g);
        const [dx, dy] = [m[2][0] - m[0][0], m[2][1] - m[0][1]].map((x) => (x * 13) / Math.hypot(m[2][0] - m[0][0], m[2][1] - m[0][1])), at = (q, u, v) => [q[0] + u * dx - v * dy, q[1] + u * dy + v * dx];
        poly(node, [at(m[0], -1, -1), at(m[2], 1, -1), at(m[2], 1, 1), at(m[0], -1, 1)], "once__grip");
        poly(node, [m[0], m[2]], "once__rod", false);
        node.dataset.name = String(t);
        press(node, `Bar ${t + 1}`, () => { if (!lifted.delete(t)) lifted.add(t); keep(svg, draw); });
      });
      says.textContent = X.sayThirteen(lifted);
    };
    box.append(side(says));
    draw();
  },

  /** Two wheels that touch, and a rectangle whose rim turns them. */
  wheels(box) {
    const svg = picture(box, "-170 -120 340 250", "Two wheels that touch in one place, and a rectangle"), says = line();
    let w = 130, h = 80, t = 0;
    const g = S("g", {}, svg), r = 48;
    const place = ({ wheel, at }) => { const u = (at / 100) * 2 * Math.PI; return wheel === 2 ? [r - r * Math.cos(u), -62 + r * Math.sin(u)] : wheel === 1 ? [-r + r * Math.cos(u), -62 + r * Math.sin(u)] : [0, -62]; };
    const draw = () => {
      g.replaceChildren();
      for (const [k, x] of [[1, -r], [2, r]]) S("circle", { cx: x, cy: -62, r, class: `once__wheel once__wheel--${k}` }, g);
      const k = 44, W = (w / 100) * k, H = (h / 100) * k, c = [[-W / 2, 122], [W / 2, 122], [W / 2, 122 - H], [-W / 2, 122 - H], [-W / 2, 122]];
      poly(g, c.slice(0, 4), "once__field");
      if (t) poly(g, c.slice(0, t + 1), "once__walked", false);
      S("circle", { cx: f1(c[t][0]), cy: f1(c[t][1]), r: 5, class: "once__me" }, g);
      const [x, y] = place(X.mark(w, h)[t]);
      S("circle", { cx: 0, cy: -62, r: 9, class: "once__spot" }, g);
      S("circle", { cx: f1(x), cy: f1(y), r: 6, class: "once__me" }, g);
      says.textContent = X.sayWheels(w, h, t);
    };
    const set = (f) => (v) => { f(Math.round(v * 100)); t = 0; draw(); };
    box.append(side(slider("Width", 0.1, 2.5, 0.05, w / 100, set((v) => (w = v))), slider("Height", 0.1, 2.5, 0.05, h / 100, set((v) => (h = v))), says, keys(button("Next side", () => { t = t === 4 ? 0 : t + 1; draw(); }), button("Begin again", () => { t = 0; draw(); }))));
    draw();
  },

  floors(box) { layFloors(box, ["right", "left", "lying", "one"], false); },
  gold(box) { layFloors(box, ["two", "three", "five"], true); },

  /** Tiles of the rule of eight. */
  octagons(box) {
    const svg = picture(box, "-165 -165 330 330", "Tiles with eight edges that meet at a corner, or two of them side by side"), says = line(), word = el('<p class="once__word"></p>');
    let kind = "eight", on = -1;
    const ring = (x, y, turn) => Array.from({ length: 8 }, (_, k) => { const u = turn + (k * Math.PI) / 4; return [x + 78 * Math.cos(u), y - 78 * Math.sin(u)]; });
    const petal = (j) => {
      const at = (r, u) => [r * Math.cos(u), -r * Math.sin(u)], q = Math.PI / 4;
      return [[0, 0], ...Array.from({ length: 7 }, (_, k) => at(98 + 32 * Math.sqrt(Math.sin((Math.PI * k) / 6) + 1e-9), (j + k / 6) * q))];
    };
    const draw = () => {
      svg.replaceChildren();
      // corners of each tile to the left round it, beginning where its word begins
      const w = 78 * Math.cos(Math.PI / 8), tiles = kind === "eight" ? Array.from({ length: 8 }, (_, j) => petal(j)) : [ring(-w, 0, -Math.PI / 8), ring(w, 0, (7 * Math.PI) / 8)], words = kind === "eight" ? tiles.map((_, j) => X.petal(j)) : X.MIRROR;
      tiles.forEach((t, j) => {
        const node = poly(svg, t, `once__petal${j === on ? " once__petal--on" : ""}`);
        node.dataset.name = String(j);
        press(node, `Tile ${j + 1}`, () => { on = j; keep(svg, draw); });
      });
      if (on >= 0) tiles[on].forEach((p, k) => {
        const q = tiles[on][(k + 1) % 8], c = words[on][k], m = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2], mid = tiles[on].reduce((s, x) => [s[0] + x[0] / 8, s[1] + x[1] / 8], [0, 0]), s = c === c.toLowerCase() ? 1 : -1;
        arrow(svg, m, [s * (q[0] - p[0]), s * (q[1] - p[1])], 7);
        const d = Math.hypot(m[0] - mid[0], m[1] - mid[1]), f = (d - (kind === "two" ? 17 : k === 0 || k === 7 ? 13 : -21)) / d;
        text(svg, [mid[0] + (m[0] - mid[0]) * f, mid[1] + (m[1] - mid[1]) * f + 5], "once__end", c.toLowerCase());
      });
      word.innerHTML = on < 0 ? "&nbsp;" : [...words[on]].map(show).join(" ");
      says.textContent = on < 0 ? (kind === "eight" ? "Eight tiles round one corner." : "Two tiles with a common edge.") : kind === "eight" ? "Read to the left from the corner in the middle. Two edges lie inside, and six lie on the rim." : on === 0 ? "Read to the left from the common edge: the rule." : "Read to the left from the common edge: the rule backwards.";
    };
    box.append(side(choice([["eight", "eight round a corner"], ["two", "two mirror images"]], kind, (v) => { kind = v; on = -1; draw(); }), says, word));
    draw();
  },

  /** Exchange neighbours until the word is gone. */
  swap(box) {
    const svg = picture(box, "0 0 280 240", "The walk of the word on a board of squares. Shaded are the squares that it goes round a different number of times from the first walk"), says = line(), row = el('<div class="once__letters"></div>');
    let k = 0, w = X.SWAPS[0], cost = 0;
    const draw = () => {
      svg.replaceChildren();
      const first = X.board(X.SWAPS[k]), now = X.board(w), was = X.squares(first), left = X.squares(now), xs = first.map((p) => p[0]), ys = first.map((p) => p[1]);
      const u = Math.min(46, 200 / (Math.max(...ys) - Math.min(...ys) + 1)), mx = (Math.min(...xs) + Math.max(...xs)) / 2, my = (Math.min(...ys) + Math.max(...ys)) / 2, P = ([x, y]) => [140 + u * (x - mx), 120 - u * (y - my)];
      for (let x = Math.min(...xs) - 1; x <= Math.max(...xs); x += 1) for (let y = Math.min(...ys) - 1; y <= Math.max(...ys); y += 1) {
        const q = X.key([x, y]), done = (was.get(q) ?? 0) !== (left.get(q) ?? 0);
        poly(svg, [[x, y], [x + 1, y], [x + 1, y + 1], [x, y + 1]].map(P), `once__square${done ? " once__square--laid" : ""}`);
      }
      poly(svg, first.map(P), "once__old", false);
      if (w) poly(svg, now.map(P), "once__walked", false);
      S("circle", { cx: f1(P([0, 0])[0]), cy: f1(P([0, 0])[1]), r: 6, class: "once__me" }, svg);
      const old = [...row.children].indexOf(focused(row));
      row.replaceChildren();
      [...w].forEach((c, i) => {
        row.append(el(`<span class="once__letter">${show(c)}</span>`));
        if (i + 1 === w.length) return;
        const b = el(`<button type="button" class="once__gap" aria-label="Exchange ${spoken(c)} and ${spoken(w[i + 1])}">⇄</button>`);
        b.disabled = c.toLowerCase() === w[i + 1].toLowerCase();
        b.addEventListener("click", () => { w = X.swap(w, i); cost += 1; draw(); });
        row.append(b);
      });
      if (old >= 0) (row.children[Math.min(old, row.children.length - 1)] ?? row).focus?.();
      says.textContent = X.saySwap(X.SWAPS[k], w, cost);
    };
    const pick = choice(X.SWAPS.map((_, i) => [i, `Word ${i + 1}`]), 0, (i) => { k = Number(i); w = X.SWAPS[k]; cost = 0; draw(); });
    box.append(side(pick, says, row, keys(button("Begin again", () => { w = X.SWAPS[k]; cost = 0; draw(); }))));
    draw();
  },

  /** The floor of the halving rule. */
  streets(box) {
    const svg = picture(box, "0 0 640 300", "A floor in two halves. In each half every row has twice as many tiles as the one next to it on the outer side, and the longest rows meet in the middle"), says = line();
    let n = 3;
    const draw = () => {
      svg.replaceChildren();
      const N = 2 ** n, u = 560 / (N + 1), h = 118 / n;
      for (const half of [0, 1]) for (let j = 1; j <= n; j += 1) {
        // the row j counted from the outside has 2^(j-1) tiles, each as wide as 2^(n-j+1) units
        const wide = 2 ** (n - j + 1) * u, x0 = 40 + (half ? u : 0), y = half ? 268 - (j - 1) * h : 32 + (j - 1) * h, s = half ? -1 : 1;
        for (let i = 0; i < 2 ** (j - 1); i += 1) S("rect", { x: f1(x0 + i * wide), y: f1(Math.min(y, y + s * h)), width: f1(wide), height: f1(h), class: `once__tile once__tile--${j % 2}${half}` }, svg);
      }
      poly(svg, [[40, 150], [40 + 560, 150]], "once__middle", false);
      text(svg, [40 + (N * u) / 2, 24], "once__name", "a");
      text(svg, [40 + u + (N * u) / 2, 288], "once__name", "a");
      text(svg, [22, 95], "once__name", n === 1 ? "t" : `t${"¹²³⁴⁵⁶"[n - 1]}`);
      text(svg, [40 + N * u + 18, 95], "once__name", n === 1 ? "t" : `t${"¹²³⁴⁵⁶"[n - 1]}`);
      says.textContent = X.sayStreets(n);
    };
    box.append(side(slider("n", 1, 6, 1, n, (v) => { n = Math.round(v); draw(); }), says));
    draw();
  },

  /** Replace more than half a rule by the rest. */
  shorten(box) {
    const says = line(), row = el('<div class="once__letters once__letters--press"></div>');
    let k = "one", w = X.WORDS.one, used = 0, from;
    const draw = () => {
      const old = [...row.children].indexOf(focused(row));
      row.replaceChildren();
      const n = from === undefined ? 0 : X.run(w, from).n;
      [...w].forEach((c, i) => {
        const b = el(`<button type="button" class="once__letter${from !== undefined && i >= from && i < from + n ? " once__letter--on" : ""}">${show(c)}</button>`);
        b.addEventListener("click", () => {
          const next = X.shorten(w, i);
          if (next === null) from = i;
          else { w = next; used += 1; from = undefined; }
          draw();
        });
        row.append(b);
      });
      if (old >= 0) row.children[Math.min(old, row.children.length - 1)]?.focus();
      says.textContent = X.sayShort(w, from, used);
    };
    const again = () => { w = X.WORDS[k]; used = 0; from = undefined; draw(); };
    box.append(side(choice([["one", "Word 1"], ["two", "Word 2"], ["three", "Word 3"]], k, (v) => { k = v; again(); }), says, row, el(`<p class="once__rule">${inline("The rule, in a ring: $a\\,b\\,a^{-1}b^{-1}\\,c\\,d\\,c^{-1}d^{-1}$")}</p>`), keys(button("Begin again", again))));
    draw();
  },
};
