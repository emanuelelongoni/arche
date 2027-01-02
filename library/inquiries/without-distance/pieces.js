// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const { range, key } = X;
const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, [x1, y1], [x2, y2], cls) => S("line", { x1, y1, x2, y2, class: cls }, parent);
const word = (parent, x, y, text, cls) => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
/** Draw again, and give the focus back to the thing with the same name. */
const keep = (svg, redraw) => {
  const now = svg.contains(focused(svg)) && focused(svg), name = now && now.getAttribute("aria-label");
  redraw();
  if (name) [...svg.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};

export const pieces = {
  wall(box) {
    const K = 60, n = X.SIZE, svg = picture(box, `-2 -2 ${n * K + 4} ${n * K + 4}`, "A board of squares with black stones, and paint that comes from outside"), says = line();
    let black = new Set(X.ring4), stone = 4, paint = 4;
    const draw = () => {
      const w = X.wet(black, paint);
      svg.replaceChildren();
      for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
        const c = key(x, y), r = S("rect", { x: x * K, y: y * K, width: K, height: K, class: black.has(c) ? "wall__stone" : w.has(c) ? "wall__wet" : "wall__dry" }, svg);
        press(r, `Square ${x + 1}, ${y + 1}`, () => (black.has(c) ? black.delete(c) : black.add(c), keep(svg, draw)));
      }
      const g = X.groups(black, stone), dry = range(n * n).filter((i) => { const c = key(i % n, Math.floor(i / n)); return !black.has(c) && !w.has(c); }).length;
      says.textContent = `${black.size ? (g === 1 ? "The stones hang together." : `The stones fall into ${g} parts.`) : "There are no stones."} ${dry ? `${many(dry, "square stays", "squares stay")} dry.` : "No square stays dry."}`;
    };
    const two = (name, act) => {
      const d = el(`<div class="wall__rule"><span>${name}</span></div>`);
      d.append(choice([[4, "over edges"], [8, "over corners too"]], 4, act));
      return d;
    };
    box.append(side(says, two("The paint runs", (v) => ((paint = v), draw())), two("The stones hold together", (v) => ((stone = v), draw())), buttons([["Ring of four", () => ((black = new Set(X.ring4)), draw())], ["Ring of eight", () => ((black = new Set(X.ring8)), draw())], ["No stones", () => ((black = new Set()), draw())]])));
    draw();
  },

  owner(box) {
    const w = 5, h = 4, K = 92, T = 16, svg = picture(box, `-${T} -${T} ${w * K + 2 * T} ${h * K + 2 * T}`, "A board with its faces, edges and corners, each black or white"), says = line();
    let black = new Set(["3 3", "5 5", "7 3", "5 1"]), wins = "black";
    const span = (v) => (v & 1 ? [((v - 1) / 2) * K + T / 2, K - T] : [(v / 2) * K - T / 2, T]);
    const draw = () => {
      const on = X.owned(w, h, black, wins), off = X.board(w, h).filter((c) => !on.has(c));
      svg.replaceChildren();
      S("rect", { x: -T / 2, y: -T / 2, width: w * K + T, height: h * K + T, class: "owner__back" }, svg);
      for (const c of X.board(w, h)) {
        const [x, y] = c.split(" ").map(Number), [a, p] = span(x), [b, q] = span(y);
        const r = S("rect", { x: a + 1, y: b + 1, width: p - 2, height: q - 2, class: on.has(c) ? "owner__black" : "owner__white" }, svg);
        if (X.kind(c) === 2) press(r, `Face ${(x + 1) / 2}, ${(y + 1) / 2}`, () => (black.has(c) ? black.delete(c) : black.add(c), keep(svg, draw)));
      }
      const a = X.pieces(on), b = X.pieces(off);
      says.textContent = `Counted by steps from cell to cell: black has ${many(a, "part", "parts")}, white has ${many(b, "part", "parts")}.`;
    };
    box.append(side(says, choice([["black", "Black wins"], ["white", "White wins"]], "black", (v) => ((wins = v), draw()))));
    draw();
  },

  idle(box) {
    const svg = picture(box, "-30 -30 540 540", "The cells of a figure: faces, edges and corners"), says = line(), K = 150, T = 46;
    let now, shape = "ring", told;
    const span = (v) => (v & 1 ? [((v - 1) / 2) * K + T / 2 + 15, K - T] : [(v / 2) * K - T / 2 + 15, T]);
    const names = ["corner", "edge", "face"];
    const draw = () => {
      svg.replaceChildren();
      for (const c of now) {
        const [x, y] = c.split(" ").map(Number), [a, p] = span(x), [b, q] = span(y), k = X.kind(c), free = X.idle(now, X.rim, c) !== null;
        const r = S("rect", { x: a + 4, y: b + 4, width: p - 8, height: q - 8, rx: k ? 8 : 20, class: `idle__${names[k]} ${free ? "idle__free" : ""}` }, svg);
        press(r, `${names[k]} ${x}, ${y}`, () => {
          if (free) (now = now.filter((d) => d !== c)), (told = `The ${names[k]} was idle and is gone.`);
          else told = now.length === 1 ? "This cell is the only one left." : `This ${names[k]} is not idle.`;
          draw();
        });
      }
      const f = now.filter((c) => X.idle(now, X.rim, c) !== null).length;
      says.textContent = `${told} ${many(now.length, "cell is", "cells are")} left, ${f ? `${f} of them idle` : "none of them idle"}.`;
    };
    const load = (s) => {
      shape = s;
      now = [...X.closure(X.shapes[s])];
      told = "Press a cell to take it out.";
      draw();
    };
    const go = (k) => () => {
      const was = now.length;
      for (let i = 0; i < k; i++) {
        const out = now.filter((c) => X.idle(now, X.rim, c) !== null);
        if (!out.length) break;
        const c = out[Math.floor(Math.random() * out.length)];
        now = now.filter((d) => d !== c);
      }
      told = was === now.length ? "Nothing can be taken out." : `${many(was - now.length, "idle cell was", "idle cells were")} taken out, in a random order.`;
      draw();
    };
    box.append(side(says, choice([["ring", "Ring"], ["row", "Row"], ["square", "Square"]], shape, load), buttons([["Take out five", go(5)], ["Take out all", go(99)], ["Begin again", () => load(shape)]])));
    load(shape);
  },

  chase(box) {
    const svg = picture(box, "0 0 480 480", "A town with a guard and a thief"), says = line();
    const round = (r, k, i) => [240 + r * Math.sin((2 * Math.PI * i) / k), 250 - r * Math.cos((2 * Math.PI * i) / k)];
    const grid = (n) => range(n * n).map((i) => [45 + (390 / (n - 1)) * (i % n), 45 + (390 / (n - 1)) * Math.floor(i / n)]);
    const at = { king: grid(5), streets: grid(4), star: range(10).map((i) => (i < 5 ? round(200, 5, i) : round(95, 5, i - 5))) };
    const start = { king: 0, streets: 5, star: 0 }, T = Object.fromEntries(Object.entries(X.towns).map(([k, n]) => [k, X.chase(n)]));
    let town = "streets", g, t, moves;
    const net = () => X.towns[town];
    const thiefFirst = () => {
      const row = T[town][g], far = Math.max(...row);
      return range(net().length).filter((v) => row[v] === far).sort((a, b) => Math.hypot(at[town][b][0] - at[town][g][0], at[town][b][1] - at[town][g][1]) - Math.hypot(at[town][a][0] - at[town][g][0], at[town][a][1] - at[town][g][1]))[0];
    };
    const go = (v) => {
      if (g === t || (v !== g && !net()[g].includes(v))) return;
      g = v;
      moves++;
      if (g !== t) t = X.flee(net(), T[town], g, t);
      keep(svg, draw);
    };
    const draw = () => {
      svg.replaceChildren();
      const P = at[town];
      net().forEach((l, a) => l.forEach((b) => a < b && seg(svg, P[a], P[b], "chase__street")));
      P.forEach(([x, y], v) => {
        const can = g !== t && (v === g || net()[g].includes(v));
        const c = S("circle", { cx: x, cy: y, r: 27, class: `chase__place ${can ? "chase__can" : ""}` }, svg);
        if (can) press(c, `Place ${v + 1}`, () => go(v));
      });
      const mark = ([x, y], text, cls) => (S("circle", { cx: x, cy: y, r: 20, class: cls }, svg), word(svg, x, y + 7, text, "chase__letter"));
      if (g !== t) mark(P[t], "T", "chase__thief");
      mark(P[g], "G", "chase__guard");
      says.textContent = g === t ? `Caught, with your move number ${moves}.` : moves ? `${many(moves, "move", "moves")}. The thief is still free.` : "You are G. Press one of the marked places to go there, or your own to stay.";
    };
    const load = (k) => {
      town = k;
      g = start[k];
      t = thiefFirst();
      moves = 0;
      draw();
    };
    box.append(side(says, choice([["streets", "Streets"], ["king", "King's moves"], ["star", "Star"]], town, load), buttons([["Begin again", () => load(town)]])));
    load(town);
  },

  slide(box) {
    let a = 0;
    const svg = picture(box, "0 0 760 400", "A thick ring seen from above, and a cut through it where the fin stands"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const r = (a * Math.PI) / 180, c = [190, 205], R = 130, W = 60;
      word(svg, c[0], 28, "seen from above", "slide__name");
      word(svg, 560, 28, "cut through the ring", "slide__name");
      S("circle", { cx: c[0], cy: c[1], r: (R + R - W) / 2, class: "slide__ring" }, svg).setAttribute("stroke-width", W);
      for (const q of [R, R - W]) S("circle", { cx: c[0], cy: c[1], r: q, class: "slide__rim" }, svg);
      seg(svg, [c[0] - R, c[1]], [c[0] - R - 45, c[1]], "slide__still");
      // the fin: its foot runs round the square profile, from the inner side over the top to the outer one
      const m = R - W / 2, u = -Math.cos(r), foot = Math.max(-1, Math.min(1, u * 1.415)) * (W / 2), tip = foot + u * 45;
      const on = a > 44 && a < 136;
      seg(svg, [c[0] + m + (on ? -W / 2 : foot), c[1]], [c[0] + m + (on ? W / 2 : tip), c[1]], "slide__fin");
      // the profile: the square stays a square, the side at which the fin hangs turns
      const o = [560, 215], H = 80, pt = (t) => { const x = Math.cos(t), y = Math.sin(t), k = H / Math.max(Math.abs(x), Math.abs(y)); return [o[0] + x * k, o[1] - y * k]; };
      S("rect", { x: o[0] - H, y: o[1] - H, width: 2 * H, height: 2 * H, class: "slide__square" }, svg);
      const mid = Math.PI - r, edge = range(21).map((i) => pt(mid + ((i - 10) / 10) * (Math.PI / 4)));
      const out = edge.map(([x, y]) => [x + 55 * Math.cos(mid), y - 55 * Math.sin(mid)]);
      S("polygon", { points: [...edge, ...out.reverse()].map((p) => p.map((v) => v.toFixed(1)).join()).join(" "), class: "slide__flap" }, svg);
      word(svg, o[0] - H - 50, 365, "inside", "slide__name");
      word(svg, o[0] + H + 50, 365, "outside", "slide__name");
      says.textContent = a === 0 ? "The fin stands on the inner side. This is the thick form of B." : a === 180 ? "The fin stands on the outer side. This is the thick form of A." : a > 44 && a < 136 ? "The fin is on its way over the top. In the flat figure there is no such way." : a <= 44 ? "The fin begins to climb." : "The fin comes down on the outer side.";
    };
    box.append(says, slider("Turn", 0, 180, 1, 0, (v) => ((a = v), draw())));
    draw();
  },

  mutate(box) {
    let p = 8;
    const svg = picture(box, "0 0 760 330", "For each shape, how often one change of a letter leads to it"), says = line();
    const draw = () => {
      svg.replaceChildren();
      seg(svg, [30, 270], [730, 270], "mutate__axis");
      for (let q = 1; q <= 8; q++) {
        const s = X.share(p, q), x = 75 + (q - 1) * 87, h = s * 290;
        S("rect", { x: x - 28, y: 270 - h, width: 56, height: h, class: q === p ? "mutate__same" : "mutate__bar" }, svg);
        word(svg, x, 262 - h, s === 0 ? "0" : s < 0.01 ? "under 1%" : `${Math.round(s * 100)}%`, "mutate__num");
        word(svg, x, 305, q, `mutate__shape ${q === p ? "mutate__me" : ""}`);
      }
      says.textContent = `${X.many[p]} of the 256 words have the shape ${p}. ${p === 8 || p === 1 ? "No change keeps this shape." : `A change keeps it in ${Math.round(X.share(p, p) * 100)} of 100 cases.`}`;
    };
    box.append(slider("Shape", 1, 8, 1, 8, (v) => ((p = v), draw())), says);
    draw();
  },
};
