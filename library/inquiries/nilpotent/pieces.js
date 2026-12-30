// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused, inline } from "../draw.js";
import * as X from "./math.js";

const { range } = X;
const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, [p, q], cls) => S("line", { x1: p[0].toFixed(1), y1: p[1].toFixed(1), x2: q[0].toFixed(1), y2: q[1].toFixed(1), class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const say = (node, words) => (node.innerHTML = inline(words));
const quiet = (words) => el(`<p class="quiet">${inline(words)}</p>`);
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const tile = (x, label, act) => { const b = el(`<button type="button" class="tile tile--${x}" aria-label="${label}">${x}</button>`); b.addEventListener("click", act); return b; };
const flip = (w, i) => w.slice(0, i) + X.other(w[i]) + w.slice(i + 1);

export const pieces = {
  share(box) {
    let w = "abababab", k = 0;
    const svg = picture(box, "0 0 640 250", "Eight things and who gets them"), says = line(), sums = el('<p class="number"></p>'), row = el('<div class="tiles"></div>');
    const draw = () => {
      svg.replaceChildren();
      const P = X.prices[k].of, high = P(0);
      range(8).forEach((i) => { const h = Math.max(3, (190 * P(i)) / high), x = 80 * i + 8; S("rect", { x, y: 215 - h, width: 64, height: h, rx: 6, class: `share__bar share__bar--${w[i]}` }, svg); text(svg, [x + 32, 240], "share__price", P(i)); });
      row.replaceChildren(...[...w].map((x, i) => tile(x, `Turn ${i + 1}`, () => ((w = flip(w, i)), keep(row, draw)))));
      const [x, y] = X.shares(w, P);
      say(sums, `$a$ gets $${x}$, $b$ gets $${y}$`), say(says, X.saysShare(w, k));
    };
    box.append(side(row, sums, says, choice(X.prices.map((p, i) => [i, p.name]), 0, (i) => ((k = i), draw()))));
    draw();
  },

  swaps(box) {
    let k = 0, w = X.swaps[0][0], steps = 0;
    const row = el('<div class="tiles"></div>'), gaps = el('<div class="tiles tiles--gaps"></div>'), goal = el('<div class="tiles tiles--still"></div>'), says = line();
    const draw = () => {
      row.style.setProperty("--n", w.length), gaps.style.setProperty("--n", w.length), goal.style.setProperty("--n", w.length);
      row.replaceChildren(...[...w].map((x) => el(`<span class="tile tile--${x}">${x}</span>`)));
      gaps.replaceChildren(...range(w.length - 1).map((i) => { const b = el(`<button type="button" aria-label="Exchange the places ${i + 1} and ${i + 2}">⇄</button>`); b.disabled = !X.allowed(w, i, X.swaps[k][0]); b.addEventListener("click", () => ((w = X.exchange(w, i)), steps++, keep(gaps, draw))); return b; }));
      goal.replaceChildren(...[...X.swaps[k][1]].map((x) => el(`<span class="tile tile--${x}">${x}</span>`)));
      box.classList.toggle("swaps--done", w === X.swaps[k][1]);
      say(says, X.saysSwap(w, X.swaps[k], steps));
    };
    const begin = (i) => ((k = i), (w = X.swaps[i][0]), (steps = 0), draw());
    box.append(side(choice([[0, "Six letters"], [1, "Eight letters"], [2, "Another eight"]], 0, begin), quiet("Your word"), row, gaps, says, quiet("The word to reach"), goal, buttons([["Begin again", () => begin(k)]])));
    draw();
  },

  ledger(box) {
    let u = "abab", v = "aabb";
    const one = el('<div class="tiles"></div>'), two = el('<div class="tiles"></div>'), says = line(), table = el('<div class="ledger__table"></div>');
    const draw = () => {
      for (const [row, w, set, name] of [[one, u, (x) => (u = x), "First"], [two, v, (x) => (v = x), "Second"]]) row.style.setProperty("--n", 8), row.replaceChildren(...[...w].map((x, i) => tile(x, `${name} word, letter ${i + 1}`, () => (set(flip(w, i)), keep(row, draw)))));
      table.replaceChildren(...[1, 2, 3].map((k) => {
        const g = el(`<div class="ledger__group ledger__group--${k}"></div>`);
        for (const p of X.words(k)) { const x = X.times(u, p), y = X.times(v, p); g.append(el(`<div class="ledger__cell${x === y ? "" : " ledger__cell--off"}"><b>${p}</b><span>${x}</span><span>${y}</span></div>`)); }
        return g;
      }));
      say(says, X.saysLedger(u, v));
    };
    const size = (n) => { const fit = (w) => (w + "ab".repeat(4)).slice(0, n); (u = fit(u)), (v = fit(v)), draw(); };
    box.append(side(quiet("Two words"), one, two, says, choice([4, 5, 6, 7, 8].map((n) => [n, `$${n}$ letters`]), 4, size), table));
    draw();
  },

  keys(box) {
    let n = 4, x, y, zs = [];
    const says = line(), next = quiet(""), grid = el('<div class="keys__grid"></div>'), rows = el('<div class="keys__rows"></div>');
    const icon = (g) => {
      const s = S("svg", { viewBox: "-50 -50 100 100", "aria-hidden": "true" }), at = (i) => { const a = ((360 * i) / n - 90) * (Math.PI / 180); return [37 * Math.cos(a), 37 * Math.sin(a)]; };
      S("path", { d: `M${range(n).map((i) => at(i).map((z) => z.toFixed(1)).join(" ")).join("L")}Z`, class: `keys__shape${g[1] ? " keys__shape--over" : ""}` }, s);
      dot(s, at(g[0]), 11, "keys__one"), dot(s, at(g[0] + (g[1] ? n - 1 : 1)), 7, "keys__two");
      return s;
    };
    const name = ([r, s]) => (s ? `turned over, then the marked corner at place ${r + 1}` : r ? `turn by ${(360 * r) / n} degrees` : "nothing moves");
    const draw = () => {
      grid.style.setProperty("--n", n === 8 ? 8 : n);
      grid.replaceChildren(...X.elements(n).map((g) => { const b = el(`<button type="button" class="keys__key" aria-label="${name(g)}"></button>`); b.append(icon(g)); b.addEventListener("click", () => { if (!x) x = g; else if (!y) y = g; else if (zs.length < 6) zs = [...zs, g]; keep(grid, draw); }); return b; }));
      const list = x && y ? X.rounds(n, x, y, zs) : [];
      rows.replaceChildren(...range(7).map((k) => {
        const p = k === 0 && x ? [x, y] : list[k], r = el(`<div class="keys__row${list[k] ? (X.same(...list[k]) ? " keys__row--same" : " keys__row--off") : ""}"><span>${k}</span></div>`);
        for (const g of [0, 1]) { const c = el('<div class="keys__side"></div>'); if (p?.[g]) c.append(icon(p[g])); r.append(c); }
        return r;
      }));
      say(next, !x ? "Press a motion for $x$." : !y ? "Now one for $y$." : zs.length < 6 ? `Press what happens in between: $z_${zs.length + 1}$.` : "The page is full. Begin again.");
      say(says, list.length ? X.saysRounds(n, list) : "On the left stands $U_k$, on the right $V_k$.");
    };
    const fresh = () => ((x = y = undefined), (zs = []), draw());
    box.append(side(choice(X.polygons.map((k) => [k, `$${k}$ corners`]), n, (k) => ((n = k), fresh())), next, grid, buttons([["Begin again", fresh]])), side(says, rows));
    draw();
  },

  undo(box) {
    let w = "";
    const says = line(), word = el('<p class="number undo__word"></p>'), low = el('<p class="number undo__low"></p>');
    const draw = () => {
      say(word, w ? `$${X.shown(w)}$` : "The empty word"), say(says, X.saysDepth(w));
      const d = X.depth(w, 6);
      say(low, d ? `$1 ${X.lowest(w, d).replace(/^(?!-)/, "+").split(" ").slice(0, 6).join(" ")}${X.lowest(w, d).split(" ").length > 6 ? " + \\cdots" : ""} + \\cdots$` : "$1$");
    };
    const add = (c) => () => { if (w.length < 16 || X.reduce(w + c).length < w.length) (w = X.reduce(w + c)), draw(); };
    box.append(side(word, says, low, buttons([["$a$", add("a")], ["$b$", add("b")], ["$a^{-1}$", add("A")], ["$b^{-1}$", add("B")]]), buttons([["Take the last one away", () => ((w = w.slice(0, -1)), draw())], ["Begin again", () => ((w = ""), draw())]])));
    draw();
  },

  clock(box) {
    let p = 3, k = 4, n = 1;
    const svg = picture(box, "0 0 640 210", "The counts on a clock"), says = line();
    const draw = () => {
      svg.replaceChildren();
      X.clock(n, p, k).forEach((r, j) => {
        const c = [320 + 104 * (j - (k - 1) / 2), 80], at = (i, q) => { const a = ((360 * i) / p - 90) * (Math.PI / 180); return [c[0] + q * Math.cos(a), c[1] + q * Math.sin(a)]; };
        dot(svg, c, 44, `clock__face${r ? "" : " clock__face--zero"}`);
        for (const i of range(p)) dot(svg, at(i, 44), 4, "clock__hour");
        seg(svg, [c, at(r, 31)], "clock__hand"), text(svg, [c[0], 160], "clock__value", r), text(svg, [c[0], 194], "clock__piece", "a".repeat(j + 1));
      });
      say(says, X.saysClock(n, p, k));
    };
    const s = slider("$n$", 1, 60, 1, n, (v) => ((n = v), draw()));
    box.append(side(says, s, buttons([["One press more", () => { const i = s.querySelector("input"); i.value = Math.min(60, n + 1); i.dispatchEvent(new Event("input", { bubbles: true })); }]]), choice(X.primes.map((q) => [q, `modulo $${q}$`]), p, (q) => ((p = q), draw())), choice([1, 2, 3, 4, 5, 6].map((q) => [q, `$k = ${q}$`]), k, (q) => ((k = q), draw()))));
    draw();
  },
};
