// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, inline, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const says = (node, words) => (node.innerHTML = inline(words));
/** Draw again, and give the focus back to the thing with the same name. */
const keep = (node, redraw) => {
  const now = focused(node), name = node.contains(now) && now.getAttribute("aria-label");
  redraw();
  if (name) [...node.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const any = (list) => list[Math.floor(Math.random() * list.length)];
const cards = (n) => (n === 1 ? "one card" : `${n} cards`);
/** Heaps as columns of cards, from x0 on, with the floor at y0. */
const heaps = (parent, h, x0, y0, w, t, cls = "card") =>
  h.forEach((s, i) => {
    for (let j = 0; j < s; j++) S("rect", { x: (x0 + i * w * 1.25).toFixed(1), y: (y0 - (j + 1) * t).toFixed(1), width: w, height: (t * 0.8).toFixed(1), rx: 3, class: `${cls}${i ? "" : ` ${cls}--first`}` }, parent);
  });

export const pieces = {
  heaps(box) {
    const W = 760, H = 330, svg = picture(box, `0 0 ${W} ${H}`, "Heaps of cards"), words = line(), trail = el('<p class="heaps__trail"></p>');
    let n = 10, way = [[7, 3]], held = null;
    const start = (h) => ((way = [h]), (held = null), draw());
    const touch = (i) => {
      if (way.length > 1) return says(words, "The game has begun. Begin again to move single cards.");
      if (held === null) return i < way[0].length && ((held = i), draw());
      const h = [...way[0]], from = held;
      held = null;
      if (from !== i) h[from]--, (h[i] = (h[i] ?? 0) + 1), (way = [X.sorted(h)]);
      draw();
    };
    const draw = () =>
      keep(svg, () => {
        svg.replaceChildren();
        const h = way.at(-1), places = h.length + (way.length === 1 && h.length < n ? 1 : 0), u = Math.min(74, (W - 20) / Math.max(places, 6)), t = Math.min(26, 270 / Math.max(...h));
        S("path", { d: `M0 296H${W}`, class: "floor" }, svg);
        for (let i = 0; i < places; i++) {
          const g = S("g", {}, svg), x = 10 + i * u;
          S("rect", { x, y: 0, width: u, height: H, class: "far" }, g);
          for (let j = 0; j < (h[i] ?? 0); j++) S("rect", { x: x + u * 0.1, y: 292 - (j + 1) * t, width: u * 0.8, height: t * 0.8, rx: 4, class: `card${held === i && j === h[i] - 1 ? " card--held" : ""}` }, g);
          if (h[i]) text(g, [x + u / 2, 320], "heaps__num", h[i]);
          else S("rect", { x: x + u * 0.1, y: 292 - t, width: u * 0.8, height: t * 0.8, rx: 4, class: "card--none" }, g);
          press(g, h[i] ? `Heap ${i + 1}, ${cards(h[i])}` : "A new heap", () => touch(i));
        }
        says(words, held === null ? X.heapWords(way) : `Where should this card go? Press a heap${places > h.length ? ", or the empty place" : ""}.`);
        const from = Math.max(0, way.length - 7);
        trail.textContent = `So far: ${from ? "… → " : ""}${way.slice(from).map((p) => p.join(" ")).join(" → ")}`;
      });
    box.append(words, buttons([["Take one card from every heap", () => ((held = null), way.push(X.move(way.at(-1))), draw())], ["Back to the beginning", () => start(way[0])], ["Another beginning", () => start(any(X.partitions(n)))]]), trail, el('<p class="quiet">How many cards?</p>'), choice([7, 8, 9, 10, 11, 12, 15].map((k) => [k, `$${k}$`]), n, (k) => ((n = k), start([k]))));
    draw();
  },

  map(box) {
    const svg = picture(box, "0 0 760 510", "All positions, and the way from each to the next"), words = line();
    let m, held = null;
    const set = (n) => {
      m = X.mapOf(n);
      held = m.points.find((p) => p.depth === m.depth).h.join();
      draw();
    };
    const draw = () =>
      keep(svg, () => {
        svg.replaceChildren();
        const du = Math.min(64, 690 / Math.max(1, m.width)), x0 = 380 - (m.width * du) / 2, bottom = 440, dv = Math.min(70, 410 / Math.max(1, m.depth)), r = Math.min(14, du * 0.42, dv * 0.42);
        const at = (p) => [x0 + p.x * du, bottom - p.depth * dv], on = new Set(X.future(held.split(",").map(Number)).way.map((h) => h.join()));
        for (const ring of m.rings) {
          const a = at(ring[0]), b = at(ring.at(-1)), cls = ring.some((p) => on.has(p.h.join())) ? "way way--on" : "way";
          if (ring.length === 1) S("circle", { cx: a[0], cy: a[1] + 16, r: 14, class: cls }, svg);
          else S("path", { d: `M${a}H${b[0]}C${b[0] + 30} ${b[1] + 60} ${a[0] - 30} ${a[1] + 60} ${a}`, class: cls }, svg);
        }
        for (const p of m.points) if (!p.ring) S("path", { d: `M${at(p)}L${at(p.next)}`, class: on.has(p.h.join()) ? "way way--on" : "way" }, svg);
        for (const p of m.points) {
          const g = S("g", {}, svg), [x, y] = at(p), k = p.h.join();
          S("circle", { cx: x, cy: y, r: Math.max(r, Math.min(du, dv) / 2), class: "far" }, g);
          S("circle", { cx: x, cy: y, r, class: `spot${on.has(k) ? " spot--on" : ""}${k === held ? " spot--held" : ""}` }, g);
          press(g, `Heaps ${p.h.join(", ")}`, () => ((held = k), draw()));
        }
        const h = held.split(",").map(Number);
        says(words, X.mapWords(h));
        small.replaceChildren(), heaps(small, h, 4, 118, 20, 11);
      });
    const small = S("svg", { viewBox: "0 0 260 122", class: "map__small", role: "img", "aria-label": "The heaps of the dot" });
    const row = side(words);
    row.prepend(small);
    box.append(row, el('<p class="quiet">How many cards?</p>'), choice([6, 7, 8, 9, 10].map((k) => [k, `$${k}$`]), 8, set));
    set(8);
  },

  board(box) {
    const svg = picture(box, "0 0 760 440", "Boxes in a trough with slanted sides"), words = line(), s = 34, zero = [380, 420];
    const at = ([i, j]) => [zero[0] + (i - j) * s, zero[1] - (i + j - 1) * s];
    let n = 10, now, turned = false, before = 0, marked = 0, nodes = [];
    S("path", { d: `M${zero[0] - 11 * s} ${zero[1] - 11 * s}L${zero}L${zero[0] + 11 * s} ${zero[1] - 11 * s}`, class: "trough" }, svg);
    const back = S("g", {}, svg), front = S("g", {}, svg);
    const place = () => {
      nodes.forEach((g, k) => {
        const [x, y] = at(now[k]), d = now[k][0] + now[k][1] - 1;
        g.style.transform = `translate(${x}px, ${y}px)`;
        g.setAttribute("class", `press box box--${d % 2}${k === marked ? " box--marked" : ""}`);
        g.setAttribute("aria-label", `Card ${now[k][1]} of heap ${now[k][0]}, level ${d}`);
      });
      const top = Math.min(10, Math.max(...now.map(([i, j]) => i + j - 1)));
      back.replaceChildren();
      for (let d = 1; d <= top; d++) for (let i = 1; i <= d; i++) {
        const [x, y] = at([i, d + 1 - i]);
        S("path", { d: `M${x} ${y - s}L${x + s} ${y}L${x} ${y + s}L${x - s} ${y}Z`, class: "hole" }, back);
      }
      says(words, X.boardWords(now, turned, before));
    };
    const start = (h) => {
      now = X.cardsOf(h);
      (turned = false), (before = 0), (marked = now.findIndex(([, j]) => j === 1)), front.replaceChildren();
      nodes = now.map((_, k) => {
        const g = S("g", {}, front);
        S("path", { d: `M0 ${3 - s}L${s - 3} 0L0 ${s - 3}L${3 - s} 0Z` }, g);
        press(g, "Card", () => ((marked = k), place()));
        return g;
      });
      place();
    };
    const wheels = () => {
      if (turned && X.levels(X.fall(now)) < X.levels(now)) return says(words, "Put the heaps in order first.");
      (now = X.turn(now)), (turned = true), (before = 0), place();
    };
    const drop = () => {
      if (!turned) return says(words, "Make the move first.");
      before = X.levels(now);
      if (X.levels(X.fall(now)) === before) return says(words, "The heaps are in order already, and nothing falls. Make the next move.");
      (now = X.fall(now)), (turned = false), place();
    };
    box.append(words, buttons([["Make the move", wheels], ["Put the heaps in order", drop], ["Another beginning", () => start(any(X.partitions(n)))]]), el('<p class="quiet">How many cards?</p>'), choice([6, 7, 8, 9, 10].map((k) => [k, `$${k}$`]), n, (k) => ((n = k), start(any(X.partitions(k))))));
    start([5, 5]);
  },

  dough(box) {
    const ROWS = 11, svg = picture(box, `0 0 760 ${ROWS * 34 + 44}`, "The strip of dough, one row for each fold"), words = line(), diary = el('<p class="diary"></p>');
    let q = 9, p = 1, way;
    const start = () => ((way = [[p, q]]), draw());
    const draw = () => {
      svg.replaceChildren();
      const from = Math.max(0, way.length - ROWS);
      for (const [x, t] of [[26, "fold"], [66, "0"], [370, "½"], [678, "1"], [722, "diary"]]) text(svg, [x, 26], "dough__num dough__num--head", t);
      way.slice(from).forEach(([a, b], k) => {
        const y = 40 + k * 34, last = from + k === way.length - 1;
        S("rect", { x: 60, y, width: 620, height: 24, rx: 5, class: `dough${last ? " dough--now" : ""}` }, svg);
        S("path", { d: `M370 ${y}V${y + 24}`, class: "dough__middle" }, svg);
        S("circle", { cx: 60 + (620 * a) / b, cy: y + 12, r: last ? 10 : 7, class: last ? "raisin raisin--now" : "raisin" }, svg);
        text(svg, [26, y + 19], "dough__num", from + k);
        text(svg, [722, y + 19], "dough__num", X.letter([a, b]));
      });
      says(words, X.doughWords(way));
      diary.textContent = `Diary: ${way.length > 40 ? "… " : ""}${way.slice(-40).map(X.letter).join("")}`;
    };
    const slide = el("<div></div>"), again = () => slide.replaceChildren(slider(`The raisin begins at a multiple of $\\frac1{${q}}$:`, 0, q, 1, p, (v) => ((p = v), start())));
    box.append(words, diary, buttons([["Fold", () => (way.push(X.fold(way.at(-1))), draw())], ["Begin again", start]]), slide, choice([3, 5, 7, 8, 9, 31, 100].map((k) => [k, `1/${k}`]), q, (k) => ((p = Math.round((p / q) * k)), (q = k), again(), start())));
    again(), start();
  },

  diary(box) {
    const svg = picture(box, "0 0 760 250", "The piece of dough that remains, and the same piece enlarged"), row = el('<p class="diary diary--big" aria-live="polite"></p>'), words = line();
    let word = "";
    const draw = () => {
      svg.replaceChildren();
      const { left, parts, turned } = X.pieceOf(word), a = 30 + (700 * left) / parts, b = 30 + (700 * (left + 1)) / parts, r = X.ringPlace(word || "L");
      S("rect", { x: 30, y: 20, width: 700, height: 46, rx: 5, class: "dough" }, svg);
      S("rect", { x: a, y: 20, width: b - a, height: 46, class: "dough__rest" }, svg);
      S("path", { d: `M${a} 66L30 150M${b} 66L730 150`, class: "dough__zoom" }, svg);
      S("rect", { x: 30, y: 150, width: 700, height: 60, rx: 5, class: "dough__rest" }, svg);
      S("path", { d: "M380 150V210", class: "dough__middle" }, svg);
      if (word) {
        const x = r[0] / r[1];
        S("circle", { cx: 30 + 700 * x, cy: 43, r: 8, class: "raisin raisin--now" }, svg);
        S("circle", { cx: 30 + 700 * (x * parts - left), cy: 180, r: 11, class: "raisin raisin--now" }, svg);
      }
      for (const [k, x] of [[0, 205], [1, 555]]) text(svg, [x, 236], "dough__num", `next letter ${(k === 1) !== turned ? "R" : "L"}`);
      row.textContent = word || "…";
      says(words, X.diaryWords(word));
    };
    const add = (c) => (word.length < 12 ? ((word += c), draw()) : says(words, `Twelve letters, and the piece has the length $\\frac1{4096}$. That is enough for this picture.`));
    box.append(row, words, buttons([["$L$", () => add("L")], ["$R$", () => add("R")], ["Take the last letter back", () => ((word = word.slice(0, -1)), draw())], ["Begin again", () => ((word = ""), draw())]]), el('<p class="quiet">Above is the whole strip. Below is the piece in which the raisin can have begun, enlarged.</p>'));
    draw();
  },

  push(box) {
    const ROWS = 14, svg = picture(box, `0 0 760 ${ROWS * 30 + 16}`, "A pushed raisin and an honest one, one row for each fold"), words = line();
    let e = 5, first = 30, ys = [first];
    const draw = () => {
      svg.replaceChildren();
      const at = ys.map((a) => a / 100), xs = X.shadow(ys).map(([a, q]) => Number(a) / Number(q) / 100), from = Math.max(0, ys.length - ROWS), x = (v) => 50 + 660 * v, y = (k) => 20 + (k - from) * 30;
      for (let k = from; k < ys.length; k++) S("path", { d: `M50 ${y(k)}H710`, class: "push__row" }, svg), text(svg, [24, y(k) + 6], "dough__num", k);
      const way = (v) => v.map((a, k) => [a, k]).slice(from).map(([a, k], i) => `${i ? "L" : "M"}${x(a).toFixed(1)} ${y(k)}`).join("");
      S("path", { d: way(at), class: "push__way" }, svg), S("path", { d: way(xs), class: "push__way push__way--shadow" }, svg);
      for (let k = from; k < ys.length; k++) S("circle", { cx: x(at[k]).toFixed(1), cy: y(k), r: 9, class: "raisin raisin--now" }, svg), S("circle", { cx: x(xs[k]).toFixed(1), cy: y(k), r: 6, class: "raisin--shadow" }, svg);
      says(words, X.pushWords(ys, e));
    };
    const go = (by) => (ys.length > 60 ? says(words, "Sixty folds, and the shadow is still there.") : (ys.push(X.pushed(ys.at(-1), by * e)), draw()));
    const start = () => ((ys = [first]), draw());
    box.append(words, buttons([["Fold and push left", () => go(-1)], ["Fold only", () => go(0)], ["Fold and push right", () => go(1)], ["Begin again", start]]), el('<p class="quiet"><span class="key"></span>the pushed raisin <span class="key key--shadow"></span>an honest one</p>'), el('<p class="quiet">How strong is a push?</p>'), choice([[2, "$0.02$"], [5, "$0.05$"], [10, "$0.1$"]], e, (v) => ((e = v), start())), slider("The pushed raisin begins at this number of hundredths:", 0, 100, 1, 30, (v) => ((first = v), start())));
    draw();
  },

  list(box) {
    const row = el('<ol class="list__row"></ol>'), now = el('<p class="list__now" aria-live="polite"></p>'), words = line(), start2 = el('<div class="list__start"></div>');
    let kind = "add", a = 3, b = 2, n, steps, used, stopped, found;
    const MOST = 50000;
    const begin = () => ((n = kind === "primes" ? 2n : 2n ** BigInt(a) * 3n ** BigInt(b)), (steps = 0), (used = -1), (stopped = !X.next(X.lists[kind].of, n)), (found = []), draw());
    const draw = () => {
      row.innerHTML = X.lists[kind].of.map(([p, q], i) => `<li class="${i === used ? "list__used" : ""}">${inline(`$\\frac{${p}}{${q}}$`)}</li>`).join("");
      now.innerHTML = inline(`${X.product(n)}${n > 9n && n < 10n ** 12n ? ` $= ${n}$` : ""}`);
      says(words, X.listWords(steps, stopped, found));
    };
    const step = () => {
      const s = X.next(X.lists[kind].of, n);
      if (!s) return (stopped = true), (used = -1), false;
      (n = s.n), (used = s.i), steps++;
      const e = kind === "primes" ? X.powerOf2(n) : 0;
      if (e) found.push(e);
      return !e;
    };
    const go = (many) => {
      let more = true;
      for (let i = 0; i < many && more; i++) more = step();
      draw();
      if (more && many === MOST) says(words, `After $${steps}$ steps no new power of $2$ has come yet. Press the button again to go on.`);
    };
    const choose = () => {
      start2.replaceChildren();
      if (kind === "primes") start2.append(el(`<p class="quiet">${inline("The beginning is $2$.")}</p>`));
      else start2.append(slider("Factors $2$ at the beginning:", 0, 6, 1, a, (v) => ((a = v), begin())), slider("Factors $3$ at the beginning:", 0, 6, 1, b, (v) => ((b = v), begin())));
      last.textContent = kind === "primes" ? "Go on to the next power of 2" : "Go on to the end";
      begin();
    };
    const row2 = buttons([["One step", () => go(1)], ["Go on to the end", () => go(MOST)], ["Begin again", begin]]), last = row2.children[1];
    box.append(choice(Object.entries(X.lists).map(([k, v]) => [k, v.name]), kind, (k) => ((kind = k), choose())), row, now, words, row2, start2);
    choose();
  },
};
