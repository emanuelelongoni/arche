// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused, inline, glide } from "../draw.js";
import * as X from "./math.js";

const range = (n) => Array.from({ length: n }, (_, i) => i);
const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, [p, q], cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
/** A place on a circle with n places, clockwise from the top. */
const at = (i, n, r) => [r * Math.sin((2 * Math.PI * i) / n), -r * Math.cos((2 * Math.PI * i) / n)];
const say = (node, words) => (node.innerHTML = inline(words));
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const path = (pts) => `M${pts.map((p) => p.map((c) => c.toFixed(1)).join(" ")).join("L")}`;

export const pieces = {
  tables(box) {
    let t = X.clock();
    const says = line(), two = el('<div class="tables__two"></div>');
    const table = (kind, sign, cells, value) => {
      const g = el(`<div class="tables__grid" role="group" aria-label="${kind}"></div>`);
      g.append(el(`<b>${sign}</b>`), ...X.SIGNS.map((s) => el(`<b>${inline(`$${s}$`)}</b>`)));
      for (const x of range(4)) {
        g.append(el(`<b>${inline(`$${X.SIGNS[x]}$`)}</b>`));
        for (const y of range(4)) {
          const c = x < y ? `${x}${y}` : `${y}${x}`, v = X.SIGNS[value(x, y)];
          if (!cells.includes(c)) { g.append(el(`<span>${inline(`$${v}$`)}</span>`)); continue; }
          const b = el(`<button type="button" aria-label="${X.SIGNS[x]} ${kind} ${X.SIGNS[y]}">${inline(`$${v}$`)}</button>`);
          b.addEventListener("click", () => { t[kind === "plus" ? "sum" : "product"][c] = (value(x, y) + 1) % 4; keep(two, draw); });
          g.append(b);
        }
      }
      return g;
    };
    const draw = () => {
      two.replaceChildren(table("plus", "+", X.sumCells, (x, y) => X.plus(t, x, y)), table("times", "·", X.productCells, (x, y) => X.times(t, x, y)));
      const wrong = X.broken(t);
      two.classList.toggle("tables__good", !wrong);
      say(says, wrong ? wrong.words : "**No rule is broken.** This is a world with four numbers.".replaceAll("**", ""));
    };
    const zero = { sum: Object.fromEntries(X.sumCells.map((c) => [c, 0])), product: Object.fromEntries(X.productCells.map((c) => [c, 0])) };
    box.append(side(two, says, buttons([["The clock with four hours", () => ((t = X.clock()), draw())], ["Only zeros", () => ((t = structuredClone(zero)), draw())]])));
    draw();
  },

  sieve(box) {
    let pressed = [];
    const says = line(), rows = el('<div class="sieve__rows"></div>'), tally = el('<p class="quiet"></p>');
    const draw = () => {
      rows.replaceChildren();
      for (const d of [1, 2, 3, 4, 5]) {
        const row = el(`<div class="sieve__row"><b>${d}</b></div>`), list = el("<div></div>");
        for (const f of X.polynomials(d)) {
          const word = f.toString(2), b = el(`<button type="button" aria-label="${word}">${word}</button>`), out = X.crossed(pressed, f);
          b.classList.toggle("sieve__out", out), b.classList.toggle("sieve__in", pressed.includes(f) && !out);
          b.disabled = out;
          b.addEventListener("click", () => {
            const before = range(6).flatMap((e) => (e ? X.polynomials(e) : [])).filter((g) => X.crossed(pressed, g)).length;
            if (!pressed.includes(f)) pressed.push(f);
            const now = range(6).flatMap((e) => (e ? X.polynomials(e) : [])).filter((g) => X.crossed(pressed, g)).length;
            keep(rows, draw);
            say(says, `$${X.written(f)}$. ${now > before ? `It has crossed out ${X.many(now - before, "polynomial")}.` : "Nothing new is crossed out."}`);
          });
          list.append(b);
        }
        row.append(list), rows.append(row);
      }
      const all = [1, 2, 3, 4, 5].map((d) => X.polynomials(d)), open = all.flat().filter((f) => !X.crossed(pressed, f) && !pressed.includes(f)).length;
      if (!pressed.length) say(says, "The numbers on the left are the degrees. Begin at the top.");
      tally.textContent = open ? `${X.many(open, "polynomial is", "polynomials are")} still open.` : `Nothing is open. ${all.map((l, i) => `Degree ${i + 1}: ${l.filter((f) => pressed.includes(f) && !X.crossed(pressed, f)).length}`).join(", ")}.`;
    };
    box.append(side(says, tally, buttons([
      ["Press the next one", () => { const f = [1, 2, 3, 4, 5].flatMap(X.polynomials).find((g) => !pressed.includes(g) && !X.crossed(pressed, g)); if (f) [...rows.querySelectorAll("button")].find((b) => b.textContent === f.toString(2)).click(); }],
      ["Begin again", () => ((pressed = []), draw())],
    ]), rows));
    draw();
  },

  slide(box) {
    const svg = picture(box, "-230 -230 460 460", "Two rings of numbers, one inside the other"), says = line();
    let w = X.W[13], a = 3, b = 0, shown = 3, turns = 0; // turns: only the last turn may draw
    const draw = (turn = shown) => {
      shown = turn;
      const m = w.q - 1, size = w.n === 1 ? 22 : 16;
      svg.replaceChildren();
      dot(svg, [0, 0], 222, "slide__outer"), dot(svg, [0, 0], 162, "slide__inner");
      const sector = at(turn + b, m, 226);
      seg(svg, [[0, 0], sector], "slide__hand");
      dot(svg, [0, 0], 98, "slide__hub");
      for (const [r, off, kind] of [[192, 0, "Outer"], [130, turn, "Inner"]]) for (const k of range(m)) {
        const x = w.powers[k], p = at(k + off, m, r), g = S("g", {}, svg), on = kind === "Outer" ? k === a : k === b;
        dot(g, p, r > 150 ? 29 : 27, on ? "slide__seat slide__seat--on" : k === X.mod(a + b, m) && kind === "Outer" ? "slide__seat slide__seat--hit" : "slide__seat");
        S("text", { x: p[0].toFixed(1), y: (p[1] + size / 3).toFixed(1), class: "slide__num", style: `font-size:${size}px${on ? ";fill:#fff" : ""}` }, g).textContent = X.name(w, x);
        press(g, `${kind} ${X.name(w, x)}`, () => (kind === "Outer" ? go(k) : ((b = k), keep(svg, () => draw()), tell())));
      }
      text(svg, [0, -6], "slide__mid", `turned by`), text(svg, [0, 26], "slide__mid slide__mid--big", `${X.mod(a, m)}`);
    };
    const tell = () => { const N = (k) => X.name(w, w.powers[X.mod(k, w.q - 1)]), P = (k) => (/\+/.test(N(k)) ? `(${N(k)})` : N(k)); say(says, `${P(a)} · ${P(b)} = ${N(a + b)}. The places are ${a} + ${b} = ${a + b}${a + b >= w.q - 1 ? `, that is ${a + b - w.q + 1} after a full turn` : ""}.`); };
    const go = (k) => {
      const m = w.q - 1, from = shown, by = X.mod(k - from + m / 2, m) - m / 2, mine = ++turns;
      a = k;
      const name = focused(svg)?.getAttribute?.("aria-label");
      glide(420, (s) => { if (mine === turns) draw(from + by * s); }).then(() => { if (mine !== turns) return; draw(k); if (name) [...svg.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true }); });
      tell();
    };
    const load = (v) => (turns++, (w = v), (a = 1), (b = 0), draw(1), tell());
    const how = el('<p class="quiet"></p>');
    const about = () => say(how, w.n === 1 ? `Modulo ${w.p}, the walk multiplies by ${w.g}.` : `Here $t^${w.n} = t + 1$ and the numbers count modulo ${w.p}. The walk multiplies by $t$.`);
    box.append(side(choice([7, 13, 8, 9].map((q) => [X.W[q], `${q} numbers`]), w, (v) => (load(v), about())), says, how));
    about(), draw(3), tell();
  },

  adder(box) {
    const svg = picture(box, "-230 -230 460 460", "The numbers other than 0 on a circle, and the triangle of a sum"), says = line(), list = el('<p class="quiet"></p>');
    let w = X.W[9], a = 2, b = 3, next = 0;
    const draw = () => {
      const m = w.q - 1, k = X.mod(b - a, m), z = X.onemore(w, k), sum = z === undefined ? undefined : (a + z) % m, size = w.n === 1 ? 22 : 16;
      svg.replaceChildren();
      dot(svg, [0, 0], 178, "jumps__ring");
      const three = (i, cls) => S("path", { d: `${path((z === undefined ? [0, k] : [0, k, z]).map((x) => at(x + i, m, 178)))}Z`, class: cls }, svg);
      three(0, "adder__first"), three(a, "adder__now");
      for (const i of range(m)) {
        const g = S("g", {}, svg), p = at(i, m, 178), name = X.name(w, w.powers[i]), on = i === a || i === b;
        dot(g, p, 31, on ? "slide__seat slide__seat--on" : i === sum ? "slide__seat slide__seat--hit" : "slide__seat");
        S("text", { x: p[0].toFixed(1), y: (p[1] + size / 3).toFixed(1), class: "slide__num", style: `font-size:${size}px${on ? ";fill:#fff" : ""}` }, g).textContent = name;
        press(g, `Number ${name}`, () => { if (next) b = i; else (a = i), (b = i); next = 1 - next; keep(svg, draw); });
      }
      const N = (i) => X.name(w, w.powers[i]);
      say(says, `${N(a)} plus ${N(b)} ${z === undefined ? "is 0" : `is ${N(sum)}`}. The places are ${a} and ${b}, their distance is ${k}. ${z === undefined ? "Here the list is silent." : `The list says $Z(${k}) = ${z}$, and ${a} + ${z} = ${a + z}${a + z >= m ? `, that is ${sum}` : ""}.`}`);
      say(list, next ? "Now press the second number, or the same one again." : "The dashed figure is the one of the list. It begins at the number 1.");
    };
    box.append(side(choice([7, 13, 8, 9].map((q) => [X.W[q], `${q} numbers`]), w, (v) => ((w = v), (a = 1), (b = 2), (next = 0), draw())), says, list));
    draw();
  },

  ruler(box) {
    const svg = picture(box, "-210 -210 420 420", "A round table with seats"), says = line(), bar = el('<div class="ruler__bar"></div>');
    let N, k, lamps;
    const draw = () => {
      svg.replaceChildren();
      dot(svg, [0, 0], 140, "ruler__table");
      const n = X.distances(lamps, N);
      for (const a of lamps) for (const b of lamps) if (a < b) seg(svg, [at(a, N, 140), at(b, N, 140)], n[X.mod(b - a, N)] > 1 ? "ruler__ray ruler__ray--twice" : "ruler__ray");
      for (const i of range(N)) {
        const g = S("g", {}, svg), p = at(i, N, 172), on = lamps.includes(i);
        dot(g, p, N > 21 ? 16 : 19, on ? "ruler__seat ruler__seat--on" : "ruler__seat");
        S("text", { x: p[0].toFixed(1), y: (p[1] + 5).toFixed(1), class: "ruler__num" }, g).textContent = i;
        press(g, `Seat ${i}`, () => { lamps = on ? lamps.filter((x) => x !== i) : lamps.length < k ? [...lamps, i] : [...lamps.slice(1), i]; keep(svg, draw); });
      }
      bar.replaceChildren(...range(N - 1).map((s) => el(`<i class="ruler__n${Math.min(n[s + 1], 2)}">${s + 1}</i>`)));
      const missing = n.slice(1).filter((x) => !x).length, twice = n.slice(1).filter((x) => x > 1).length;
      say(says, lamps.length < k ? `${lamps.length} of ${X.many(k, "lamp")}. ${twice ? `${X.many(twice, "distance is", "distances are")} measured more than once.` : "No distance is measured twice so far."}` : missing ? `${X.many(missing, "distance is", "distances are")} missing, ${twice} more than once. The next lamp replaces the oldest one.` : "Every distance exactly once.");
    };
    const load = (t) => (([N, k] = t), (lamps = [0]), draw());
    box.append(side(choice(X.tables.map((t) => [t, `${t[0]} seats, ${t[1]} lamps`]), X.tables[0], load), says, bar, buttons([["Turn all lamps by one seat", () => ((lamps = lamps.map((x) => (x + 1) % N)), draw())], ["Begin again", () => load([N, k])]])));
    load(X.tables[0]);
  },

  echo(box) {
    const n = 12, u = 34, svg = picture(box, `${-u * 1.2} ${-u * 1.2} ${u * (n + 2.4)} ${u * (n + 2.4)}`, "A signal on a board, and its shifted copy"), says = line();
    let s = X.signals[0], a = 3, b = 0, most = 0;
    const draw = () => {
      svg.replaceChildren();
      for (const i of range(n + 1)) seg(svg, [[i * u, 0], [i * u, n * u]], "echo__line"), seg(svg, [[0, i * u], [n * u, i * u]], "echo__line");
      const place = (i, h) => [(i + 0.5) * u, (n - h + 0.5) * u], hits = X.common(s.h, a, b);
      s.h.forEach((h, i) => dot(svg, place(i, h), 13, "echo__dot"));
      s.h.forEach((h, i) => { const [x, y] = place(i + a, h + b); if (i + a > -2 && i + a < n + 1 && h + b > -1 && h + b < n + 2) dot(svg, [x, y], hits.includes(i) ? 15 : 10, hits.includes(i) ? "echo__copy echo__copy--hit" : "echo__copy"); });
      if (a || b) most = Math.max(most, hits.length);
      say(says, a || b ? `Shifted by ${a} in time and ${b} in height: ${X.many(hits.length, "common dot")}. The most so far is ${most}.`.replaceAll("-", "−") : "The copy lies on the original: 12 common dots.");
    };
    const move = (x, y) => () => { a = Math.max(1 - n, Math.min(n - 1, a + x)), b = Math.max(1 - n, Math.min(n - 1, b + y)), draw(); };
    const load = (v) => ((s = v), (a = 3), (b = 0), (most = 0), draw());
    box.append(side(choice(X.signals.map((v) => [v, v.name]), s, load), says, buttons([["Earlier", move(-1, 0)], ["Later", move(1, 0)], ["Higher", move(0, 1)], ["Lower", move(0, -1)]]), buttons([["Find the worst shift", () => {
      let best = -1;
      for (const x of range(2 * n - 1).map((i) => i - n + 1)) for (const y of range(2 * n - 1).map((i) => i - n + 1)) { const c = X.common(s.h, x, y).length; if ((x || y) && (x > 0 || (x === 0 && y > 0)) && c > best) (best = c), (a = x), (b = y); }
      draw();
    }]])));
    load(s);
  },

  fib(box) {
    const svg = picture(box, "-26 -26 452 452", "All pairs of neighbours in the sequence"), says = line(), list = el('<p class="fib__list"></p>'), seen = new Map(), log = el('<div class="fib__log"></div>');
    let i = X.primes.indexOf(7);
    const draw = () => {
      const p = X.primes[i], f = X.fibonacci(p), u = 400 / p, place = (n) => [(f[n % f.length] + 0.5) * u, 400 - (f[(n + 1) % f.length] + 0.5) * u];
      seen.set(p, f.length);
      svg.replaceChildren();
      S("rect", { x: 0, y: 0, width: 400, height: 400, class: "fib__board" }, svg);
      if (p < 24) for (const k of range(p - 1)) seg(svg, [[(k + 1) * u, 0], [(k + 1) * u, 400]], "echo__line"), seg(svg, [[0, (k + 1) * u], [400, (k + 1) * u]], "echo__line");
      S("path", { d: path(range(f.length + 1).map(place)), class: "fib__way" }, svg);
      for (const n of range(f.length)) dot(svg, place(n), Math.max(4, Math.min(11, u * 0.32)), n ? "fib__dot" : "fib__dot fib__dot--first");
      say(says, `Modulo ${p} it is back after ${f.length} steps. The dots are the pairs of neighbours, beginning with $(0, 1)$.`);
      list.textContent = f.slice(0, 32).join("\u2002") + (f.length > 32 ? " …" : "");
      log.replaceChildren(...X.primes.map((q) => { const b = el(`<button type="button" aria-label="Modulo ${q}" aria-pressed="${q === p}"><b>${q}</b><span>${seen.get(q) ?? "·"}</span></button>`); b.addEventListener("click", () => { i = X.primes.indexOf(q); keep(log, draw); }); return b; }));
    };
    box.append(side(says, list, log));
    draw();
  },

  jumps(box) {
    const svg = picture(box, "-215 -215 430 430", "The numbers other than 0 on a circle"), says = line(), tally = el('<p class="quiet"></p>');
    let w = X.W[16], got, last;
    const draw = (words) => {
      const m = w.q - 1, r = m > 40 ? 7 : m > 20 ? 11 : 15;
      svg.replaceChildren();
      dot(svg, [0, 0], 180, "jumps__ring");
      for (const o of got) if (o.length > 1) S("path", { d: `${path(o.map((k) => at(k, m, 180)))}Z`, class: `jumps__way jumps__way--${o.length}${o.includes(last) ? " jumps__way--now" : ""}` }, svg);
      for (const k of range(m)) {
        const g = S("g", {}, svg), p = at(k, m, 180), o = got.find((q) => q.includes(k));
        if (r < 13) dot(g, p, 12, "jumps__far");
        dot(g, p, r, o ? `jumps__dot jumps__dot--${o.length}` : "jumps__dot");
        if (r > 10) S("text", { x: p[0].toFixed(1), y: (p[1] + 5).toFixed(1), class: "jumps__num" }, g).textContent = k;
        press(g, `Place ${k}`, () => { const q = X.ring(w, k); last = k; if (!o) got.push(q); keep(svg, () => draw(`Place${q.length > 1 ? "s" : ""} ${q.join(", ")}: ${X.many(q.length, "jump")}, then it is back.`)); });
      }
      say(says, words ?? `Each jump multiplies the place by ${w.p}, on a circle with ${m} places.`);
      const lengths = [...new Set(got.map((o) => o.length))].sort((a, b) => a - b);
      tally.textContent = got.length ? lengths.map((l) => `Length ${l}: ${X.many(got.filter((o) => o.length === l).length, "ring")}`).join(". ") + "." : "Nothing is pressed yet.";
    };
    const load = (v) => ((w = v), (got = []), (last = undefined), draw());
    box.append(side(choice([8, 9, 16, 27, 64].map((q) => [X.W[q], `${q} numbers`]), w, load), says, tally, buttons([["Show all rings", () => { for (const k of range(w.q - 1)) if (!got.some((o) => o.includes(k))) got.push(X.ring(w, k)); draw("All numbers other than 0 are in rings."); }], ["Begin again", () => load(w)]])));
    load(w);
  },
};
