// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip, focused, inline } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, [p, q], cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
/** Buttons whose action is known by a name: [label, name, action]. */
const say = (node, words) => (node.innerHTML = inline(words));

export const pieces = {
  keys(box) {
    let now = X.zero, past = [], got = new Set(), best = [Infinity, X.zero], goal = 0, presses = 0;
    const shown = el('<div class="keys__shown" aria-live="polite"></div>'), says = line();
    const draw = (note = "") => {
      const v = X.value(now), t = X.targets[goal], hit = X.targets.findIndex((u) => u.at && X.same(u.at, now));
      if (hit >= 0) got.add(hit);
      const far = Math.abs(v - Math.sqrt(3));
      if (far < best[0]) best = [far, now];
      const b = el("<b></b>"), digits = el("<span></span>");
      say(b, `$${X.exact(now)}$`), (digits.textContent = X.digits(now)), shown.replaceChildren(b, digits);
      goals.childNodes.forEach((b, i) => b.classList.toggle("keys__got", got.has(i)));
      say(says, note || (hit >= 0 ? `This is $${X.targets[hit].name}$, after ${X.many(presses, "press", "presses")}.` : t.at ? `Wanted: $${t.name}$, rounded ${X.digits(t.at)}.` : `Wanted: $\\sqrt3$, rounded 1.73205081. The nearest number so far is ${best[0] < 1e-8 ? "less than 0.00000001" : best[0].toFixed(8)} away.`));
      act.children[4].disabled = !past.length;
    };
    const go = (k) => () => {
      const next = X.keys[k](now);
      if (!next) return draw("One cannot turn over $0$.");
      if (next.flat().some((x) => `${x}`.length > 9)) return draw("The fractions have become too long for the display. Take a step back or begin again.");
      past.push(now), (now = next), presses++, draw();
    };
    const act = buttons([["$+\\,1$", go("plus")], ["$-\\,1$", go("minus")], ["$\\times \\sqrt2$", go("root")], ["$1 \\div$", go("turn")], ["Back", () => ((now = past.pop()), presses--, draw())], ["Begin again", () => ((now = X.zero), (past = []), (presses = 0), draw())]]);
    const goals = choice(X.targets.map((t, i) => [i, `$${t.name}$`]), 0, (i) => ((goal = i), draw()));
    box.append(side(goals, shown, act, says));
    draw();
  },

  tiles(box) {
    const svg = picture(box, "-6 -6 612 612", "A square, cut into rectangles of one shape"), says = line(), qs = [[-1, 1], [1, 2], [1, 1], [2, 1], [3, 1]];
    let p = 4, q = qs[3], other = false;
    const draw = () => {
      svg.replaceChildren();
      S("rect", { x: 0, y: 0, width: 600, height: 600, class: "tiles__square" }, svg);
      const t = X.plan(p, q, other), K = 600 / p;
      if (t) for (const [x, y, w, h] of X.tiles(p, q, other)) if (w > 0 && q[0] > 0) S("rect", { x: x * K, y: y * K, width: w * K, height: h * K, class: w > h ? "tiles__lie" : "tiles__stand" }, svg);
      if (t && t.r > 0 && q[0] < 0) for (let k = 0; k < p; k++) S("rect", { x: 0, y: k * K, width: 606, height: K, class: "tiles__long" }, svg);
      says.textContent = X.planWords(p, q, other);
    };
    const two = buttons([["Take the other root", () => ((other = !other), draw())]]);
    box.append(side(slider("The number $p$", 1, 8, 1, p, (v) => ((p = v), (other = false), draw())), choice(qs.map((v) => [v, `$q = ${v[1] === 1 ? v[0] : `\\frac{${v[0]}}{${v[1]}}`}$`]), q, (v) => ((q = v), (other = false), draw())), two, says));
    draw();
  },

  world(box) {
    let w = X.worlds[0], first, done, table;
    const says = line(), grid = el('<div class="world__grid"></div>'), found = el('<p class="quiet" aria-live="polite"></p>');
    const draw = (words) => {
      const all = X.members(w);
      grid.replaceChildren();
      grid.style.setProperty("--n", w.p);
      for (const x of all) {
        const name = X.word(x), b = el(`<button type="button" aria-label="${name}">${inline(`$${name}$`)}</button>`);
        b.classList.toggle("world__first", first?.join() === x.join());
        b.classList.toggle("world__done", done.has(x.join()));
        b.addEventListener("click", () => {
          if (!first) return (first = x), keep(grid, () => draw(`$${name}$ times \u2026`));
          const y = first, r = X.times(w, y, x);
          if (r.join() === "1,0") done.add(x.join()), done.add(y.join());
          first = undefined;
          keep(grid, () => draw(X.timesWords(w, y, x)));
        });
        grid.append(b);
      }
      const can = all.filter((x) => X.partner(w, x)).length;
      found.textContent = `${done.size} of ${all.length - 1} numbers other than 0 have a partner so far.${done.size === can ? " There are no more to be found." : ""}`;
      say(says, words ?? "Press two numbers, one after the other. The same one twice is allowed.");
    };
    const load = (v) => ((w = v), (first = undefined), (done = new Set()), draw());
    box.append(side(choice(X.worlds.map((v) => [v, v.name]), w, load), says, grid, found));
    load(w);
  },

  pairs(box) {
    let t = X.tables[0], seen, now;
    const says = line(), grid = el('<div class="pairs__grid" role="group" aria-label="The pairs of roots"></div>'), sums = el('<p class="quiet" aria-live="polite"></p>'), roots = el('<div class="pairs__roots"></div>');
    const small = (list, i, name) => {
      const svg = S("svg", { viewBox: "-50 -50 100 100", role: "img", "aria-label": `Root ${i + 1} of the polynomial ${name}` }), R = Math.max(...list.map(X.C.size));
      seg(svg, [[-46, 0], [46, 0]], "pairs__axis"), seg(svg, [[0, -46], [0, 46]], "pairs__axis");
      list.forEach(([x, y], k) => dot(svg, [(x / R) * 34, (-y / R) * 34], k === i ? 12 : 5, k === i ? "pairs__this" : "pairs__other"));
      return svg;
    };
    const draw = () => {
      grid.replaceChildren(el("<span></span>"));
      grid.style.setProperty("--n", t.b.length);
      t.b.forEach((_, j) => grid.append(small(t.b, j, "above")));
      t.a.forEach((_, i) => {
        grid.append(small(t.a, i, "at the left"));
        t.b.forEach((_, j) => {
          const k = X.colour(t, i, j), on = seen.has(k), b = el(`<button type="button" aria-label="Row ${i + 1}, column ${j + 1}"></button>`);
          if (on) b.classList.add(`pairs__c${k}`);
          if (now?.[0] === i && now[1] === j) b.classList.add("pairs__now");
          b.addEventListener("click", () => (seen.add(k), (now = [i, j]), keep(grid, draw)));
          grid.append(b);
        });
      });
      const left = seen.size < t.laws.length;
      say(says, now ? X.tableWords(t, ...now) : `Left the roots $a$ of $${t.f}$, above the roots $b$ of $${t.g}$.`);
      sums.textContent = left ? `${X.many(seen.size, "colour")} so far. Some cells are still white.` : `${X.many(seen.size, "colour")}, and no white cell is left.`;
    };
    const load = (v) => ((t = v), (seen = new Set()), (now = undefined), draw());
    box.append(side(choice(X.tables.map((v) => [v, v.name]), t, load), says, grid, sums));
    load(t);
  },

  bill(box) {
    const svg = picture(box, "-210 -210 420 420", "The roots of an equation in the plane"), says = line(), sum = el('<p class="bill__sum" aria-live="polite"></p>');
    let e = X.bills[0], G, bought, paid;
    const draw = () => {
      svg.replaceChildren();
      seg(svg, [[-205, 0], [205, 0]], "bill__axis"), seg(svg, [[0, -205], [0, 205]], "bill__axis");
      const free = X.owned(G, bought), K = 185 / e.view, n = e.roots.length, [far, size] = X.marks(e.roots, K);
      e.roots.forEach(([x, y], i) => {
        const g = S("g", {}, svg), p = [x * K, -y * K], mine = bought.includes(i), gift = !mine && free.includes(i);
        dot(g, p, far, "bill__far"), dot(g, p, size, mine ? "bill__root bill__root--mine" : gift ? "bill__root bill__root--free" : "bill__root");
        if (mine) text(g, [p[0], p[1] + 6], "bill__num", bought.indexOf(i) + 1);
        press(g, `Root ${i + 1}`, () => {
          if (free.includes(i)) return;
          paid.push(X.price(G, bought, i)), bought.push(i), keep(svg, draw);
        });
      });
      const total = paid.reduce((a, b) => a * b, 1), all = free.length === n, f = Array.from({ length: n }, (_, i) => i + 1).reduce((a, b) => a * b, 1), gifts = free.length - bought.length;
      say(sum, paid.length ? `$${paid.join(" \\cdot ")}${paid.length > 1 ? ` = ${total}` : ""}$` : "$1$");
      say(says, !paid.length ? `${n} roots. Nothing is bought yet.` : `${X.many(bought.length, "root")} bought, ${gifts} free. ${all ? `That is all. Without a discount it would be $${n}! = ${f}$.` : `${X.many(n - free.length, "root is", "roots are")} still missing.`}`);
    };
    const load = (v) => ((e = v), (G = X.group(e.gens)), (bought = []), (paid = []), draw());
    box.append(side(choice(X.bills.map((v) => [v, v.name]), e, load), sum, says, buttons([["Begin again", () => load(e)]])));
    load(e);
  },

  halve(box) {
    const says = line(), rows = el('<div class="halve__rows"></div>');
    let steps;
    const draw = () => {
      rows.replaceChildren(...Array.from({ length: 6 }, (_, i) => {
        const n = steps[i], row = el('<div class="halve__row"></div>');
        if (n === undefined) return row.append(el("<b>\u00a0</b>")), row;
        const k = X.twos(n), s = `${n}`;
        row.append(el(`<b>${s.length > 14 ? `${s.slice(0, 5)}\u2026 (${s.length} digits)` : s}</b>`), el(`<span aria-label="${X.many(k, "factor")} two">${"<i>2</i>".repeat(k)}<em>${k ? "times an odd number" : "odd"}</em></span>`));
        return row;
      }));
      const n = steps.at(-1), k = X.twos(n);
      next.children[0].disabled = !k;
      says.textContent = k ? `The degree ${steps.length > 1 ? "now" : "at the beginning"} contains ${X.many(k, "factor")} 2.` : `After ${X.many(steps.length - 1, "step")} the degree is odd, and there is a real root.`;
    };
    const next = buttons([["Form all pairs", () => (steps.push(X.pairs(steps.at(-1))), draw())]]);
    const load = (n) => ((steps = [n]), draw());
    box.append(side(choice([4n, 6n, 7n, 8n, 12n, 16n, 48n].map((n) => [n, `Degree ${n}`]), 4n, load), next, says, rows));
    load(4n);
  },

  map(box) {
    const W = 700, H = 420, svg = picture(box, `0 0 ${W} ${H}`, "The numbers of the list in the plane"), under = S("g", {}, svg), says = line();
    let size = 4, wide = false, K = 105, all, at = [W / 2 + 1.72 * K, H / 2 - 0.5 * K];
    const fit = () => (wide ? Math.min(105, ...all.map(({ at: [x, y] }) => Math.min((W / 2 - 10) / (Math.abs(x) || 1e-9), (H / 2 - 10) / (Math.abs(y) || 1e-9)))) : 105);
    const put = ([x, y]) => [W / 2 + x * K, H / 2 - y * K];
    const near = () => all.reduce((b, e) => { const p = put(e.at), d = Math.hypot(p[0] - at[0], p[1] - at[1]); return d < b[0] - 1e-9 ? [d, e, p] : b; }, [Infinity]);
    const draw = () => {
      under.replaceChildren();
      seg(under, [[0, H / 2], [W, H / 2]], "map__axis"), seg(under, [[W / 2, 0], [W / 2, H]], "map__axis");
      for (const e of all) { const p = put(e.at); if (p[0] > -9 && p[0] < W + 9 && p[1] > -9 && p[1] < H + 9) dot(under, p, Math.max(2.5, 13 - 1.7 * e.size), e.f.length === 2 ? "map__dot map__dot--one" : "map__dot"); }
      const [, e, p] = near(), here = all.filter((e) => { const p = put(e.at); return p[0] >= 0 && p[0] <= W && p[1] >= 0 && p[1] <= H; }).length;
      dot(under, p, 15, "map__near"), seg(under, [at, p], "map__line");
      ring.draw();
      say(says, `${X.many(all.length, "number")} up to size ${size}, ${here === all.length ? "all" : here} of them in this picture. Next to the ring: $${X.short(e.at)}$, a root of $${X.show(e.f)}$. Its price is ${e.f.length - 1}, and it came with size ${e.size}.`);
    };
    const view = () => { const [x, y] = [(at[0] - W / 2) / K, (H / 2 - at[1]) / K]; K = fit(); at = put([x, y]); at = [Math.min(W - 5, Math.max(5, at[0])), Math.min(H - 5, Math.max(5, at[1]))]; draw(); };
    const load = (v) => ((size = v), (all = X.list(size)), view());
    const ring = grip(svg, { label: () => "The ring", cls: "map__ring", step: 7, at: () => at, to: ([x, y]) => ((at = [Math.min(W - 5, Math.max(5, x)), Math.min(H - 5, Math.max(5, y))]), draw()) });
    box.append(side(says, slider("Size", 2, 8, 1, size, load), choice([[false, "Near $0$"], [true, "All numbers"]], false, (v) => ((wide = v), view()))));
    load(size);
  },
};
