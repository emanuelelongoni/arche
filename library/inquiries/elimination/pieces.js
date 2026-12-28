// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, press, inline, el, group, focused } from "../draw.js";
import * as X from "./math.js";

const num = (x) => String(x).replace("-", "−");
/** Draws again and gives the focus back to the thing with the same mark. */
const keep = (box, draw) => {
  const at = focused(box)?.dataset?.k;
  draw();
  if (at !== undefined) box.querySelector(`[data-k="${at}"]`)?.focus({ preventScroll: true });
};
const many = (n, one, more) => `${n || "no"} ${n === 1 ? one : more}`;
const big = (s) => s[0].toUpperCase() + s.slice(1);

export const pieces = {
  square(box) {
    const on = new Set();
    const tiles = el('<div class="el-tiles"></div>'), table = el('<div class="el-primes"></div>'), says = line();
    for (const n of X.seven) {
      const b = el(`<button type="button" aria-pressed="false">${n}</button>`);
      b.addEventListener("click", () => (on.has(n) ? on.delete(n) : on.add(n), b.setAttribute("aria-pressed", on.has(n)), draw()));
      tiles.append(b);
    }
    const draw = () => {
      const e = X.together([...on]), odd = X.PRIMES.filter((_, i) => e[i] % 2);
      table.replaceChildren(...X.PRIMES.map((p, i) => el(`<span class="${e[i] % 2 ? "el-odd" : ""}">${inline(`$${p}^{${e[i]}}$`)}</span>`)));
      const product = [...on].reduce((a, b) => a * b, 1);
      says.textContent = !on.size ? "Nothing is chosen yet." : odd.length ? `The product is ${product}. Not a square: ${odd.join(", ")} ${odd.length === 1 ? "has an odd exponent" : "have odd exponents"}.` : `The product is ${product}, and this is ${Math.round(Math.sqrt(product))} times itself. A square.`;
    };
    box.append(tiles, table, says);
    draw();
  },

  rows(box) {
    let t = X.sheaves, old = [], from = 0, to = 1;
    const table = el('<div class="el-rows"></div>'), says = line(), name = ["first", "second", "third"];
    const pick = (label, first, act) => { const c = choice(name.map((n, i) => [i, n]), first, act), w = el(`<div class="el-pick"><span>${label}</span></div>`); w.append(c); return w; };
    const go = (m) => { if (from === to) return; old.push(t), (t = X.addRow(t, from, to, m)), draw(); };
    const acts = buttons([["Add it", () => go(1)], ["Take it away", () => go(-1)], ["One step back", () => ((t = old.pop()), draw())]]);
    const draw = () => {
      table.replaceChildren(...["x", "y", "z", ""].map((h) => el(`<span class="el-head">${h ? inline(`$${h}$`) : ""}</span>`)));
      t.forEach((r, i) => r.forEach((x, j) => table.append(el(`<span class="${j === 3 ? "el-right" : x === (i === j ? 1 : 0) ? "el-good" : ""}">${num(x)}</span>`))));
      const good = t.flatMap((r, i) => r.slice(0, 3).map((x, j) => x === (i === j ? 1 : 0))).filter(Boolean).length;
      acts.children[0].disabled = acts.children[1].disabled = from === to;
      acts.children[2].disabled = !old.length;
      const steps = big(many(old.length, "step", "steps"));
      says.textContent = X.finished(t) ? `${steps}. Now one can read it: x = ${num(t[0][3])}, y = ${num(t[1][3])}, z = ${num(t[2][3])}.` : from === to ? "Choose two different rows." : `${steps}. ${good} of the nine numbers on the left ${good === 1 ? "is as it" : "are as they"} should be.`;
    };
    box.append(table, says, pick("Use the row", 0, (v) => ((from = v), draw())), pick("on the row", 1, (v) => ((to = v), draw())), acts);
    draw();
  },

  rain(box) {
    let kept = [], drops = 0, last = null, films = [];
    const n = X.PACKETS, svg = picture(box, "0 0 700 350", "Drops, and what is left of them"), says = line(), k = 38;
    const bits = (g, d, x, y, cls) => { for (let i = 0; i < n; i++) S("rect", { x: x + i * k, y, width: k - 4, height: k - 6, rx: 4, class: (d >> (n - 1 - i)) & 1 ? cls : "el-dry" }, g); };
    const drop = () => {
      if (kept.length === n) (kept = []), (drops = 0);
      const d = Math.floor(Math.random() * 2 ** n), r = X.reduce(kept, d);
      drops++, (last = { d, r });
      if (r) kept.push(r);
      if (kept.length === n) films.push(drops);
    };
    const whole = () => { do drop(); while (kept.length < n); };
    const draw = () => {
      svg.replaceChildren();
      const label = (t, x, y) => (S("text", { x, y, class: "el-label" }, svg).textContent = t);
      label("the new drop", 8, 26), label("what is left of it", 8, 126), label("useful so far", 380, 26);
      bits(svg, last?.d ?? 0, 8, 40, "el-wet"), bits(svg, last?.r ?? 0, 8, 140, "el-new");
      [...kept].sort((a, b) => b - a).forEach((d, i) => bits(svg, d, 380, 40 + i * k, d === last?.r ? "el-new" : "el-wet"));
      for (let i = kept.length; i < n; i++) bits(svg, 0, 380, 40 + i * k, "el-dry");
      const mean = films.reduce((a, b) => a + b, 0) / films.length;
      const past = films.length ? ` ${big(many(films.length, "film", "films"))} so far, with ${mean.toFixed(1)} drops on average.` : "";
      says.textContent = (!last ? "It has not rained yet." : `${big(many(drops, "drop", "drops"))}, ${kept.length} of 8 useful.${last.r ? "" : " The last one was superfluous."}${kept.length === n ? " The film is complete." : ""}`) + past;
    };
    box.append(says, buttons([["One drop", () => (drop(), draw())], ["Until the film is complete", () => (whole(), draw())], ["Thirty films", () => { for (let i = 0; i < 30; i++) whole(); draw(); }]]));
    draw();
  },

  order(box) {
    let order = [], best = null;
    const { at, lines } = X.net, svg = picture(box, "0 0 520 460", "Nine points in a square, joined by lines"), says = line();
    const draw = () => {
      const { fresh, gone } = X.fill(9, lines, order), done = gone.size === 9;
      if (done) best = Math.min(best ?? 99, fresh.length);
      svg.replaceChildren();
      const put = (a, b, cls) => {
        const [p, q] = [at[a], at[b]], d = [q[0] - p[0], q[1] - p[1]], far = Math.max(Math.abs(d[0]), Math.abs(d[1])) > 200 && (d[0] === 0 || d[1] === 0 || Math.abs(d[0]) === Math.abs(d[1])), m = far ? 0.16 : 0;
        S("path", { d: `M${p}Q${(p[0] + q[0]) / 2 - m * d[1]} ${(p[1] + q[1]) / 2 + m * d[0]} ${q}`, class: `${cls}${gone.has(a) || gone.has(b) ? " el-gone" : ""}` }, svg);
      };
      lines.forEach(([a, b]) => put(a, b, "el-line")), fresh.forEach(([a, b]) => put(a, b, "el-line el-fresh"));
      at.forEach(([x, y], i) => {
        const out = gone.has(i), g = group(svg, { class: `el-dot${out ? " el-out" : ""}`, "data-k": i });
        S("circle", { cx: x, cy: y, r: 24 }, g);
        S("text", { x, y: y + 8 }, g).textContent = out ? order.indexOf(i) + 1 : "";
        if (!out) press(g, `Point in row ${Math.floor(i / 3) + 1}, column ${(i % 3) + 1}`, () => (order.push(i), keep(box, draw)));
      });
      says.textContent = `${big(many(fresh.length, "new line", "new lines"))}${done ? " in all" : " so far"}.${best === null ? "" : ` Your best order makes ${best}.`}`;
      row.children[0].disabled = !order.length;
    };
    const row = buttons([["One step back", () => (order.pop(), draw())], ["Begin again", () => ((order = []), draw())]]);
    box.append(says, row);
    draw();
  },

  shadow(box) {
    let l = 0, u = 2, pairs = [];
    const k = 66, O = [190, 330], svg = picture(box, "0 0 700 430", "Three lines from below, three from above, and a shadow on the ground"), says = line();
    const on = (x, y) => [O[0] + k * x, O[1] - k * y], a = -2.6, b = 7.4, names = ["first", "second", "third"];
    const draw = () => {
      svg.replaceChildren();
      const [lo, hi] = X.shadow(X.everyPair), top = (x) => Math.min(...X.above.map(([m, c]) => m * x + c)), bottom = (x) => Math.max(...X.below.map(([m, c]) => m * x + c));
      const xs = Array.from({ length: 121 }, (_, i) => lo + ((hi - lo) * i) / 120);
      S("path", { d: `M${xs.map((x) => on(x, top(x))).join("L")}L${xs.reverse().map((x) => on(x, bottom(x))).join("L")}Z`, class: "el-region" }, svg);
      const draws = (list, i, cls) => list.forEach(([m, c], j) => {
        const [p, q] = [on(a, m * a + c), on(b, m * b + c)];
        S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: `${cls}${i === j ? " el-chosen" : ""}` }, svg);
      });
      draws(X.below, l, "el-below"), draws(X.above, u, "el-above");
      S("rect", { x: 0, y: 372, width: 700, height: 58, fill: "#fff" }, svg);
      const [from, to] = X.shadow(pairs), x1 = Math.max(from, a), x2 = Math.min(to, b);
      if (pairs.length) S("line", { x1: on(x1, 0)[0], x2: on(x2, 0)[0], y1: 388, y2: 388, class: "el-dark" }, svg);
      for (let x = -2; x <= 7; x++) S("text", { x: on(x, 0)[0], y: 422 }, svg).textContent = num(x);
      const right = from === lo && to === hi, side = from === -X.FAR ? (to === X.FAR ? "no limit yet" : `x at most ${num(to)}`) : to === X.FAR ? `x at least ${num(from)}` : `x from ${num(from)} to ${num(to)}`;
      says.textContent = !pairs.length ? "No shadow has been collected yet." : `${big(many(pairs.length, "pair", "pairs"))} collected. What the shadows have in common: ${side.replace("−0", "0")}.${right ? " This is the shadow of the whole region." : ""}`;
    };
    const add = () => { if (!pairs.some(([p, q]) => p === l && q === u)) pairs.push([l, u]); draw(); };
    const pick = (label, first, act) => { const w = el(`<div class="el-pick"><span>${label}</span></div>`); w.append(choice(names.map((n, i) => [i, n]), first, act)); return w; };
    box.append(says, pick("Line below", 0, (v) => ((l = v), draw())), pick("Line above", 2, (v) => ((u = v), draw())), buttons([["Collect the shadow of this pair", add], ["Begin again", () => ((pairs = []), draw())]]));
    draw();
  },

  towns(box) {
    let roads = X.start(), gone = [], changed = [];
    const { names, at } = X.towns, svg = picture(box, "0 0 700 450", "Six towns and the roads between them"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const all = [...roads].map(([e, d]) => [e, d, ...e.split("-").map(Number)]);
      for (const [e, , a, b] of all) S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: `el-road${changed.includes(e) ? " el-newer" : ""}` }, svg);
      for (const [e, d, a, b] of all) {
        const s = { "2-3": 0.34, "1-4": 0.4, "0-4": 0.3, "0-3": 0.6, "1-5": 0.5, "2-5": 0.6, "2-4": 0.62, "0-5": 0.42 }[e] ?? 0.5, x = at[a][0] + s * (at[b][0] - at[a][0]), y = at[a][1] + s * (at[b][1] - at[a][1]);
        S("circle", { cx: x, cy: y, r: 19, class: "el-plate" }, svg);
        S("text", { x, y: y + 8, class: changed.includes(e) ? "el-bold" : "" }, svg).textContent = d;
      }
      at.forEach(([x, y], i) => {
        if (gone.includes(i)) return;
        const end = i === 0 || i === 5, g = group(svg, { class: `el-town${end ? " el-end" : ""}`, "data-k": i });
        S("circle", { cx: x, cy: y, r: 26 }, g);
        S("text", { x, y: y + 8 }, g).textContent = names[i];
        if (!end) press(g, `Leave out the town ${names[i]}`, () => { const z = X.leave(roads, i); (roads = z.roads), (changed = z.changed), gone.push(i), keep(box, draw); });
      });
      const last = gone.length ? `${names[gone.at(-1)]} is gone, and ${changed.length ? `${many(changed.length, "road is", "roads are")} new or shorter` : "nobody had to change anything"}.` : "Nobody has been left out yet.";
      says.textContent = gone.length === 4 ? `Left out: ${gone.map((i) => names[i]).join(", ")}. The shortest way from A to B has the length ${roads.get("0-5")}.` : last;
    };
    box.append(says, buttons([["Begin again", () => ((roads = X.start()), (gone = []), (changed = []), draw())]]));
    draw();
  },

  round(box) {
    let d = 3, second = null;
    const says = line(), sums = el('<div class="el-sums"></div>');
    const draw = () => {
      const f = (x) => num(Number.isInteger(x) ? x : +x.toFixed(6)), r = second === null ? null : X.machine(0.0001, d, second);
      const rows = ["$0.0001\\,x + y = 1$", "$x + y = 2$"];
      if (r) rows.push(`$${f(r.a).replace("−", "-")}\\,y = ${f(r.b).replace("−", "-")}$`);
      sums.replaceChildren(...rows.map((t, i) => el(`<p class="${i === 2 ? "el-out3" : second !== null && i === (second ? 1 : 0) ? "el-used" : ""}">${inline(t)}</p>`)));
      says.textContent = !r ? "The machine is waiting. Which equation shall it use to remove x?" : `With ${d} digits the machine finds y = ${f(r.y)} and then x = ${f(r.x)}. ${Math.abs(r.x - 1) < 0.01 ? "That is nearly right." : "The true x is a little more than 1."}`;
    };
    const w = el('<div class="el-pick"><span>Digits</span></div>');
    w.append(choice([[3, "3"], [4, "4"], [5, "5"], [8, "8"]], 3, (v) => ((d = v), draw())));
    box.append(sums, says, buttons([["Use the first equation", () => ((second = false), draw())], ["Use the second equation", () => ((second = true), draw())]]), w);
    draw();
  },
};
