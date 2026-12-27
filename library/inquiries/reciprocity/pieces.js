// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, num, group } from "../draw.js";
import * as X from "./math.js";

const text = (to, x, y, t, cls = "") => {
  const n = S("text", { x, y, class: `txt ${cls}` }, to);
  n.textContent = t;
  return n;
};
const signs = { 1: "+", "-1": "−", 0: "0" };
const said = (n) => (n === 1 ? "one crossing" : `${n} crossings`);
const labelled = (label, row) => {
  const d = el(`<div class="choose"><span>${inline(label)}</span></div>`);
  d.append(row);
  return d;
};
const times = (list) => {
  const m = new Map();
  for (const p of list) m.set(p, (m.get(p) ?? 0) + 1);
  return [...m].map(([p, k]) => (k > 1 ? `${p}^{${k}}` : p)).join(" \\cdot ");
};

/** Values of polynomials, split into primes, and the primes sorted by a remainder. */
const collect = (box, kinds, sorts, last, first) => {
  let kind = kinds[0], by = first, x = 0, found = new Set();
  const all = X.primes(2, last);
  const lines = el('<div class="lines" aria-live="polite"></div>'), grid = el('<div class="sorted"></div>'), says = line();
  const show = (k) => {
    const v = X.values[kind].f(k), p = X.factors(v);
    return `<p>${inline(`$x = ${k}$: $\\ ${v}${p.length > 1 ? ` = ${v < 0 ? "-" : ""}${times(p)}` : ""}$`)}</p>`;
  };
  const draw = () => {
    lines.innerHTML = Array.from({ length: Math.min(x, 5) }, (_, i) => show(x - Math.min(x, 5) + i)).join("");
    const cols = [...new Set(all.map((p) => p % by))].sort((a, b) => a - b);
    grid.innerHTML = cols.map((c) => `<div class="col"><b>${c}</b><span>${all.filter((p) => p % by === c).map((p) => `<i class="${found.has(p) ? "came" : ""}">${p}</i>`).join("")}</span></div>`).join("");
    const n = all.filter((p) => found.has(p)).length;
    says.innerHTML = inline(x > last ? `Every prime up to $${last}$ that is not dark now will never come.` : `${x} values. Of the ${all.length} primes up to $${last}$, ${n} have come so far.`);
  };
  const go = (k) => {
    for (; k > 0 && x <= last; k--, x++) for (const p of X.factors(X.values[kind].f(x))) found.add(p);
    draw();
  };
  const begin = (k) => ((kind = k), (x = 0), (found = new Set()), go(5));
  box.append(
    choice(kinds.map((k) => [k, X.values[k].name]), kind, begin),
    lines,
    buttons([["Next", () => go(1)], ["Ten more", () => go(10)], [`Up to $x = ${last}$`, () => go(last + 1)]]),
    labelled("Primes by their remainder on division by", choice(sorts.map((s) => [s, `${s}`]), by, (s) => ((by = s), draw()))),
    says,
    grid,
  );
  go(5);
};

export const pieces = {
  values(box) {
    collect(box, ["five", "three", "two"], [3, 4, 5, 8, 10, 12], 113, 4);
  },

  cubes(box) {
    collect(box, ["nine", "cube"], [3, 4, 5, 7, 9, 12], 157, 4);
  },

  table(box) {
    const U = 40, list = X.primes(3, 43), N = list.length;
    let order = list, now = null;
    const svg = picture(box, `0 0 ${(N + 1) * U + 4} ${(N + 1) * U + 4}`, "A table of the odd primes up to 43, each against each");
    svg.setAttribute("role", "group");
    const side = el("<div></div>"), says = line();
    const draw = (focus) => {
      svg.replaceChildren();
      order.forEach((p, i) => {
        text(svg, (i + 1.5) * U, U * 0.68, p, now?.includes(p) ? "txt--on" : "");
        text(svg, U * 0.5, (i + 1.66) * U, p, now?.includes(p) ? "txt--on" : "");
      });
      order.forEach((p, i) => order.forEach((q, j) => {
        const r = S("rect", { x: (j + 1) * U, y: (i + 1) * U, width: U, height: U, class: `cell ${p === q ? "cell--none" : X.isSquare(q, p) ? "cell--yes" : ""}` }, svg);
        if (p === q) return;
        press(r, `Row ${p}, column ${q}`, () => ((now = [p, q]), draw(true)));
        if (now?.[0] === p && now[1] === q && focus) r.focus({ preventScroll: true });
      }));
      if (now) for (const [p, q] of [now, [now[1], now[0]]]) S("rect", { x: (order.indexOf(q) + 1) * U + 2, y: (order.indexOf(p) + 1) * U + 2, width: U - 4, height: U - 4, class: "ring" }, svg);
      if (!now) return void (says.textContent = "Dark: the prime of the column is a square for the prime of the row.");
      const tell = (p, q) => { const x = X.root((x) => x * x - q, p); return x < 0 ? `$${p}$ divides no number $x^2 - ${q}$.` : `$${p}$ divides $${x}^2 - ${q} = ${x * x - q}$.`; };
      const [p, q] = now;
      says.innerHTML = inline(`${tell(p, q)} ${tell(q, p)} ${X.isSquare(p, q) === X.isSquare(q, p) ? "The two answers agree." : "The two answers are opposite."}`);
    };
    side.append(el("<figcaption>Press a field. The one that lies opposite across the diagonal is marked too.</figcaption>"),
      labelled("Order", choice([["size", "By size"], ["four", "By remainder for 4"]], "size", (v) => ((order = v === "size" ? list : [...list].sort((a, b) => (a % 4) - (b % 4) || a - b)), draw()))), says);
    box.append(side);
    draw();
  },

  shuffle(box) {
    let n = 7, a = 2;
    const W = 640, H = 300, svg = picture(box, `0 0 ${W} ${H}`, "Cards, their strings and the crossings");
    const pick = el("<div></div>"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const at = X.shuffle(a, n), px = (i) => 26 + (i * (W - 52)) / (n - 1), c = X.crossings(at);
      at.forEach((y, x) => S("line", { x1: px(x), y1: 44, x2: px(y), y2: H - 44, class: `strand${x === y ? " strand--still" : ""}` }, svg));
      for (const [x, y] of c) {
        const d = px(y) - px(x), e = px(at[x]) - px(at[y]), t = d / (d + e);
        S("circle", { cx: px(x) + t * (px(at[x]) - px(x)), cy: 44 + t * (H - 88), r: n > 13 ? 4 : 6, class: "knot" }, svg);
      }
      at.forEach((y, x) => (text(svg, px(x), 30, x), text(svg, px(y), H - 16, x)));
      const s = X.signOf(at);
      says.innerHTML = inline(`${said(c.length)[0].toUpperCase() + said(c.length).slice(1)}, so $s_{${n}}(${a}) = ${s > 0 ? "+" : "-"}$. ${X.isSquare(a, n) ? `And $${n}$ divides $${X.root((x) => x * x - a, n)}^2 - ${a}$.` : `And $${n}$ divides no number $x^2 - ${a}$.`}`);
    };
    const fill = () => {
      const row = choice(Array.from({ length: n - 1 }, (_, i) => i + 1).filter((k) => X.gcd(k, n) === 1).map((k) => [k, `${k}`]), a, (k) => ((a = k), draw()));
      pick.replaceChildren(labelled("Multiply by", row));
    };
    box.append(labelled("Cards", choice([5, 7, 9, 11, 13, 15, 17].map((k) => [k, `${k}`]), n, (k) => ((n = k), (a = 2), fill(), draw()))), pick, says);
    fill();
    draw();
  },

  deal(box) {
    let [m, n] = [3, 5], now = "rows", before = null;
    const names = { rows: "by rows", columns: "by columns", diagonal: "along the diagonal" };
    const svg = picture(box, "0 0 640 420", "Cards on a table");
    const side = el("<div></div>"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const U = Math.min(620 / n, 400 / m, 84), x0 = (640 - n * U) / 2, y0 = (420 - m * U) / 2;
      for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) {
        const k = X.lay[now](m, n)(i, j);
        S("rect", { x: x0 + j * U + 4, y: y0 + i * U + 4, width: U - 8, height: U - 8, rx: 7, class: "card", style: `--k:${Math.round((k / (m * n - 1)) * 46)}%` }, svg);
        text(svg, x0 + (j + 0.5) * U, y0 + (i + 0.5) * U + 8, k, "txt--card");
      }
      if (!before) return void (says.innerHTML = inline(`$${m * n}$ cards, ${names[now]}. Lay them out in another way.`));
      const way = X.move(before, now, m, n), c = X.crossings(way).length;
      const stay = { row: way.every((q, p) => Math.floor(q / n) === Math.floor(p / n)), column: way.every((q, p) => q % n === p % n) };
      says.innerHTML = inline(`From ${names[before]} to ${names[now]}: ${said(c)}, so the sign is $${c % 2 ? "-" : "+"}$. ${stay.column ? "Every card has stayed in its column." : stay.row ? "Every card has stayed in its row." : "Rows and columns are mixed."}`);
    };
    const start = () => ((now = "rows"), (before = null), way.set("rows", true), draw());
    const way = choice([["rows", "By rows"], ["columns", "By columns"], ["diagonal", "Along the diagonal"]], now, (v) => v !== now && ((before = now), (now = v), draw()));
    side.append(labelled("Rows and columns", choice([["3,5", "3 and 5"], ["3,7", "3 and 7"], ["5,7", "5 and 7"], ["7,9", "7 and 9"]], "3,5", (v) => (([m, n] = v.split(",").map(Number)), start()))), labelled("Lay out", way), says);
    box.append(side);
    draw();
  },

  stairs(box) {
    const starts = [[1001, 9907], [103, 1009], [449, 1001], [2027, 5003]];
    let from = starts[0], done = [];
    const list = el('<div class="steps" aria-live="polite"></div>'), says = line();
    const sym = ([a, n]) => `s_{${n}}(${a})`;
    const state = () => ({ pair: done.length ? done.at(-1).pair : from, sign: done.reduce((s, d) => s * d.sign, 1) });
    const act = (k) => () => {
      const next = X.moves[k](state().pair);
      if (next) done.push({ ...next, k });
      draw();
    };
    const row = buttons([["Take the remainder", act("rest")], ["Take out a 2", act("two")], ["Turn it over", act("turn")], ["Back", () => (done.pop(), draw())]]);
    const draw = () => {
      const { pair, sign } = state(), first = Math.max(0, done.length - 6);
      let s = 1;
      const lines = [`$${sym(from)}$`, ...done.map((d) => ((s *= d.sign), `$${s < 0 ? "-" : "+"}\\,${sym(d.pair)}$ ${d.sign < 0 ? "the sign changes" : ""}`))];
      list.innerHTML = lines.slice(first).map((t, i, all) => `<p class="${i === all.length - 1 ? "now" : ""}">${inline(t)}</p>`).join("");
      ["rest", "two", "turn"].forEach((k, i) => (row.children[i].disabled = !X.moves[k](pair) || pair[0] === 1));
      row.children[3].disabled = !done.length;
      const end = pair[0] === 1;
      says.innerHTML = inline(end ? `One is always $+$. So $${sym(from)} = ${sign < 0 ? "-" : "+"}$, after ${done.length} moves.` : pair[0] >= pair[1] ? "The upper number is too large." : pair[0] % 2 ? `Remainders for $4$: $${pair[0]}$ leaves $${pair[0] % 4}$, $${pair[1]}$ leaves $${pair[1] % 4}$.` : `$${pair[1]}$ leaves $${pair[1] % 8}$ on division by $8$.`.replace("The upper number", "The number in brackets"));
      if (!end && pair[0] >= pair[1]) says.textContent = "The number in brackets is larger than the other one.";
    };
    box.append(choice(starts.map((p) => [p, `$${sym(p)}$`]), from, (p) => ((from = p), (done = []), draw())), list, row, says);
    draw();
  },

  suspects(box) {
    const strip = X.primes(3, 113);
    let a = 211;
    const input = el('<label class="entry"><span>The number</span><input type="number" inputmode="numeric" step="1" value="211"></label>');
    const row = el('<div class="strip"></div>'), says = line(), field = input.querySelector("input");
    const draw = () => {
      const ok = field.value !== "" && Number.isInteger(+field.value) && Math.abs(+field.value) <= 1e12;
      if (!ok) return void (says.textContent = "Write a whole number with at most twelve digits.");
      a = +field.value;
      row.innerHTML = strip.map((p) => { const s = X.sign(X.mod(a, p), p); return `<span class="${s < 0 ? "no" : s ? "yes" : ""}"><b>${p}</b>${signs[s]}</span>`; }).join("");
      const r = Math.round(Math.sqrt(Math.abs(a)));
      if (a >= 0 && r * r === a) return void (says.innerHTML = inline(`$${a} = ${r}^2$. Nobody will ever say no.`));
      const out = X.primes(3, 1000).find((p) => X.sign(X.mod(a, p), p) < 0);
      says.innerHTML = inline(out ? `The first prime that says no is $${out}$.` : "No prime up to $1000$ says no.");
    };
    field.addEventListener("input", draw);
    const set = (v) => () => ((field.value = v), draw());
    box.append(input, buttons([["$211$", set(211)], ["$144$", set(144)], ["$-1$", set(-1)], ["$6$", set(6)], ["$2 \\cdot 3 \\cdots 29 + 1$", set(6469693231)]]), row, says);
    draw();
  },

  corners(box) {
    let p = 5, q = 0;
    const svg = picture(box, "0 0 420 420", "A regular polygon with signs at the corners");
    const side = el("<div></div>"), pick = el("<div></div>"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const pt = (t, r = 150) => [210 + r * Math.cos((2 * Math.PI * t) / p), 210 - r * Math.sin((2 * Math.PI * t) / p)];
      S("polygon", { points: Array.from({ length: p }, (_, t) => pt(t).join()).join(" "), class: "poly" }, svg);
      const old = X.turned(p, 1), at = q ? X.turned(p, q) : old;
      for (let t = 0; t < p; t++) {
        const g = group(svg, { transform: `translate(${pt(t).join()})` });
        S("circle", { r: 21, class: `corner ${t ? (at[t] > 0 ? "corner--plus" : "corner--minus") : ""}` }, g);
        if (t) text(g, 0, 9, signs[at[t]], `txt--sign ${at[t] > 0 ? "txt--white" : ""}`);
        const [x, y] = pt(t, 188);
        text(svg, x, y + 7, t, "txt--quiet");
      }
      const star = p % 4 === 1 ? p : -p, [x, y] = X.total(p, at), v = p % 4 === 1 ? num(x, 3) : `${num(y, 3)}\\,i`;
      const kept = at.every((s, t) => s === old[t]);
      says.innerHTML = inline(q ? `The sign of the corner $t$ has gone to the corner $${q}t$. ${kept ? "All signs are as they were" : "All signs are exchanged"}, and the sum is $${v}$. So $${q}$ is ${kept ? "a" : "no"} square for $${p}$.` : `The sum of the corners with these signs is $${v}$. Its square is $${star}$.`);
    };
    const fill = () => {
      q = 0;
      pick.replaceChildren(labelled("The power", choice([[0, "none"], ...X.primes(3, 23).filter((k) => k !== p).map((k) => [k, `${k}`])], 0, (k) => ((q = k), draw()))));
    };
    side.append(labelled("Corners", choice([5, 7, 11, 13].map((k) => [k, `${k}`]), p, (k) => ((p = k), fill(), draw()))), pick, says);
    box.append(side);
    fill();
    draw();
  },
};
