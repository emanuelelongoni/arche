// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, focused } from "../draw.js";
import * as X from "./math.js";

const keep = (box, draw) => {
  const old = focused(box)?.dataset?.key;
  draw();
  if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
};
const plus = (a) => `$${a.join(" + ")}$`;

export const pieces = {
  merge(box) {
    const starts = [[3, 3, 3, 3, 3, 1, 1], [7, 5, 5, 1, 1, 1], [5, 5, 5, 1, 1, 1, 1, 1]];
    let k = 0, a = starts[0], hand = null, note = "";
    const bars = el('<div class="bars"></div>'), says = line();
    const hit = (i) => {
      note = "";
      const b = hand === null ? null : hand === i ? X.halve(a, i) : X.join(a, hand, i);
      if (hand === null) hand = i;
      else if (b) (a = b), (hand = null);
      else if (hand === i) (hand = null), (note = "An odd bar does not break in the middle.");
      else (hand = null), (note = "These two are not equal.");
      keep(box, draw);
    };
    const draw = () => {
      bars.style.minHeight = "";
      bars.replaceChildren(...a.map((n, i) => {
        const b = el(`<button type="button" class="${i === hand ? "held" : ""}" aria-label="Bar of length ${n}" style="width:${(n * 100) / 20}%"><b>${n}</b></button>`);
        b.dataset.key = i;
        b.addEventListener("click", () => hit(i));
        return b;
      }));
      const odd = a.every((n) => n % 2), d = X.different(a);
      says.innerHTML = inline(`${plus(a)}. ${note || (hand !== null ? "Now press an equal bar, or the same one again." : odd && d ? "All odd, and all different." : odd ? "All numbers are odd." : d ? "**All numbers are different.**" : "")}`);
    };
    const go = (v) => ((k = v), (a = starts[v]), (hand = null), (note = ""), draw());
    box.append(choice(starts.map((s, i) => [i, plus(s)]), 0, go), bars, says, buttons([["Back to the beginning", () => go(k)]]));
    draw();
  },

  subtract(box) {
    const red = ["Ruby", "Rolf", "Rita", "Ralf", "Rosa"], blue = ["Bert", "Bella", "Boris", "Beate", "Bruno"], ush = ["Una", "Uli", "Udo", "Ute"];
    const left = [...red, ...ush], right = [...blue, ...ush], y = (i) => 24 + i * 44 + (i > 4 ? 14 : 0);
    let f = [5, 0, 7, 2, 8, 1, 6, 4, 3], who = null, k = 0;
    const fig = el('<div class="lists"></div>'), svg = picture(fig, "0 0 640 420", "Two lists of nine people with lines between them"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const way = who === null ? [] : X.walk(f, 5, 5, who).slice(0, k), end = way.at(-1), done = end && end[1] < 5;
      f.forEach((b, a) => S("line", { x1: 180, y1: y(a), x2: 460, y2: y(b), class: way.some(([x]) => x === a) ? "way" : "" }, svg));
      way.slice(1).forEach(([a]) => S("path", { d: `M460,${y(a)} H180`, class: "back" }, svg));
      [[left, 110, 0], [right, 530, 1]].forEach(([list, x, side]) => list.forEach((n, i) => {
        const g = S("g", { class: `person ${i > 4 ? "usher" : side ? "blue" : "red"} ${way.some((w) => w[side] === i) ? "on" : ""}` }, svg);
        S("rect", { x: x - 68, y: y(i) - 18, width: 136, height: 36, rx: 6 }, g);
        S("text", { x, y: y(i) + 1 }, g).textContent = n;
        if (!side && i < 5) { g.dataset.key = i; press(g, `${n}, in red`, () => ((who = i), (k = 1), keep(box, draw))); }
      }));
      const [a, b] = end ?? [];
      says.innerHTML = inline(!end ? "Press one of the five in red." : done ? `**${red[who]} belongs to ${right[b]}**${k > 1 ? `, by way of ${way.slice(0, -1).map((w) => right[w[1]]).join(", ")}` : ", at once"}.` : `${left[a]} leads to ${right[b]}, who is an usher. So we go on from ${right[b]} on the left.`);
      more.children[0].disabled = !end || done;
    };
    const more = buttons([["Go on", () => (k++, draw())], ["Other partners", () => ((f = X.shuffle(9)), (who = null), (k = 0), draw())]]);
    box.append(fig, el("<figcaption>On the left red and ushers, on the right blue and ushers</figcaption>"), says, more);
    draw();
  },

  stairs(box) {
    const all = { 7: 0, 12: 0, 15: 0, 18: 0 };
    let n = 12, i = 2, a;
    const c = 24, fig = el('<div class="stairs"></div>'), svg = picture(fig, "0 0 640 196", "A sum as rows of squares"), says = line();
    const lists = Object.fromEntries(Object.keys(all).map((m) => [m, X.parts(+m).filter(X.different)]));
    const draw = () => {
      svg.replaceChildren();
      const s = X.slope(a), y0 = 14;
      a.forEach((m, r) => X.range(m).forEach((x) => {
        const low = r === a.length - 1, end = r < s && x === m - 1;
        S("rect", { x: 20 + x * c, y: y0 + r * (c + 2), width: c - 2, height: c, class: `${low ? "low" : ""} ${end ? "end" : ""}` }, svg);
        if (end) S("circle", { cx: 20 + x * c + c / 2 - 1, cy: y0 + r * (c + 2) + c / 2, r: 5 }, svg);
      }));
      const u = X.lay(a), d = X.take(a);
      act.children[0].disabled = !u;
      act.children[1].disabled = !d;
      says.innerHTML = inline(`${plus(a)}: the shortest row has $${a.at(-1)}$, the slope $${s}$. ${u || d ? `The number of terms is ${a.length % 2 ? "odd" : "even"}.` : "**Here neither is possible.** This one is left over."}`);
    };
    const pick = (j) => ((i = (j + lists[n].length) % lists[n].length), (a = lists[n][i]), draw());
    const act = buttons([["Lay the row on the slope", () => ((a = X.lay(a)), draw())], ["Take the slope off", () => ((a = X.take(a)), draw())]]);
    box.append(choice(Object.keys(all).map((m) => [+m, `$${m}$`]), n, (v) => ((n = v), pick(0))), fig, el('<figcaption>The shortest row is coloured, and the slope has dots</figcaption>'), says, act, buttons([["Another sum", () => pick(lists[n].findIndex((b) => b.join() === a.join()) + 1)]]));
    pick(2);
  },

  words(box) {
    let n = 4, k = 2, x = 1;
    const fig = el('<div class="wordbars"></div>'), svg = picture(fig, "0 0 640 230", "How many words have which disorder"), says = line(), kBox = el("<div></div>");
    const draw = () => {
      kBox.replaceChildren(choice(X.range(n + 1).map((v) => [v, `$${v}$`]), k, (v) => ((k = v), bars())));
      bars();
    };
    const bars = () => {
      svg.replaceChildren();
      const c = X.coefficients(n, k), w = Math.min(60, 620 / c.length), top = Math.max(...c);
      c.forEach((m, d) => {
        const h = (150 * m) / Math.max(top, 3), mid = 320 + (d - (c.length - 1) / 2) * w;
        S("rect", { x: mid - w / 2 + 3, y: 190 - h, width: w - 6, height: h, class: x === -1 && d % 2 ? "minus" : "" }, svg);
        S("text", { x: mid, y: 176 - h }, svg).textContent = m;
        S("text", { x: mid, y: 212, class: "low" }, svg).textContent = d;
      });
      const v = c.reduce((s, m, d) => s + m * x ** d, 0), f = c.map((m, d) => (d === 0 ? `${m}` : `${m === 1 ? "" : m}x${d > 1 ? `^{${d}}` : ""}`));
      says.innerHTML = inline(`$W(x) = ${f.join(" + ")}$. For $x = ${x}$ this is $${v.toLocaleString("en").replaceAll(",", "\\,")}$.`);
    };
    const sets = el('<div class="sets"></div>');
    const add = (title, c) => { const d = el(`<div><h4>${title}</h4></div>`); d.append(c); sets.append(d); };
    add("Letters", choice([3, 4, 5, 6].map((v) => [v, `$${v}$`]), n, (v) => ((n = v), (k = Math.min(k, n)), draw())));
    add("Ones", kBox);
    add(inline("Put in for $x$"), choice([-1, 1, 2, 3].map((v) => [v, `$${v}$`]), x, (v) => ((x = v), bars())));
    box.append(sets, fig, el("<figcaption>Below each bar the disorder, above it the number of words</figcaption>"), says);
    draw();
  },

  dive(box) {
    let last = null, n = 0, total = 0, good = 0;
    const fig = el('<div class="chess"></div>'), svg = picture(fig, "0 0 640 330", "A chessboard with eight columns"), says = line(), c = 36, x0 = 176, y0 = 34;
    const go = (m) => { for (let i = 0; i < m; i++) { last = X.dive(); n++; total += last.value; good += last.value > 0; } draw(); };
    const draw = () => {
      svg.replaceChildren();
      X.range(64).forEach((i) => S("rect", { x: x0 + (i % 8) * c, y: y0 + Math.floor(i / 8) * c, width: c, height: c, class: (i + Math.floor(i / 8)) % 2 ? "dark" : "" }, svg));
      (last?.ways ?? []).forEach((w, i) => (S("text", { x: x0 + (i + 0.5) * c, y: 18 }, svg).textContent = w));
      (last?.rows ?? []).forEach((r, i) => S("circle", { cx: x0 + (i + 0.5) * c, cy: y0 + (r + 0.5) * c, r: 12 }, svg));
      says.innerHTML = inline(!last ? "No dive yet." : `${last.value ? `This dive says $${last.ways.join(" \\cdot ")} = ${last.value}$.` : `This dive is stuck in column $${last.ways.length}$, and says $0$.`} After $${n}$ ${n === 1 ? "dive" : "dives"}, of which $${good}$ came to the end, the average is **$${(total / n).toFixed(1)}$**.`);
    };
    box.append(fig, el("<figcaption>Above each column the number of free squares from which one was chosen</figcaption>"), says, buttons([["One dive", () => go(1)], ["A hundred dives", () => go(100)], ["Ten thousand", () => go(10000)], ["From the start", () => ((last = null), (n = total = good = 0), draw())]]));
    draw();
  },

  fingers(box) {
    let n = 0, hands = Array(100).fill(0);
    const fig = el('<div class="hand"></div>'), svg = picture(fig, "0 0 640 130", "Ten fingers"), says = line();
    const high = [70, 92, 100, 90, 44, 44, 90, 100, 92, 70];
    const go = (m) => { m = Math.min(m, 1000 - n); for (let i = 0; i < m; i++) hands = hands.map((c) => X.pass(c)); n += m; draw(); };
    const draw = () => {
      svg.replaceChildren();
      const c = hands[0];
      high.forEach((h, i) => { const up = i < c, t = up ? h : 22; S("rect", { x: 62 + i * 52 + (i > 4 ? 20 : 0), y: 118 - t, width: 34, height: t, rx: 15, class: up ? "up" : "" }, svg); });
      const mean = X.sum(hands.map((d) => 2 ** d - 1)) / 100;
      says.innerHTML = inline(`$${n}$ ${n === 1 ? "car has" : "cars have"} passed. ${c > 10 ? "These hands have no finger left. They" : `With $${c}$ ${c === 1 ? "finger" : "fingers"}, these hands`} say $2^{${c}} - 1 = ${2 ** c - 1}$. A hundred pairs of hands say $${mean.toFixed(1)}$ on average.`);
      more.children[0].disabled = more.children[1].disabled = more.children[2].disabled = n >= 1000;
    };
    const more = buttons([["One car", () => go(1)], ["Ten", () => go(10)], ["A hundred", () => go(100)], ["From the start", () => ((n = 0), (hands = Array(100).fill(0)), draw())]]);
    box.append(fig, says, more);
    draw();
  },

  rename(box) {
    const L = "ABC", fresh = () => X.six.map((o) => X.six.findIndex((g) => g.join() === o.join()));
    let m = fresh(), who = "ab", hand = null;
    const fig = el('<div class="fair"></div>'), svg = picture(fig, "0 0 640 348", "Six orders, six exchanges, and lines between them"), says = line(), y = (i) => 30 + i * 57;
    const draw = () => {
      svg.replaceChildren();
      const ok = X.kept(m, X.names[who]);
      m.forEach((e, i) => S("line", { x1: 190, y1: y(i), x2: 420, y2: y(e), class: ok[i] ? "" : "broken" }, svg));
      X.six.forEach((o, i) => {
        const g = S("g", { class: `order ${hand === i ? "held" : ""}` }, svg);
        S("rect", { x: 40, y: y(i) - 21, width: 150, height: 42, rx: 6 }, g);
        o.forEach((p, j) => (S("text", { x: 75 + j * 40, y: y(i) + 1 }, g).textContent = L[p]));
        g.dataset.key = i;
        press(g, `The order ${o.map((p) => L[p]).join(", ")}`, () => ((hand = i), keep(box, draw)));
        const h = S("g", { class: "order" }, svg), moved = X.range(3).filter((x) => o[x] !== x);
        S("rect", { x: 420, y: y(i) - 21, width: 180, height: 42, rx: 6 }, h);
        S("text", { x: 510, y: y(i) + 1 }, h).textContent = moved.length === 0 ? "all keep" : moved.length === 2 ? `${L[moved[0]]} ↔ ${L[moved[1]]}` : `A→${L[o[0]]}→${L[o[o[0]]]}→A`;
        h.dataset.key = `e${i}`;
        press(h, `The exchange number ${i + 1}`, () => {
          if (hand !== null) { const j = m.indexOf(i); m[j] = m[hand]; m[hand] = i; hand = null; }
          keep(box, draw);
        });
      });
      const n = ok.filter(Boolean).length;
      says.innerHTML = inline(hand !== null ? "Now press the exchange that it is to belong to." : `$${n}$ of the six lines stay lines under this renaming.`);
    };
    box.append(choice([["ab", "A and B swap names"], ["bc", "B and C swap names"], ["ac", "A and C swap names"], ["turn", "A is called B, B is called C, C is called A"]], who, (v) => ((who = v), draw())), fig, says, buttons([["By the alphabet", () => ((m = fresh()), (hand = null), draw())]]));
    draw();
  },
};
