// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, focused } from "../draw.js";
import * as X from "./math.js";

const nice = (n) => Number(n).toLocaleString("en").replaceAll(",", "\\,");
const keep = (box, draw) => {
  const old = focused(box)?.dataset?.key;
  draw();
  if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
};

export const pieces = {
  avoid(box) {
    let w = "HH";
    const strip = el('<div class="shifts"></div>'), table = el('<div class="counts"></div>'), says = line();
    const draw = () => {
      const o = X.overlaps(w), k = w.length;
      strip.replaceChildren(...X.range(5).map((i) => {
        const row = el("<div></div>"), on = i < k && o.includes(k - i);
        if (i < k) row.append(...X.range(5 + 5).map((j) => el(`<i class="${j < i || j >= i + k ? "none" : on ? "on" : ""}">${w[j - i] ?? ""}</i>`)), el(`<em>${inline(i === 0 ? "the word" : on ? `fits, overlap $${k - i}$` : "does not fit")}</em>`));
        return row;
      }));
      const a = X.without(w, 10);
      table.innerHTML = `<table><tr><th>${inline("$n$")}</th>${a.slice(1).map((_, n) => `<td>${n + 1}</td>`).join("")}</tr><tr><th>without</th>${a.slice(1).map((v) => `<td>${v}</td>`).join("")}</tr></table>`;
      says.innerHTML = inline(`One waits for ${w} on average ${o.length > 1 ? `$${[...o].reverse().map((l) => 2 ** l).join(" + ")} = ${X.weight(w)}$` : `$${X.weight(w)}$`} tosses.`);
      more.children[0].disabled = more.children[1].disabled = k >= 5;
      more.children[2].disabled = k < 2;
    };
    const more = buttons([["Add H", () => ((w += "H"), draw())], ["Add T", () => ((w += "T"), draw())], ["Take one away", () => ((w = w.slice(0, -1)), draw())]]);
    box.append(more, strip, table, says);
    draw();
  },

  bet(box) {
    const all = X.range(8).map((i) => i.toString(2).padStart(3, "0").replaceAll("0", "H").replaceAll("1", "T"));
    let a = "HHH", wins = [0, 0], last = "";
    const out = el('<div class="bet"></div>'), says = line();
    const play = (n) => { for (let i = 0; i < n; i++) { const [s, who] = X.toss(a, X.answer(a)); wins[who]++; last = s; } draw(); };
    const draw = () => {
      const b = X.answer(a), [p, q] = X.odds(a, b);
      out.innerHTML = `<div><h4>You: ${a}</h4><output>${wins[0]}</output></div><div><h4>I: ${b}</h4><output>${wins[1]}</output></div>`;
      const end = last.slice(-3), g = q / p;
      says.innerHTML = inline(last ? `The last game: ${last.length > 24 ? "…" : ""}${last.slice(-24, -3)}<b>${end}</b>. In the long run I win $${g}$ times as often as you.` : `I choose ${b}. Nobody has tossed yet.`);
    };
    box.append(choice(all.map((w) => [w, w]), a, (v) => ((a = v), (wins = [0, 0]), (last = ""), draw())), out, says, buttons([["One game", () => play(1)], ["A thousand games", () => play(1000)]]));
    draw();
  },

  fall(box) {
    let pile = [], seen = new Map();
    const fig = el('<div class="pile"></div>'), svg = picture(fig, "0 0 640 300", "A strip of four squares with dominoes"), says = line(), c = 100, h = 36, most = 7;
    const drop = (p) => { pile = X.fall(pile, p); keep(box, draw); };
    const draw = () => {
      svg.replaceChildren();
      X.range(5).forEach((i) => S("line", { x1: 120 + i * c, y1: 270, x2: 120 + i * c, y2: 284, class: "ground" }, svg));
      S("line", { x1: 120, y1: 270, x2: 520, y2: 270, class: "ground" }, svg);
      pile.forEach(([p, y]) => S("rect", { x: 123 + p * c, y: 268 - y * h, width: 2 * c - 6, height: h - 4, rx: 7, class: `p${p}` }, svg));
      const n = pile.length, o = X.orders(pile);
      if (n) (seen.get(n) ?? seen.set(n, new Set()).get(n)).add(X.look(pile));
      const all = X.quotient([1, -3, 1], most + 1)[n], k = seen.get(n)?.size ?? 0;
      says.innerHTML = inline(!n ? "Nothing has fallen yet." : `${n} ${n === 1 ? "domino" : "dominoes"}. This pile can have arisen in $${o}$ ${o === 1 ? "order" : "orders"}. You have seen $${k}$ of the $${all}$ piles with $${n}$.`);
      [...drops.children].forEach((b) => (b.disabled = n >= most));
      more.children[0].disabled = more.children[1].disabled = !n;
    };
    const drops = buttons([["Left", () => drop(0)], ["Middle", () => drop(1)], ["Right", () => drop(2)]]);
    const more = buttons([["Take the last one back", () => ((pile = pile.slice(0, -1)), draw())], ["Clear the strip", () => ((pile = []), draw())]]);
    box.append(drops, fig, says, more);
    draw();
  },

  zigzag(box) {
    let n = 1, k = 1; // the line n is finished up to k terms
    const T = X.triangle(8), fig = el('<div class="tri"></div>'), svg = picture(fig, "0 0 640 372", "A triangle of numbers made by adding"), says = line();
    const place = (r, i) => { const j = r % 2 ? i : r - i; return [320 + (j - r / 2) * 78, 30 + r * 45]; };
    const draw = () => {
      svg.replaceChildren();
      for (let r = 0; r <= n; r++) T[r].forEach((v, i) => {
        if (r === n && i >= k) return;
        const [x, y] = place(r, i), hot = r === n && i === k - 1, src = i && r === n && i === k - 1;
        if (src) { const [a, b] = place(r, i - 1), [u, w] = place(r - 1, r - i); S("line", { x1: a, y1: b, x2: x, y2: y }, svg); S("line", { x1: u, y1: w, x2: x, y2: y }, svg); }
      });
      for (let r = 0; r <= n; r++) T[r].forEach((v, i) => {
        if (r === n && i >= k) return;
        const [x, y] = place(r, i), g = S("g", { class: i === r ? "last" : r === n && i === k - 1 ? "now" : "" }, svg);
        S("rect", { x: x - 32, y: y - 17, width: 64, height: 34, rx: 6 }, g);
        S("text", { x, y: y + 1 }, g).textContent = v;
      });
      const done = k === n + 1, i = k - 1;
      says.innerHTML = inline(done ? `**$z_{${n}} = ${T[n][n]}$.** ${n === 7 ? "" : "The next line begins on this side with $0$."}` : i === 0 ? "A line begins with $0$." : `$${T[n][i - 1]} + ${T[n - 1][n - i]} = ${T[n][i]}$`);
      more.children[0].disabled = more.children[1].disabled = n === 7 && done;
    };
    const step = () => (k <= n ? k++ : n < 7 && (n++, (k = 1)));
    const more = buttons([["One step", () => (step(), draw())], ["To the end of the line", () => { do step(); while (k <= n); draw(); }], ["From the start", () => ((n = 1), (k = 1), draw())]]);
    box.append(fig, says, more);
    draw();
  },

  growth(box) {
    let key = "updown";
    const table = el('<div class="counts wide"></div>'), says = line();
    const draw = () => {
      const [, a, f, hole] = X.growing[key];
      table.innerHTML = `<table><tr><th>${inline("$n$")}</th><th>the number</th><th>from the nearest hole</th><th>quotient</th></tr>${[1, 2, 3, 4, 6, 8, 10, 12].map((n) => `<tr><td>${n}</td><td>${Number(a[n]).toLocaleString("en").replaceAll(",", " ")}</td><td>${f(n).toLocaleString("en", { minimumFractionDigits: 3, maximumFractionDigits: 3 }).replaceAll(",", " ")}</td><td>${(a[n] / f(n)).toFixed(9)}</td></tr>`).join("")}</table>`;
      says.innerHTML = inline(`The nearest hole is at $${hole}$.`);
    };
    box.append(choice(Object.entries(X.growing).map(([k, [s]]) => [k, s]), key, (v) => ((key = v), draw())), table, says);
    draw();
  },

  odd(box) {
    const n = 512, wide = 32;
    let key = "brackets";
    const fig = el('<div class="dots"></div>'), svg = picture(fig, "0 0 640 324", "512 squares, the dark ones are odd"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const a = X.parity[key][1](n);
      a.forEach((v, i) => S("rect", { x: (i % wide) * 20 + 1, y: Math.floor(i / wide) * 20 + 3, width: 18, height: 18, class: v ? "on" : "" }, svg));
      const at = a.flatMap((v, i) => (v ? [i] : []));
      says.innerHTML = inline(`$${at.length}$ of the first $${n}$ are odd. ${key === "choose" ? "Here the numbers $\\binom mk$ stand one after the other, row by row." : `The first at $n = ${at.slice(0, 8).join(", ")}, \\dots$`}`);
    };
    box.append(choice(Object.entries(X.parity).map(([k, [s]]) => [k, k === "sums" ? "Sums for $n$" : s]), key, (v) => ((key = v), draw())), fig, el("<figcaption>The first square stands for $0$, and each line has thirty-two</figcaption>".replace("$0$", inline("$0$"))), says);
    draw();
  },

  memory(box) {
    let key = "tails", m = 5;
    const row = el('<div class="terms"></div>'), says = line();
    const draw = () => {
      const a = X.guesses[key][1], g = X.shortest(a.slice(0, m)), [p, q] = X.next(a.slice(0, m), g), right = q === 1n && p === BigInt(a[m]);
      row.replaceChildren(...a.slice(0, 15).map((v, i) => el(`<span class="${i < m ? "on" : ""}">${i < m ? v.toLocaleString("en").replaceAll(",", " ") : "?"}</span>`)));
      const frac = q === 1n ? nice(p) : String(p).length + String(q).length > 14 ? `${(Number(p) / Number(q)).toFixed(2)}\\ldots` : `${p < 0n ? "-" : ""}\\tfrac{${p < 0n ? -p : p}}{${q}}`;
      says.innerHTML = inline(`The shortest rule for these $${m}$ terms uses the last $${g.r}$. It predicts $${frac}$, and ${right ? "**this is right.**" : `this is wrong. The next one is $${nice(a[m])}$.`}`);
      more.children[0].disabled = m >= 14;
      more.children[1].disabled = m <= 2;
    };
    const more = buttons([["One term more", () => (m++, draw())], ["One term less", () => (m--, draw())]]);
    box.append(choice(Object.entries(X.guesses).map(([k, [s]]) => [k, s]), key, (v) => ((key = v), (m = 5), draw())), row, says, more);
    draw();
  },
};
