import { inline, el, S, picture, line, buttons, choice, slider } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  oracle(box) {
    let who = 0;
    const asked = m.WITNESSES.map(() => new Map()), says = line(), list = el('<div class="oracle__list"></div>');
    const columns = m.WITNESSES.map((w) => {
      const c = el(`<div><b>${w.name}</b><ul></ul></div>`);
      list.append(c);
      return c.lastChild;
    });
    const draw = () => columns.forEach((c, k) => c.replaceChildren(...[...asked[k]].map(([i, v]) => el(`<li>${inline(`${m.ASK[i].name} $${m.told(v)}$`)}</li>`))));
    const ask = (i) => {
      const v = m.WITNESSES[who].answer(i);
      asked[who].set(i, v);
      say(says, `The ${m.WITNESSES[who].name.toLowerCase()} witness says: ${m.ASK[i].name} has the value $${m.told(v).replace("= ", "").replace("\\approx", "\\approx ")}$.`);
      draw();
    };
    const judge = () => {
      const n = asked[who].size;
      if (n < 3) return say(says, "Ask this witness at least three questions first.");
      say(says, who === m.HONEST ? "Nothing speaks against this witness. All answers are the values at one place." : "Two of the possible answers of this witness do not fit together. Find them.");
    };
    box.append(
      label("Whom do you ask?"), choice(m.WITNESSES.map((w, i) => [i, w.name]), who, (v) => (who = v)),
      label("What is the value of"), buttons(m.ASK.map((a, i) => [a.name, () => ask(i)])),
      buttons([["This one is honest", judge]]), says, list,
    );
    say(says, "Choose a witness and ask.");
  },

  fewer(box) {
    let L = m.LINES[0], t = 1.6;
    const says = line(), art = picture(box, "0 0 800 460", "The curve on which the two allowed functions put the places of the line"), at = ([u, v]) => [260 + 110 * u, 230 - 62 * v];
    const draw = () => {
      art.replaceChildren();
      S("line", { x1: 0, x2: 800, y1: 230, y2: 230, class: "fewer__axis" }, art), S("line", { x1: 260, x2: 260, y1: 0, y2: 460, class: "fewer__axis" }, art);
      if (L === m.LINES[2]) S("polyline", { points: Array.from({ length: 41 }, (_, i) => at([-i / 20, (i / 20) ** 2])).join(" "), class: "fewer__ghost" }, art);
      S("polyline", { points: Array.from({ length: 161 }, (_, i) => at(L.at((i - 80) / 40))).join(" "), class: "fewer__curve" }, art);
      const [cx, cy] = at(L.at(t));
      S("circle", { cx, cy, r: 13, class: "fewer__dot" }, art);
      const [u, v] = L.at(t);
      say(says, `$t = ${m.tidy(t)}$ gives $(${m.tidy(u)}, ${m.tidy(v)})$. ${L.says(t)}`);
    };
    box.prepend(label("The allowed functions are calculated from"), choice(m.LINES.map((l) => [l, l.name]), L, (l) => ((L = l), draw())), slider("$t$", -2, 2, 0.1, t, (v) => ((t = Math.round(v * 10) / 10), draw())), says);
    draw();
  },

  remainders(box) {
    const r = [3, 5, 2], says = line(), art = picture(box, "0 0 1000 130", "The numbers from 0 to 1000, and the one with these values");
    const draw = () => {
      art.replaceChildren();
      const n = m.number(...r), x = 30 + (940 * n) / 1000;
      S("line", { x1: 30, x2: 970, y1: 60, y2: 60, class: "remainders__line" }, art);
      for (const k of [0, 250, 500, 750, 1000]) text({ x: 30 + 0.94 * k, y: 118, class: "remainders__name", "text-anchor": k ? (k === 1000 ? "end" : "middle") : "start" }, k, art);
      S("circle", { cx: x, cy: 60, r: 17, class: "remainders__dot" }, art);
      say(says, `The number is $${n}$.`);
    };
    box.prepend(...[7, 11, 13].map((p, i) => slider(`At $${p}$`, 0, p - 1, 1, r[i], (v) => ((r[i] = v), draw()))), says);
    draw();
  },

  map(box) {
    let c = m.CURVES[0];
    const says = line(), art = picture(box, "0 0 800 640", "Columns of places over the primes from 2 to 19, with the zeros of the polynomial");
    const draw = () => {
      art.replaceChildren();
      m.PRIMES.forEach((p, i) => {
        const x = 60 + 97 * i, z = new Set(m.zeros(c.c, p));
        for (let a = 0; a < p; a++) S("circle", { cx: x, cy: 575 - 30 * a, r: z.has(a) ? 13 : 7, class: z.has(a) ? "map__zero" : "map__place" }, art);
        text({ x, y: 626, class: "map__name" }, p, art);
      });
      say(says, m.mapSays(c));
    };
    box.prepend(choice(m.CURVES.map((v) => [v, v.name]), c, (v) => ((c = v), draw())), says);
    box.append(label("Below: the primes. In each column $x = 0$ is the lowest place."));
    draw();
  },

  finite(box) {
    let f = m.MAPS[0], p = 3;
    const says = line(), art = picture(box, "0 0 500 500", "The points of a plane over a clock, and how often each is reached");
    const draw = () => {
      art.replaceChildren();
      const w = 500 / p;
      m.hits(f, p).forEach((k, i) => {
        const x = (i % p) * w, y = 500 - (Math.floor(i / p) + 1) * w;
        S("rect", { x: x + 3, y: y + 3, width: w - 6, height: w - 6, rx: 6, class: `finite__spot finite__spot--${Math.min(k, 2)}` }, art);
        text({ x: x + w / 2, y: y + w / 2 + 11, class: `finite__name${k > 1 ? " finite__name--on" : ""}` }, k, art);
      });
      say(says, m.hitsSay(f, p));
    };
    box.prepend(label("The map sends $(x, y)$ to"), choice(m.MAPS.map((v) => [v, v.name]), f, (v) => ((f = v), draw())), label("Hours of the clock"), choice([2, 3, 5, 7].map((v) => [v, `$${v}$`]), p, (v) => ((p = v), draw())), says);
    box.append(label("In each field: how often this point is reached."));
    draw();
  },

  swap(box) {
    let f = m.SWAPS[0], p = 5;
    const says = line(), art = picture(box, "0 0 500 500", "The points of a plane over a clock, joined in pairs, and the fixed ones");
    const draw = () => {
      art.replaceChildren();
      const w = 500 / p, at = (x, y) => [(x + 0.5) * w, 500 - (y + 0.5) * w];
      for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) {
        const [u, v] = m.apply(f, p, x, y), [a, b] = at(x, y), [c, d] = at(u, v), still = u === x && v === y;
        if (x + p * y < u + p * v) S("path", { d: `M${a} ${b}Q${(a + c) / 2 + (b - d) * 0.16} ${(b + d) / 2 + (c - a) * 0.16} ${c} ${d}`, class: "swap__pair" }, art);
        S("circle", { cx: a, cy: b, r: still ? 17 : 8, class: still ? "swap__still" : "swap__point" }, art);
      }
      say(says, m.swapSays(f, p));
    };
    box.prepend(label("The map sends $(x, y)$ to"), choice(m.SWAPS.map((v) => [v, v.name]), f, (v) => ((f = v), draw())), slider("Hours", 2, 9, 1, p, (v) => ((p = v), draw())), says);
    draw();
  },
};
