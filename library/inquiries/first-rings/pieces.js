import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const text = (at, words, parent) => (S("text", at, parent).textContent = String(words).replace("-", "−"));
const lamp = (parent, x, y, r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);

export const pieces = {
  circle(box) {
    const starts = [9, 4, 17, 2, 12, 7, 20, 5];
    let n = 4, a = starts.slice(0, 4), steps = 0;
    const says = line(), art = picture(box, "0 0 600 400", "Numbers in a circle. Odd numbers stand in dark rings.");
    lamp(art, 300, 200, 150, "circle__ring");
    const nodes = starts.map((_, i) => {
      const g = S("g", { class: "circle__one" }, art);
      lamp(g, 0, 0, 38, "circle__disc");
      g.name = S("text", { y: 10, class: "circle__name" }, g);
      press(g, "", () => ((a[i] = (a[i] + 1) % 100), (steps = 0), draw()));
      return g;
    });
    const draw = () => {
      nodes.forEach((g, i) => {
        g.style.display = i < n ? "" : "none";
        if (i >= n) return;
        const w = (2 * Math.PI * i) / n;
        g.setAttribute("transform", `translate(${300 + 150 * Math.sin(w)} ${200 - 150 * Math.cos(w)})`);
        g.setAttribute("aria-label", `The number ${a[i]}. Press to raise it.`);
        g.classList.toggle("is-odd", a[i] % 2 === 1);
        g.name.textContent = a[i];
      });
      say(says, m.circleSays(a, steps));
    };
    const go = (k) => {
      for (let i = 0; i < k; i++) (a = m.step(a)), steps++;
      draw();
    };
    const fresh = () => ((a = starts.slice(0, n).map(() => Math.floor(Math.random() * 30))), (steps = 0), draw());
    const size = choice([3, 4, 5, 6, 7, 8].map((k) => [k, `$${k}$`]), n, (k) => ((n = k), (a = starts.slice(0, k)), (steps = 0), draw()));
    box.prepend(label("How many numbers?"), size, buttons([["Step", () => go(1)], ["Ten steps", () => go(10)], ["Other numbers", fresh]]), says);
    draw();
  },

  clockwork(box) {
    let hours = 12, a = 2;
    const says = line(), art = picture(box, "0 0 1000 300", "Above, the hours that go in. Below, where they arrive.");
    const draw = () => {
      art.replaceChildren();
      const out = m.timesTable(hours, a), at = (i) => 40 + (920 * i) / (hours - 1);
      out.forEach((b, r) => S("line", { x1: at(r), y1: 60, x2: at(b), y2: 240, class: b ? "clockwork__way" : "clockwork__way clockwork__way--lost" }, art));
      const got = new Set(out);
      out.forEach((b, r) => {
        for (const [y, lit] of [[45, b !== 0], [255, got.has(r)]]) {
          lamp(art, at(r), y, 25, lit ? "clockwork__on" : "clockwork__off");
          text({ x: at(r), y: y + 9, class: `clockwork__name${lit ? " clockwork__name--on" : ""}` }, r, art);
        }
      });
      say(says, m.clockSays(hours, a));
    };
    const by = slider("Multiply by", 0, 11, 1, a, (v) => ((a = v), draw())), input = by.querySelector("input");
    const of = slider("Hours", 2, 16, 1, hours, (v) => {
      hours = v;
      input.max = v - 1;
      a = +input.value;
      draw();
    });
    box.prepend(of, by, says);
    draw();
  },

  past(box) {
    let rule = m.RULES[2][0], free = [0, 0, 0];
    const row = new Map([[0, 1], [3, 1]]), says = line(), art = picture(box, "0 0 1000 185", "Above, a past. Below, the row that comes out.");
    const LO = -5, HI = 8, x = (k) => 40 + (k - LO) * 70.75, d = () => Math.max(...rule);
    const lamps = (y, act, name) =>
      Array.from({ length: HI - LO + 1 }, (_, i) => {
        const c = lamp(art, x(i + LO), y, 28, "past__lamp");
        if (act) press(c, name(i + LO), () => (act(i + LO), draw()));
        return c;
      });
    const above = lamps(50), now = lamps(140, (k) => row.set(k, row.get(k) ? 0 : 1), (k) => `Place ${k} of the row below`);
    const firsts = above.slice(-LO, -LO + 3).map((c, i) => (press(c, `Free lamp ${i + 1} of the past`, () => i < d() && ((free[i] ^= 1), draw())), c));
    const draw = () => {
      const f = free.slice(0, d()), b = m.past(rule, row, f, LO, HI);
      above.forEach((c, i) => c.classList.toggle("is-on", Boolean(b.get(i + LO))));
      now.forEach((c, i) => c.classList.toggle("is-on", Boolean(row.get(i + LO))));
      firsts.forEach((c, i) => {
        c.classList.toggle("past__lamp--free", i < d());
        c.classList.toggle("press", i < d());
        i < d() ? c.setAttribute("tabindex", 0) : c.removeAttribute("tabindex");
      });
      say(says, m.pastSays(rule, row, f));
    };
    box.prepend(label("The rule"), choice(m.RULES, rule, (r) => ((rule = r), draw())), says);
    draw();
  },

  misprint(box) {
    let k = 0, shown = 0, miss = "";
    const says = line(), art = picture(box, "0 0 1000 350", "A row of numbers, and its differences below it");
    const draw = () => {
      art.replaceChildren();
      const { c, at, by } = m.TABLES[k], row = m.cubic(c, 10);
      row[at] += by;
      const found = miss === at;
      m.differences(row, shown).forEach((r, j) =>
        r.forEach((v, i) => {
          const x = 50 + 100 * i + 50 * j, y = 50 + 70 * j;
          if (j) return text({ x, y, class: "misprint__name" }, v, art);
          const g = S("g", { class: `misprint__first${found && i === at ? " is-found" : ""}` }, art);
          S("rect", { x: x - 46, y: 2, width: 92, height: 76, rx: 5 }, g);
          text({ x, y, class: "misprint__name" }, v, g);
          press(g, `The number ${v}`, () => ((miss = i), draw()));
        }),
      );
      const words = miss === "" ? "Press the number that you hold for the misprint." : found ? `Yes. It should be $${row[at] - by}$, and the mistake is $${by}$.` : `Not $${row[miss]}$. The other numbers would not fit a polynomial of degree three.`;
      say(says, `Table $${k + 1}$ of $${m.TABLES.length}$. ${words}`);
    };
    box.prepend(
      buttons([
        ["Next row of differences", () => ((shown = Math.min(4, shown + 1)), draw())],
        ["Another table", () => ((k = (k + 1) % m.TABLES.length), (shown = 0), (miss = ""), draw())],
      ]),
      says,
    );
    draw();
  },

  words(box) {
    let sum, steps, first = "DDxx";
    const says = line(), sheet = el('<div class="words__sum"></div>');
    const draw = () => {
      sheet.replaceChildren();
      [...sum].forEach(([word, n], i) => {
        const term = el('<span class="words__term"></span>'), at = m.places(word);
        term.append(el(`<span class="words__n">${i ? "+ " : ""}${n > 1 || !word ? n : ""}</span>`));
        for (let j = 0; j < word.length; j++) {
          if (!at.includes(j)) {
            term.append(el(`<i>${word[j]}</i>`));
            continue;
          }
          const b = el('<button type="button"><i>D</i><i>x</i></button>');
          b.setAttribute("aria-label", `Exchange D and x at place ${j + 1} of ${word}`);
          b.addEventListener("click", () => ((sum = m.rewrite(sum, word, j)), steps++, draw(), (sheet.querySelector("button") ?? again.firstChild).focus()));
          term.append(b);
          j++;
        }
        sheet.append(term);
      });
      say(says, `${steps ? `After ${m.many(steps, "exchange", "exchanges")}` : "At the start"}. ${m.isSorted(sum) ? "No $D$ stands before an $x$ any more." : "There is still a $D$ before an $x$."}`);
    };
    const begin = (w) => ((first = w), (sum = new Map([[w, 1]])), (steps = 0), draw());
    const pick = choice([["DDxx", "$DDxx$"], ["xDxD", "$xDxD$"], ["xDxDxD", "$xDxDxD$"], ["DDDxxx", "$DDDxxx$"]], first, begin), again = buttons([["Begin again", () => begin(first)]]);
    box.append(label("The word"), pick, again, says, sheet);
    begin(first);
  },

  space(box) {
    let P = m.PRODUCTS[0], t = 1;
    const says = line(), art = picture(box, "0 0 1000 430", "What the first factor makes of the unit cube");
    const faces = [[0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4], [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5]];
    const middle = (c) => [0, 1].map((i) => (c[0][i] + c[7][i]) / 2);
    const scale = new Map(m.PRODUCTS.map((p) => [p, 200 / Math.max(...[-2, 2].flatMap((s) => m.corners(p, s).map((v, _, c) => Math.max(Math.abs(v[0] - middle(c)[0]) / 2, Math.abs(v[1] - middle(c)[1])))))]));
    const draw = () => {
      art.replaceChildren();
      const c = m.corners(P, t), mid = middle(c), k = scale.get(P), at = (p) => `${500 + k * (p[0] - mid[0])},${215 - k * (p[1] - mid[1])}`;
      for (const f of faces) S("polygon", { points: f.map((i) => at(c[i])).join(" "), class: "space__face" }, art);
      say(says, m.boxSays(P, t));
    };
    box.prepend(
      choice(m.PRODUCTS.map((p, i) => [p, ["First product", "Second product", "Third product"][i]]), P, (p) => ((P = p), draw())),
      slider("$t$", -2, 2, 0.05, t, (v) => ((t = v), draw())),
      says,
      label("The box that $u + tw$ makes of the unit cube"),
    );
    draw();
  },
};
