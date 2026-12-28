import { inline, el, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  world(box) {
    let step = 4, n = 693, open = false;
    const says = line(), numbers = el("<div></div>"), out = el('<div class="world__out"></div>');
    const draw = () => {
      out.replaceChildren(...m.splits(n, step).map((r) => {
        const row = el('<p class="world__row"></p>');
        row.append(...r.map((d) => el(`<span class="world__tile"><b>${d}</b><i>${open ? m.primes(d).map((p) => `<u class="${p % step === 1 ? "world__here" : "world__gone"}">${p}</u>`).join("") : ""}</i></span>`)));
        return row;
      }));
      say(says, m.worldSay(n, step));
    };
    const start = (first) => {
      const list = m.several(step, 7);
      n = first ?? list[0];
      numbers.replaceChildren(choice(list.map((v) => [v, `$${v}$`]), n, (v) => ((n = v), draw())));
      draw();
    };
    box.append(choice([[4, "$1, 5, 9, \\dots$"], [5, "$1, 6, 11, \\dots$"], [8, "$1, 9, 17, \\dots$"]], step, (v) => ((step = v), start())), numbers, choice([[false, "As they see it"], [true, "As we see it"]], open, (v) => ((open = v), draw())), says, out);
    box.append(label("Gold: prime numbers that do not exist in this world."));
    start(693);
  },

  table(box) {
    let step = 5, r = 2;
    const says = line(), pick = el('<div class="table__pick"></div>'), out = el('<div class="table__out"></div>');
    const draw = () => {
      const k = m.kinds(step);
      out.style.setProperty("--n", k.length + 1);
      out.replaceChildren(...[null, ...k].flatMap((a) => [null, ...k].map((b) => {
        const v = a === null ? b : b === null ? a : (a * b) % step;
        return el(`<span class="${a === null || b === null ? "table__head" : v === 1 ? "table__one" : ""}${a === r || b === r ? " table__line" : ""}">${v ?? "·"}</span>`);
      })));
      say(says, m.tableSay(step, r));
    };
    const start = () => {
      const k = m.kinds(step);
      if (!k.includes(r)) r = k.at(-1);
      pick.replaceChildren(label("Kind"), choice(k.map((v) => [v, `$${v}$`]), r, (v) => ((r = v), draw())));
      draw();
    };
    box.append(slider("Step", 3, 12, 1, step, (v) => ((step = v), start())), pick, says, out, label("Green: the two kinds together give something that exists."));
    start();
  },

  ruler(box) {
    let n = 12, A = new Set([0, 1]), B = new Set([0, 2]);
    const says = line(), art = picture(box, "0 0 640 250", "Two sets of numbers, and below how often each number is a sum");
    art.removeAttribute("role");
    const draw = () => {
      const old = art.contains(document.activeElement) ? document.activeElement.getAttribute("aria-label") : null;
      art.replaceChildren();
      [[A, "A", 0], [B, "B", 62]].forEach(([set, name, y]) => {
        text({ x: 16, y: y + 36, class: "ruler__name" }, name, art);
        for (let i = 0; i < n; i++) {
          const g = S("g", { class: `ruler__cell${set.has(i) ? " ruler__cell--on" : ""}` }, art);
          S("rect", { x: 40 + 50 * i, y: y + 2, width: 46, height: 50, rx: 6 }, g), text({ x: 63 + 50 * i, y: y + 36 }, i, g);
          if (i) press(g, `${i} in ${name}`, () => (set.has(i) ? set.delete(i) : set.add(i), draw())), g.setAttribute("aria-pressed", set.has(i));
        }
      });
      const c = m.sums(A, B, n);
      for (let i = 0; i < n; i++) {
        const g = S("g", { class: `ruler__sum ruler__sum--${Math.min(c[i], 2)}` }, art);
        S("rect", { x: 40 + 50 * i, y: 142, width: 46, height: 60, rx: 6 }, g), text({ x: 63 + 50 * i, y: 182 }, c[i], g), text({ x: 63 + 50 * i, y: 232, class: "ruler__under" }, i, art);
      }
      if (old) [...art.querySelectorAll("[tabindex]")].find((g) => g.getAttribute("aria-label") === old)?.focus();
      say(says, m.rulerSay(A, B, n));
    };
    box.prepend(choice([[6, "$6$ fields"], [8, "$8$ fields"], [12, "$12$ fields"]], n, (v) => ((n = v), (A = new Set([0, 1])), (B = new Set([0, 2])), draw())), says);
    box.append(label("Below: how often each number occurs as a sum. Green: once."));
    draw();
  },

  words(box) {
    let code = m.CODES[0], s = "010";
    const says = line(), out = el('<div class="words__out"></div>');
    const draw = () => {
      out.replaceChildren(...m.readings(s, code).map((r) => {
        const row = el('<p class="words__row"></p>');
        row.append(...r.map((w) => el(`<span>${w}</span>`)));
        return row;
      }));
      say(says, m.wordsSay(s, code));
    };
    const add = (c) => () => { if (s.length < 8) s += c; draw(); };
    box.append(choice(m.CODES.map((c) => [c, `$${c.join(", ")}$`]), code, (v) => ((code = v), draw())), buttons([["Write $0$", add("0")], ["Write $1$", add("1")], ["Take one away", () => ((s = s.slice(0, -1)), draw())], ["Empty", () => ((s = ""), draw())]]), says, out, label("A message here has at most $8$ signs."));
    draw();
  },

  lattice(box) {
    let l = m.LATTICES[0];
    const says = line(), art = picture(box, "0 0 800 560", "The grid of all numbers a + bs, and in it a collection with one of its cells"), q = 50, at = ([a, b]) => [400 + q * a, 280 - q * Math.sqrt(5) * b];
    const draw = () => {
      art.replaceChildren();
      const [v, w] = m.short(l.basis), c = [[0, 0], v, [v[0] + w[0], v[1] + w[1]], w];
      S("polygon", { points: c.map((p) => at(p).map((a) => a.toFixed(1)).join(",")).join(" "), class: `lattice__cell${m.right(l.basis) ? "" : " lattice__cell--wrong"}` }, art);
      for (const p of m.points(m.LATTICES[0].basis, 7, 2)) S("circle", { cx: at(p)[0], cy: at(p)[1], r: 5, class: "lattice__dot" }, art);
      for (const p of m.points(l.basis, 7, 2)) S("circle", { cx: at(p)[0], cy: at(p)[1], r: 11, class: "lattice__dot lattice__dot--on" }, art);
      S("circle", { cx: 400, cy: 280, r: 17, class: "lattice__zero" }, art);
      say(says, m.latticeSay(l));
    };
    box.prepend(label("The multiples of"), choice(m.LATTICES.map((v) => [v, v.name]), l, (v) => ((l = v), draw())), says);
    box.append(label("Ringed: the number $0$. To the right goes $1$, upwards $s = \\sqrt{-5}$."));
    draw();
  },

  cubes(box) {
    let k = 2;
    const says = line(), art = picture(box, "0 0 600 305", "The values of k from 1 to 50");
    art.removeAttribute("role");
    const cells = Array.from({ length: 50 }, (_, i) => {
      const g = S("g", {}, art), x = 60 * (i % 10), y = 61 * Math.floor(i / 10);
      S("rect", { x: x + 3, y: y + 3, width: 54, height: 55, rx: 6 }, g), text({ x: x + 30, y: y + 39 }, i + 1, g);
      press(g, `k = ${i + 1}`, () => ((k = i + 1), draw()));
      return g;
    });
    const draw = () => {
      cells.forEach((g, i) => g.setAttribute("class", `press cubes__cell cubes__cell--${m.state(i + 1)}${i + 1 === k ? " cubes__cell--at" : ""}`));
      say(says, m.cubesSay(k));
    };
    box.prepend(says);
    box.append(label("Green: both find the same. Gold: the search finds more. Grey: both find nothing. The search goes up to $y = 2000$."));
    draw();
  },

  row(box) {
    let q = 41;
    const says = line(), art = picture(box, "0 0 700 330", "The numbers n squared plus n plus q, for n from 0 to 49");
    const draw = () => {
      art.replaceChildren();
      for (let n = 0; n < 50; n++) {
        const x = 70 * (n % 10), y = 66 * Math.floor(n / 10), v = m.euler(n, q);
        const g = S("g", { class: `row__cell${m.prime(v) ? " row__cell--prime" : ""}${n <= q - 2 ? " row__cell--in" : ""}` }, art);
        S("rect", { x: x + 5, y: y + 5, width: 60, height: 56, rx: 6 }, g), text({ x: x + 35, y: y + 41 }, v, g);
      }
      say(says, m.rowSay(q));
    };
    box.prepend(slider("$q$", 2, 50, 1, q, (v) => ((q = v), draw())), says);
    box.append(label("Row by row: $n = 0, 1, 2, \\dots, 49$. Framed: the fields up to $n = q - 2$."));
    draw();
  },
};
