import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
const any = (n) => Math.floor(Math.random() * n);

export const pieces = {
  hidden(box) {
    let k = 0, x = 10, asked = [];
    const says = line(), list = el('<ul class="hidden__list"></ul>');
    const draw = () => list.replaceChildren(...asked.map(([a, v]) => el(`<li>${inline(`$f(${a}) = ${v}$`)}</li>`)));
    const ask = () => {
      const v = m.value(m.HIDDEN[k], x);
      asked = [...asked.filter(([a]) => a !== x), [x, v]].slice(-6);
      say(says, `The value at $${x}$ is $${v}$.`), draw();
    };
    const fresh = () => ((k = (k + 1) % m.HIDDEN.length), (asked = []), draw(), say(says, "A new polynomial has been written down. Ask."));
    const row = buttons([[`Ask at $${x}$`, ask]]);
    box.append(
      slider("Number", 0, 60, 1, x, (v) => ((x = v), (row.firstChild.innerHTML = inline(`Ask at $${x}$`)))),
      row,
      buttons([["Show the polynomial", () => say(says, `It is $${m.show(m.HIDDEN[k])}$.`)], ["Another one", fresh]]), says, list,
    );
    say(says, "A polynomial has been written down. Ask.");
  },

  long(box) {
    const c = [3, 2, 5];
    let width = 2;
    const says = line(), out = el('<div class="long__out"></div>');
    const draw = () => {
      const l = m.long(c, width), row = (cells, cls) => `<p class="long__row ${cls}">${cells.map((t, k) => `<span${+l.pieces[k] === l.square[k] ? "" : ' class="long__bad"'}>${t}</span>`).reverse().join("")}</p>`;
      out.innerHTML = `<p>${inline(`$f = ${m.show(c)}$`)}</p><p>${inline(`$${l.number}^2$, cut into pieces:`)}</p>${row(l.pieces.slice(0, 5), "long__cut")}<p>${inline("The coefficients of $f^2$:")}</p>${row(l.square, "")}`;
      say(says, m.longSays(c, width));
    };
    box.append(...["$X^2$", "$X$", "$1$"].map((t, i) => slider(t, 0, 9, 1, c[2 - i], (v) => ((c[2 - i] = v), draw()))), label("Digits in each place"), choice([1, 2, 3].map((w) => [w, `$${w}$`]), width, (w) => ((width = w), draw())), says, out);
    draw();
  },

  decimals(box) {
    let f = m.FRACTIONS[2];
    const says = line(), out = el('<p class="decimals__out"></p>'), n = 40;
    const draw = () => {
      const p = m.pieces(f, n);
      out.replaceChildren(el("<span>0.</span>"), ...p.map((x, i) => el(`<span${x === f.rule(i) ? "" : ' class="decimals__bad"'}>${String(x).padStart(f.width, "0")}</span>`)), el("<span>…</span>"));
      out.classList.toggle("decimals__out--long", f.b === 9801);
      if (f.b === 9801) out.replaceChildren(el("<span>0.</span>"), ...m.pieces(f, 105).map((x, i) => el(`<span${x === f.rule(i) ? "" : ' class="decimals__bad"'}>${String(x).padStart(2, "0")}</span>`)), el("<span>…</span>"));
      say(says, m.breakSays(f, 120));
    };
    box.append(choice(m.FRACTIONS.map((v) => [v, `$1/${v.b}$`]), f, (v) => ((f = v), draw())), says, out);
    draw();
  },

  books(box) {
    let second = m.exchange(m.FIRST, 13), shown = false, last;
    const says = line(), rows = el('<div class="books__rows"></div>'), art = picture(box, "0 0 680 330", "The places from 0 to 100");
    art.removeAttribute("role");
    const cells = Array.from({ length: m.CLOCK }, (_, a) => {
      const g = S("g", {}, art), x = 40 * (a % 17), y = 55 * Math.floor(a / 17);
      S("rect", { x: x + 2, y: y + 2, width: 36, height: 50, rx: 5 }, g);
      text({ x: x + 20, y: y + 34 }, a, g);
      press(g, `Ask at ${a}`, () => ((last = a), draw()));
      return g;
    });
    const draw = () => {
      const blind = new Set(m.blind(m.FIRST, second));
      rows.innerHTML = [m.FIRST, second].map((s) => `<p>${[...s].map((c, i) => `<span${second[i] === m.FIRST[i] ? "" : ' class="books__other"'}>${c === " " ? "&nbsp;" : c}</span>`).join("")}</p>`).join("");
      cells.forEach((g, a) => g.setAttribute("class", `press books__cell${shown && blind.has(a) ? " books__cell--blind" : ""}${a === last ? " books__cell--last" : ""}`));
      const u = last === undefined ? 0 : m.finger(m.FIRST, last), v = last === undefined ? 0 : m.finger(second, last);
      say(says, last === undefined ? "Press a number to ask there." : `At $${last}$ the first line gives $${u}$ and the second $${v}$. ${u !== v ? "So the lines are different." : "Nothing is noticed here."}`);
    };
    const set = (s) => ((second = s), (shown = false), (last = undefined), draw());
    box.prepend(
      rows,
      buttons([["Change a letter", () => set(m.change(second, any(24), any(26)))], ["Exchange two neighbours", () => set(m.exchange(second, any(23)))], ["Make them equal", () => set(m.FIRST)], ["Show the blind places", () => ((shown = true), draw())]]),
      says,
    );
    draw();
  },

  remains(box) {
    let k = 3, n = 5;
    const says = line(), art = picture(box, "0 0 700 330", "How often each remainder occurs");
    const draw = () => {
      art.replaceChildren();
      const c = m.remains(k, n), w = 700 / n, most = Math.max(...c);
      c.forEach((v, r) => {
        const h = (220 * v) / most;
        S("rect", { x: r * w + 12, y: 270 - h, width: w - 24, height: h, rx: 4, class: v === most && c.some((u) => u < most) ? "remains__bar remains__bar--most" : "remains__bar" }, art);
        text({ x: (r + 0.5) * w, y: 262 - h, class: "remains__count" }, v, art);
        text({ x: (r + 0.5) * w, y: 312, class: "remains__name" }, r, art);
      });
      say(says, m.remainsSays(k, n));
    };
    box.prepend(slider("Dice", 1, 6, 1, k, (v) => ((k = v), draw())), label("Hours of the clock"), choice([4, 5, 6, 7].map((v) => [v, `$${v}$`]), n, (v) => ((n = v), draw())), says);
    box.append(label("Below: the remainder of the sum. Above each bar: the number of throws."));
    draw();
  },

  round(box) {
    let k = -16, s = 4;
    const says = line(), path = el('<p class="round__way"></p>'), art = picture(box, "0 0 800 300", "The steps as arcs over the line"), X = (v) => 400 + 120 * v;
    const draw = () => {
      art.replaceChildren();
      S("line", { x1: 10, x2: 790, y1: 200, y2: 200, class: "round__line" }, art);
      for (let i = -3; i <= 3; i++) S("line", { x1: X(i), x2: X(i), y1: 192, y2: 208, class: "round__line" }, art), text({ x: X(i), y: 290, class: "round__name" }, String(i).replace("-", "−"), art);
      const { way, back } = m.way(k, s), at = way.map(([a, b]) => Number(a) / Number(b)), stops = back < 0 ? at : [...at, at[back]], seen = stops.findIndex((v) => !(Math.abs(v) < 3.3));
      const inside = seen < 0 ? stops : stops.slice(0, seen);
      inside.slice(1).forEach((v, i) => {
        const a = X(inside[i]), b = X(v), h = Math.min(170, 30 + Math.abs(a - b) * 0.45);
        S("path", { d: a === b ? `M${a} 200c-40 -70 40 -70 0 0` : `M${a} 200Q${(a + b) / 2} ${200 - (b > a ? h : -h * 0.5)} ${b} 200`, class: `round__arc${back >= 0 && i >= back ? " round__arc--circle" : ""}` }, art);
      });
      inside.forEach((v, i) => S("circle", { cx: X(v), cy: 200, r: i ? 9 : 14, class: i ? "round__dot" : "round__dot round__dot--first" }, art));
      path.innerHTML = [...way.slice(0, back < 0 ? 4 : 7), ...(back < 0 ? [] : [way[back]])].map((v) => inline(`$${m.frac(v)}$`)).join("<span>→</span>") + (back < 0 ? "<span>→ …</span>" : "");
      say(says, `The rule is $${m.rule(k)}$. ${m.waySays(k, s)}`);
    };
    const rule = slider("Rule", -40, 4, 1, k, (v) => ((k = v), draw())), first = slider("Beginning", -10, 10, 1, s, (v) => ((s = v), draw()));
    box.prepend(rule, first, says, path);
    box.append(label("The first number is the large point. The rules go in steps of a sixteenth, the beginnings in quarters."));
    draw();
  },

  order(box) {
    let c = -1, b = 0;
    const says = line(), art = picture(box, "0 0 800 440", "The curves of the two polynomials, one put into the other in both orders");
    const draw = () => {
      art.replaceChildren();
      S("line", { x1: 0, x2: 800, y1: 220, y2: 220, class: "order__axis" }, art), S("line", { x1: 400, x2: 400, y1: 0, y2: 440, class: "order__axis" }, art);
      m.compose(c, b).forEach((f, i) => {
        let d = "", on = false;
        for (let j = 0; j <= 800; j += 2) {
          const y = 220 - 62 * f((j - 400) / 170);
          d += y > -300 && y < 740 ? `${on ? "L" : "M"}${j} ${y.toFixed(1)}` : "";
          on = y > -300 && y < 740;
        }
        S("path", { d, class: `order__curve order__curve--${i}` }, art);
      });
      say(says, `$c = ${c}$ and $b = ${b}$. ${m.orderSays(c, b)}`);
    };
    box.prepend(slider("$c$", -3, 1, 0.5, c, (v) => ((c = v), draw())), slider("$b$", -4, 1, 0.5, b, (v) => ((b = v), draw())), says);
    draw();
  },

  lines(box) {
    let set = new Set([0, 1, 2, 3, 4]);
    const says = line(), art = picture(box, "0 0 500 500", "The plane over the clock with five hours"), dirs = picture(box, "0 0 780 120", "The six directions, and which of them have a whole line");
    art.removeAttribute("role");
    const spots = Array.from({ length: 25 }, (_, i) => {
      const c = S("circle", { cx: 50 + 100 * (i % 5), cy: 450 - 100 * Math.floor(i / 5), r: 32 }, art);
      press(c, `Point ${i % 5}, ${Math.floor(i / 5)}`, () => (set.has(i) ? set.delete(i) : set.add(i), draw()));
      return c;
    });
    const draw = () => {
      const f = m.full(set);
      spots.forEach((c, i) => (c.setAttribute("class", `press lines__spot${set.has(i) ? " lines__spot--on" : ""}`), c.setAttribute("aria-pressed", set.has(i))));
      dirs.replaceChildren();
      m.DIRECTIONS.forEach((d, j) => {
        const l = m.lines(d)[0];
        for (let i = 0; i < 25; i++) S("circle", { cx: 130 * j + 25 + 20 * (i % 5), cy: 100 - 20 * Math.floor(i / 5), r: 8, class: l.includes(i) ? (f[j] ? "lines__small lines__small--done" : "lines__small lines__small--line") : "lines__small" }, dirs);
      });
      say(says, m.linesSays(set));
    };
    box.prepend(buttons([["All points", () => ((set = new Set(Array(25).keys())), draw())], ["No points", () => ((set = new Set()), draw())], ["A smallest solution", () => ((set = new Set(m.SEVENTEEN)), draw())]]), says);
    box.append(label("Below: one line for each of the six directions. It turns gold as soon as some whole line of this direction has been chosen."));
    draw();
  },

  cards(box) {
    let set = new Set([0, 1]);
    const says = line(), art = picture(box, "0 0 640 640", "The 81 cards in a square of nine by nine fields");
    art.removeAttribute("role");
    const spots = Array.from({ length: 81 }, (_, i) => {
      const [a, b, c, d] = m.card(i), g = S("rect", { x: 215 * b + 70 * d + 3, y: 215 * a + 70 * c + 3, width: 64, height: 64, rx: 9 }, art);
      press(g, `Card ${a}${b}${c}${d}`, () => {
        if (set.has(i)) set.delete(i);
        else if (m.closed(set).has(i)) return;
        else set.add(i);
        draw();
      });
      return g;
    });
    const draw = () => {
      const shut = m.closed(set);
      spots.forEach((g, i) => {
        const on = set.has(i), no = shut.has(i);
        g.setAttribute("class", `press cards__card${on ? " cards__card--on" : no ? " cards__card--shut" : ""}`);
        g.setAttribute("aria-pressed", on), g.setAttribute("aria-disabled", no), g.setAttribute("tabindex", no && focused(g) !== g ? -1 : 0);
      });
      say(says, m.cardsSays(set));
    };
    box.prepend(buttons([["Begin again", () => ((set = new Set()), draw())], ["Show twenty", () => ((set = new Set(m.TWENTY)), draw())]]), says);
    box.append(label("Each field is a card. The large square gives its first two properties, the place in it the other two. Pale fields would complete a set."));
    draw();
  },
};
