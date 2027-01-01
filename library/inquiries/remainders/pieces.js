// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
/** The places of the clock m, from the top on. */
const ring = (m, r, c = 250) => Array.from({ length: m }, (_, i) => [c + r * Math.sin((2 * Math.PI * i) / m), c - r * Math.cos((2 * Math.PI * i) / m)]);

export const pieces = {
  hunt(box) {
    let k = 11, x = 3, begun = false, hits = [], near = [], seen = X.least(k) - 1, going = 0;
    const says = line(), far = line();
    const show = () => say(says, X.huntWords(k, x));
    const tell = () => say(far, begun ? X.closeWords(seen, hits, near) : "The machine has not begun.");
    const clear = () => (going++, (begun = false), (hits = []), (near = []), (seen = X.least(k) - 1), tell());
    const move = (d) => () => {
      if (Math.abs(x + d) > X.LIMIT) return say(says, "By hand one can go from $-100\\,000$ to $100\\,000$ here.");
      x += d;
      show();
    };
    const run = async (to) => {
      if (to < seen) clear();
      const me = ++going;
      begun = true;
      while (seen < to) {
        const end = Math.min(to, seen + Math.max(10, Math.ceil(seen / 12))), c = X.close(k, seen + 1, end);
        hits.push(...c.hits);
        near.push(...c.near);
        seen = end;
        tell();
        await new Promise((r) => setTimeout(r, 60));
        if (me !== going || !box.isConnected) return;
      }
    };
    const which = choice([[17, "$x^3 + 17$"], [11, "$x^3 + 11$"]], k, (v) => {
      k = v;
      clear();
      show();
    });
    box.append(which, says, buttons([["$x - 10$", move(-10)], ["$x - 1$", move(-1)], ["$x + 1$", move(1)], ["$x + 10$", move(10)]]), far, buttons([["Let it go to $1000$", () => run(1000)], ["Let it go to $100\\,000$", () => run(100000)]]));
    show();
    tell();
  },

  clocks(box) {
    let n = 2, s = 2, m = 5;
    const svg = picture(box, "0 0 500 500", "The places of a clock"), says = line(), side = el('<div class="side"></div>');
    const draw = () => {
      svg.replaceChildren();
      S("circle", { cx: 250, cy: 250, r: 200, class: "ring" }, svg);
      const set = X.sums(n, s, m), r = 2028 % m;
      ring(m, 200).forEach(([x, y], i) => {
        const g = group(svg, { class: `place${set.has(i) ? " place--on" : ""}${i === r ? " place--goal" : ""}` });
        S("circle", { cx: x, cy: y, r: m > 20 ? 14 : 20 }, g);
        S("text", { x, y: y + (m > 20 ? 5 : 7), class: m > 20 ? "small" : "" }, g).textContent = i;
      });
      S("text", { x: 250, y: 262, class: "middle" }, svg).textContent = `clock ${m}`;
      say(says, X.clockWords(n, s, m));
    };
    const parts = slider("How many of them", 1, 12, 1, s, (v) => ((s = v), draw()));
    const size = slider("Clock", 2, 32, 1, m, (v) => ((m = v), draw()));
    side.append(choice([2, 3, 4, 5, 6].map((e) => [e, X.names[e][1]]), n, (v) => ((n = v), draw())), parts, size, says);
    box.append(side);
    draw();
  },

  book(box) {
    let d = [...X.good], pick = -1;
    const row = el('<div class="digits"></div>'), says = line();
    const cells = d.map((_, i) => {
      const b = el('<button type="button"></button>');
      b.addEventListener("click", () => ((pick = pick === i ? -1 : i), draw()));
      row.append(b);
      return b;
    });
    const act = (f) => () => {
      if (pick < 0) return says.replaceChildren("First press one of the digits.");
      const word = f();
      draw();
      if (typeof word === "string") says.replaceChildren(word);
    };
    const draw = () => {
      cells.forEach((b, i) => {
        b.innerHTML = `<b>${X.digit(d[i])}</b><small>× ${10 - i}</small>`;
        b.setAttribute("aria-label", `Digit ${X.digit(d[i])}, factor ${10 - i}`);
        b.setAttribute("aria-pressed", i === pick);
        b.classList.toggle("spoilt", d[i] !== X.good[i]);
      });
      say(says, X.bookWords(d));
    };
    box.append(row, buttons([
      ["One more", act(() => (d[pick] = (d[pick] + 1) % (pick === 9 ? 11 : 10)))],
      ["Exchange with the next", act(() => {
        const j = pick < 9 ? pick + 1 : pick - 1;
        if (d[9] === 10 && (pick === 9 || j === 9)) return "X may stand only at the end, so everybody would notice this exchange.";
        [d[pick], d[j]] = [d[j], d[pick]];
        pick = j;
      })],
      ["Begin again", () => ((d = [...X.good]), (pick = -1), draw())],
    ]), says);
    draw();
  },

  climb(box) {
    const from = { 5: [0, 11], 7: [0, 11], 13: [1, 12] };
    let p = 7, e, y, x, a;
    const says = line(), list = el('<div class="steps"></div>'), row = el('<div class="tries"></div>'), after = line();
    const load = (q) => {
      p = q;
      [x, a] = from[p];
      e = 1;
      y = X.start(a, p);
      list.replaceChildren(el(`<p>${inline(`Clock $${p}$: $y = ${y}$`)}</p>`));
      draw();
    };
    const draw = () => {
      const all = X.step(a, p, e, y), q = p ** e;
      row.replaceChildren();
      const full = p ** (e + 2) > 3e7;
      say(says, full ? "That is far enough. One can go on like this for ever." : `On the clock $${q}$ we have $${y}^2 = ${a}$. Which of these does it on the clock $${q * p}$?`);
      after.textContent = "";
      if (!full)
        row.append(...all.map((c) => {
          const b = el(`<button type="button">${c.y}</button>`);
          b.addEventListener("click", () => {
            if (c.rest) {
              b.classList.add("no");
              return say(after, X.stepWords(a, p, e, c));
            }
            e++;
            y = c.y;
            list.append(el(`<p>${inline(`Clock $${p ** e}$: $y = ${y}$`)}</p>`));
            draw();
            row.querySelector("button")?.focus();
          });
          return b;
        }));
    };
    const which = choice([[5, "$5$"], [7, "$7$"], [13, "$13$"]], p, load);
    box.append(el(`<p class="says">${inline("We keep $x$ and look for $y$ with $y^2 = x^3 + 11$: $x = 0$ for the primes $5$ and $7$, and $x = 1$ for $13$.")}</p>`), which, says, row, after, list);
    load(p);
  },

  count(box) {
    let p = 7, k = 4, shown = false;
    const svg = picture(box, "0 0 500 500", "All pairs on the clock"), side = el('<div class="side"></div>'), says = line();
    const kinds = el('<div class="ks"></div>');
    const draw = () => {
      svg.replaceChildren();
      const u = 460 / p, on = new Set(X.points(p, k).map(String));
      for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) S("circle", { cx: 20 + u * (x + 0.5), cy: 480 - u * (y + 0.5), r: Math.min(u * 0.36, 16), class: shown && on.has(`${x},${y}`) ? "pt pt--on" : "pt" }, svg);
      say(says, shown ? X.countWords(on.size) : `$${p * p}$ pairs. How many satisfy $y^2 = x^3 + ${k}$ on the clock $${p}$?`);
      [...kinds.children].forEach((b, i) => b.setAttribute("aria-pressed", i === k));
    };
    const load = () => {
      kinds.replaceChildren(...Array.from({ length: p }, (_, i) => {
        const b = el(`<button type="button" aria-label="k = ${i}">${i}</button>`);
        b.addEventListener("click", () => ((k = i), (shown = false), draw()));
        return b;
      }));
      draw();
    };
    side.append(choice([5, 7, 11, 13, 17, 19].map((q) => [q, `$${q}$`]), p, (q) => ((p = q), (k = Math.min(k, q - 1)), (shown = false), load())), el(`<p class="label">${inline("$k$")}</p>`), kinds, buttons([["Count", () => ((shown = true), draw())]]), says);
    box.append(side);
    load();
  },

  divisors(box) {
    let a = 1, n = 0, seen = new Set();
    const ps = X.primes(100), says = line(), grid = el('<div class="lights"></div>');
    const cells = ps.map((p) => {
      const c = el(`<span>${p}</span>`);
      grid.append(c);
      return c;
    });
    const draw = () => cells.forEach((c, i) => c.classList.toggle("on", seen.has(ps[i])));
    const go = (times) => () => {
      if (n + times > X.LIMIT) return say(says, "We stop at $100\\,000$ here.");
      let f, v;
      for (let i = 0; i < times; i++) {
        n++;
        v = n * n + a;
        f = X.factors(v);
        f.forEach((p) => seen.add(p));
      }
      say(says, `$${n}^2 + ${a} = ${v}${f.length > 1 ? ` = ${f.join(" \\cdot ")}` : ""}$${f.length > 1 ? "" : ", a prime"}.`);
      draw();
    };
    const load = (v) => {
      (a = v), (n = 0), (seen = new Set());
      say(says, `The primes up to $100$. Those that divide some $y^2 + ${a}$ light up.`);
      draw();
    };
    box.append(choice([[1, "$y^2 + 1$"], [2, "$y^2 + 2$"], [16, "$y^2 + 16$"]], a, load), says, buttons([["Next number", go(1)], ["Ten more", go(10)], ["A hundred more", go(100)]]), grid);
    load(a);
  },

  plane(box) {
    let P = [];
    const n = 6, u = 80, svg = picture(box, "0 0 500 500", "A board of six by six crossings"), side = el('<div class="side"></div>'), says = line();
    svg.removeAttribute("role");
    const at = (i) => 50 + u * i, lines = group(svg), over = group(svg, { class: "over" }), spots = group(svg);
    for (let i = 0; i < n; i++) S("path", { d: `M${at(i)} 50V450M50 ${at(i)}H450`, class: "grid" }, lines);
    const dots = [];
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
      const g = group(spots);
      S("circle", { cx: at(x), cy: at(y), r: 38, class: "far" }, g);
      const c = S("circle", { cx: at(x), cy: at(y), r: 6, class: "spot" }, g), t = S("text", { x: at(x), y: at(y) + 7 }, g);
      press(g, `Crossing ${x + 1}, ${n - y}`, () => {
        if (X.three(P)) return;
        P.push([x, y]);
        draw();
      });
      dots.push({ g, c, t, x, y });
    }
    const draw = () => {
      over.replaceChildren();
      const hit = X.three(P);
      for (const d of dots) {
        const m = P.filter(([x, y]) => x === d.x && y === d.y).length;
        d.c.setAttribute("r", m ? 19 : 6);
        d.c.setAttribute("class", m ? "spot spot--on" : "spot");
        d.t.textContent = m > 1 ? m : "";
        d.g.setAttribute("aria-label", `Crossing ${d.x + 1}, ${n - d.y}${m ? `, ${m} here` : ""}`);
      }
      if (hit) {
        const T = hit.map((i) => P[i]), c = [0, 1].map((j) => at((T[0][j] + T[1][j] + T[2][j]) / 3));
        S("polygon", { points: T.map(([x, y]) => `${at(x)},${at(y)}`).join(" "), class: "tri" }, over);
        S("circle", { cx: c[0], cy: c[1], r: 27, class: "centre" }, over);
      }
      say(says, `${X.planeWords(P)}${hit ? " Take one back to go on." : ""}`);
    };
    side.append(says, buttons([["Take back", () => (P.pop(), draw())], ["Empty the board", () => ((P = []), draw())]]));
    box.append(side);
    draw();
  },

  tally(box) {
    const all = Array.from({ length: 9 }, (_, i) => [i % 3, 2 - Math.floor(i / 3)]), first = [2, 0, 1, 0, 2, 0, 2, 0, 2];
    let m = [...first];
    const board = el('<div class="nine"></div>'), side = el('<div class="side"></div>'), says = line(), sizes = el('<div class="sizes"></div>');
    const cells = all.map(([a, b], i) => {
      const cell = el(`<div><small>(${a}, ${b})</small></div>`), less = el('<button type="button">−</button>'), n = el("<b></b>"), more = el('<button type="button">+</button>');
      less.setAttribute("aria-label", `One less at (${a}, ${b})`);
      more.setAttribute("aria-label", `One more at (${a}, ${b})`);
      less.addEventListener("click", () => {
        if (m[i]) m[i]--;
        draw();
      });
      more.addEventListener("click", () => {
        if (m.reduce((s, v) => s + v) >= 9) return says.replaceChildren("There are nine already. Take one away first.");
        m[i]++;
        draw();
      });
      cell.append(less, n, more);
      board.append(cell);
      return n;
    });
    const draw = () => {
      cells.forEach((n, i) => (n.textContent = m[i]));
      const P = all.flatMap((a, i) => Array(m[i]).fill(a)), c = P.length === 9 ? X.choices(P, 3) : null;
      sizes.replaceChildren(...[2, 3, 5, 6, 8, 9].map((j) => el(`<span><span>${inline(`$[${j}]$`)}</span><b>${c ? c[j] : "?"}</b></span>`)));
      say(says, X.tallyWords(P));
    };
    side.append(sizes, says, buttons([["Begin again", () => ((m = [...first]), draw())], ["All in one place", () => ((m = [0, 0, 0, 0, 9, 0, 0, 0, 0]), draw())]]));
    box.append(board, side);
    draw();
  },

  cole(box) {
    const ps = X.primes(59);
    let n = 0;
    const says = line(), row = el('<div class="lights"></div>');
    const cells = ps.map((p) => {
      const c = el(`<span>${p}</span>`);
      row.append(c);
      return c;
    });
    const draw = () => {
      cells.forEach((c, i) => c.classList.toggle("on", i < n));
      say(says, X.coleWords(n));
    };
    box.append(row, buttons([["Ask the next clock", () => ((n = Math.min(n + 1, ps.length)), draw())], ["Begin again", () => ((n = 0), draw())]]), says);
    draw();
  },
};
