import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  middle(box) {
    let T = m.blank(4);
    const says = line(), field = el('<div class="middle"></div>');
    const draw = () => {
      const n = T.length, bad = m.cases(T).bad[0], hot = bad ? new Set([[bad[0], bad[1]], [bad[1], bad[2]], [T[bad[0]][bad[1]], T[bad[1]][bad[2]]]].map(String)) : new Set();
      [...field.querySelectorAll("button")].forEach((b, i) => {
        const at = [Math.floor(i / n), i % n], v = T[at[0]][at[1]];
        b.textContent = v === null ? "" : m.NAMES[v];
        b.setAttribute("aria-label", `${m.NAMES[at[0]]} times ${m.NAMES[at[1]]}: ${v === null ? "empty" : m.NAMES[v]}`);
        b.classList.toggle("middle__hot", hot.has(String(at)));
      });
      say(says, m.middleSays(T));
    };
    const build = (n) => {
      T = m.blank(n);
      field.style.setProperty("--n", n + 1);
      field.replaceChildren(el('<b class="middle__name"></b>'));
      for (let j = 0; j < n; j++) field.append(el(`<b class="middle__name">${m.NAMES[j]}</b>`));
      for (let i = 0; i < n; i++) {
        field.append(el(`<b class="middle__name">${m.NAMES[i]}</b>`));
        for (let j = 0; j < n; j++) {
          const b = el('<button type="button"></button>');
          b.addEventListener("click", () => ((T[i][j] = T[i][j] === null ? 0 : T[i][j] === n - 1 ? null : T[i][j] + 1), draw()));
          field.append(b);
        }
      }
      draw();
    };
    box.append(choice([2, 3, 4].map((n) => [n, `${n} things`]), 4, build), buttons([["Empty the table", () => build(T.length)]]), says, field);
    build(4);
  },

  thirds(box) {
    let n = 7, groups = [], chosen = [];
    const says = line(), art = picture(box, "0 0 600 600", "Points on a circle"), list = el('<div class="thirds__list"></div>');
    const at = (i) => { const w = (2 * Math.PI * i) / n - Math.PI / 2; return [300 + 235 * Math.cos(w), 300 + 235 * Math.sin(w)]; };
    let under, dots;
    const draw = (words) => {
      under.replaceChildren(...groups.map((g) => S("polygon", { points: g.map((i) => at(i).join()).join(" "), class: "thirds__group" })));
      const known = chosen.length ? m.met(groups, chosen[0]) : new Set();
      dots.forEach((d, i) => d.setAttribute("class", `thirds__dot press${chosen.includes(i) ? " is-chosen" : known.has(i) ? " is-met" : ""}`));
      list.replaceChildren(...groups.map((g, k) => {
        const b = el(`<button type="button" aria-label="Undo the group ${g.map((i) => i + 1).join(", ")}">${g.map((i) => i + 1).join(" ")}</button>`);
        b.addEventListener("click", () => (groups.splice(k, 1), draw()));
        return b;
      }));
      say(says, words ?? m.thirdsSay(n, groups, chosen));
    };
    const begin = (k) => {
      (n = k), (groups = []), (chosen = []);
      art.replaceChildren();
      under = S("g", {}, art);
      dots = Array.from({ length: n }, (_, i) => {
        const [x, y] = at(i), g = S("g", { transform: `translate(${x} ${y})` }, art);
        S("circle", { r: 40 }, g);
        text({ y: 13 }, i + 1, g);
        press(g, `Point ${i + 1}`, () => {
          if (chosen.includes(i)) return (chosen = chosen.filter((v) => v !== i)), draw();
          chosen.push(i);
          if (chosen.length < 3) return draw();
          const g = [...chosen].sort((a, b) => a - b), twice = m.clash(groups, g);
          chosen = [];
          if (twice) return draw(`${twice.split(",").map((v) => +v + 1).join(" and ")} are together already.`);
          groups.push(g);
          draw();
        });
        return g;
      });
      draw();
    };
    box.prepend(choice([5, 7, 9].map((k) => [k, `${k} points`]), 7, begin), buttons([["Begin again", () => begin(n)]]), says);
    box.append(list);
    begin(7);
  },

  chain(box) {
    let t = m.START, way = null, past = [];
    const says = line(), now = el('<p class="chain__now"></p>'), pick = el('<div class="buttons chain__parts"></div>'), acts = el('<div class="buttons chain__acts"></div>');
    const mark = (u, at = []) => {
      const s = typeof u === "string" ? `<i>${u}</i>` : (at.length ? "(" : "") + mark(u[0], [...at, 0]) + mark(u[1], [...at, 1]) + (at.length ? ")" : "");
      return way && String(at) === String(way) && at.length === way.length ? `<mark>${s}</mark>` : s;
    };
    const step = (v) => (past.push(t), (t = m.put(t, way, v)), (way = null), draw());
    const draw = () => {
      now.innerHTML = mark(t);
      pick.replaceChildren(...m.parts(t).map((w) => {
        const b = el(`<button type="button" aria-pressed="${way !== null && String(w) === String(way) && w.length === way.length}">$</button>`);
        b.innerHTML = inline(`$${m.show(m.get(t, w))}$`);
        b.addEventListener("click", () => ((way = w), draw()));
        return b;
      }));
      const v = way && m.get(t, way), short = way && m.shorter(v);
      const act = (words, ok, go) => {
        const b = el(`<button type="button">${inline(words)}</button>`);
        b.setAttribute("aria-disabled", !ok);
        b.classList.toggle("chain__off", !ok);
        b.addEventListener("click", () => ok && go());
        return b;
      };
      acts.replaceChildren(
        act("$u(vu)$ becomes $v$", !!short, () => step(short)),
        ...["x", "y", ["x", "y"]].map((u) => act(`$v$ becomes $u(vu)$ with $u = ${m.show(u)}$`, !!way && m.size(t) + 2 * m.size(u) <= m.MOST, () => step(m.longer(v, u)))),
      );
      say(says, `${m.chainSays(t, past.length)} ${way ? `Chosen: $v = ${m.show(v)}$.` : m.same(t, m.GOAL) ? "" : "Choose a part."}`);
    };
    box.append(buttons([["One step back", () => past.length && ((t = past.pop()), (way = null), draw())], ["Begin again", () => ((t = m.START), (past = []), (way = null), draw())]]), says, now, el('<p class="quiet">Its parts:</p>'), pick, el('<p class="quiet">What to do with the chosen part:</p>'), acts);
    draw();
  },

  knot(box) {
    const all = m.ROPES.map((r) => m.drawing(r));
    let d = all[0], n = 3, col, tubes, rings;
    const says = line(), art = picture(box, "0 0 640 600", "A closed rope, drawn from above");
    const draw = () => {
      tubes.forEach((g, i) => g.setAttribute("class", `knot__arc knot__arc--${col[i]}`));
      tubes.forEach((g, i) => (g.querySelector("text").textContent = col[i]));
      const bad = m.wrong(d, col, n);
      rings.forEach((r, i) => (r.style.display = bad.includes(d.crossings[i]) ? "" : "none"));
      say(says, m.ropeSays(d, col, n));
    };
    const begin = (v) => {
      d = v;
      col = d.arcs.map(() => 0);
      art.replaceChildren();
      const k = 91, put = ([x, y]) => [320 + k * x, 300 - k * y];
      tubes = d.arcs.map((a, i) => {
        const g = S("g", {}, art), cut = a.slice(9, -9).map(put), path = cut.map((q, j) => `${j ? "L" : "M"}${q.map((u) => u.toFixed(1)).join(" ")}`).join("");
        S("path", { d: path, class: "knot__far" }, g);
        S("path", { d: path, class: "knot__rope" }, g);
        const h = d.crossings.map((c) => put(c.at)), best = cut.filter((_, j) => j > 8 && j < cut.length - 8).reduce((s, q) => { const far = Math.min(...h.map((c) => Math.hypot(c[0] - q[0], c[1] - q[1]))); return far > s[0] ? [far, q] : s; }, [0, cut[0]])[1];
        const bead = S("g", {}, g), on = () => ((col[i] = (col[i] + 1) % n), draw());
        S("circle", { cx: best[0], cy: best[1], r: 34, class: "knot__wide" }, bead);
        S("circle", { cx: best[0], cy: best[1], r: 19, class: "knot__bead" }, bead);
        text({ x: best[0], y: best[1] + 8 }, 0, bead);
        press(bead, `Arc ${i + 1}`, on);
        g.querySelectorAll("path").forEach((q) => q.addEventListener("click", on));
        return g;
      });
      rings = d.crossings.map((c) => { const [cx, cy] = put(c.at); return S("circle", { cx, cy, r: 38, class: "knot__wrong" }, art); });
      draw();
    };
    box.prepend(choice(all.map((v, i) => [v, m.ROPES[i].name]), d, begin), choice([[3, "Three colours"], [5, "Five colours"]], 3, (v) => ((n = v), (col = col.map(() => 0)), draw())), says);
    begin(d);
  },

  moves(box) {
    let move = 1, col = [0, 1, 2], mul = m.TABLES[0].mul;
    const says = line(), art = picture(box, "0 0 700 330", "A place of the drawing, before and after a move");
    const L = (x1, y1, x2, y2, c, g) => S("line", { x1, y1, x2, y2, class: `moves__rope moves__rope--${c}` }, g), C = (d, c, g) => S("path", { d, class: `moves__rope moves__rope--${c}` }, g);
    const tag = (x, y, w, g) => text({ x, y, class: "moves__tag" }, w, g);
    const draw = () => {
      art.replaceChildren();
      const [a, b, c] = col, l = S("g", {}, art), r = S("g", { transform: "translate(370 0)" }, art);
      S("line", { x1: 350, y1: 20, x2: 350, y2: 310, class: "moves__wall" }, art);
      if (move === 1) {
        // comes from below, goes over itself, round, and under itself upwards
        C("M100 300 C100 210 230 170 230 100 C230 30 110 30 110 100 C110 128 124 146 142 160", a, l);
        C("M168 178 C200 200 220 240 220 300", mul(a, a), l);
        C("M120 300 C120 120 210 120 210 300", a, r);
        tag(76, 296, "a", l), tag(256, 296, "aa", l), tag(96, 296, "a", r), tag(236, 296, "a", r);
      } else if (move === 2) {
        L(120, 300, 120, 243, b, l), L(120, 213, 120, 117, mul(a, b), l), L(120, 87, 120, 30, mul(a, mul(a, b)), l);
        C("M260 300 C250 235 70 260 70 165 C70 70 250 95 260 30", a, l);
        L(120, 300, 120, 30, b, r), L(260, 300, 260, 30, a, r);
        tag(92, 304, "b", l), tag(78, 46, "a(ab)", l), tag(284, 304, "a", l), tag(92, 304, "b", r), tag(92, 46, "b", r), tag(284, 304, "a", r);
      } else {
        for (const [g, x] of [[l, 105], [r, 225]]) {
          L(35, 65, 295, 265, a, g), L(35, 265, 151, 176, b, g), L(179, 154, 295, 65, mul(a, b), g);
          tag(24, 56, "a", g), tag(24, 290, "b", g), tag(306, 56, "ab", g), tag(x + 24, 324, "c", g);
          // the lowest strand, from below
          const cols = g === l ? [c, mul(b, c), mul(a, mul(b, c))] : [c, mul(a, c), mul(mul(a, b), mul(a, c))];
          L(x, 322, x, 231, cols[0], g), L(x, 191, x, 139, cols[1], g), L(x, 99, x, 14, cols[2], g);
          // the two upper strands again where the lowest one passes
          x === 105 ? (L(80, 230.5, 130, 192, b, g), L(80, 99.6, 130, 138, a, g)) : (L(200, 192, 250, 230.4, a, g), L(200, 137.9, 250, 99.5, mul(a, b), g));
        }
      }
      strands.forEach((b, i) => {
        b.style.visibility = i < move ? "" : "hidden";
        b.className = `moves__pick moves__pick--${col[i]}`;
        b.innerHTML = inline(`$${"abc"[i]}$ is ${m.COLOURS[col[i]]}`);
      });
      say(says, m.movesSay(move, col, mul));
    };
    const row = buttons([0, 1, 2].map((i) => ["x", () => ((col[i] = (col[i] + 1) % 3), draw())])), strands = [...row.children];
    box.prepend(choice([[1, "First move"], [2, "Second move"], [3, "Third move"]], 1, (v) => ((move = v), draw())), choice(m.TABLES.map((t) => [t.mul, t.name]), mul, (v) => ((mul = v), draw())), row, says);
    box.append(el(`<p class="quiet">${inline("Blue is $0$, red is $1$ and yellow is $2$. Sums are taken up to multiples of $3$. A strand of colour $b$ that goes under $a$ becomes $ab$.")}</p>`));
    draw();
  },

  laver(box) {
    let N = 4, a = 1, T = m.laver(4);
    const says = line(), art = picture(box, "0 0 600 600", "A table of numbers as shades");
    const draw = () => {
      const W = 600 / N, had = focused(box)?.dataset?.row;
      art.replaceChildren();
      for (let i = 1; i <= N; i++) {
        const g = S("g", { "data-row": i }, art);
        for (let j = 1; j <= N; j++) {
          const v = T[i][j];
          S("rect", { x: (j - 1) * W, y: (i - 1) * W, width: W + 0.3, height: W + 0.3, class: "laver__field", "fill-opacity": (0.06 + (0.94 * v) / N).toFixed(3) }, g);
          if (N <= 16) S("text", { x: (j - 0.5) * W, y: (i - 0.5) * W + Math.min(13, W * 0.2), class: v / N > 0.5 ? "laver__n laver__n--light" : "laver__n", "font-size": Math.min(36, W * 0.56) }, g).textContent = v;
        }
        press(g, `Row ${i}`, () => ((a = i), draw()));
        if (String(i) === had) g.focus();
      }
      S("rect", { x: 3, y: (a - 1) * W + 1.5, width: 594, height: Math.max(W - 3, 6), class: "laver__row" }, art);
      say(says, m.laverSays(T, a));
    };
    box.prepend(slider("$N$, from $1$ to $32$", 1, 32, 1, 4, (v) => ((N = v), (T = m.laver(N)), (a = 1), draw())), says);
    draw();
  },

  school(box) {
    let x = 1, y = 2;
    const says = line(), steps = el('<div class="school"></div>');
    const draw = () => {
      const w = m.wilkie(x, y), n = (k) => m.THINGS[k];
      steps.innerHTML = [
        ["$P$", w.P], ["$Q$", w.Q], ["$R$", w.R], ["$S$", w.S],
        ["$(P^y + Q^y)^x$", w.l1], ["$(R^x + S^x)^y$", w.l2], ["$(P^x + Q^x)^y$", w.r1], ["$(R^y + S^y)^x$", w.r2],
        ["left side", w.left], ["right side", w.right],
      ].map(([name, v], i) => `<div class="${i > 7 ? "school__end" : ""}${w.left !== w.right && i > 7 ? " school__bad" : ""}"><span>${inline(name)}</span><b>${n(v)}</b></div>`).join("");
      say(says, m.schoolSays(x, y));
    };
    const row = (name, first, act) => { const r = el(`<div class="school__pick"><p>${inline(`$${name}$`)}</p></div>`); r.append(choice(m.THINGS.map((t, i) => [i, t]), first, act)); return r; };
    box.append(row("x", x, (v) => ((x = v), draw())), row("y", y, (v) => ((y = v), draw())), says, steps);
    draw();
  },
};
