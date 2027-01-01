// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
const side = () => el('<div class="side"></div>');
const N = 12, U = 38, at = (a, b) => [32 + U * a, 468 - U * b];
/** A part of the board, 12 by 12 crossings. `tap(a, b)` is called if one is pressed; without it nothing can be pressed. */
const board = (box, label, tap) => {
  const svg = picture(box, "0 0 500 500", label);
  if (tap) svg.removeAttribute("role");
  S("path", { d: "M32 500V12M0 468H488", class: "axis" }, svg);
  for (const k of [5, 10]) {
    S("text", { x: at(k, 0)[0], y: 497, class: "mark" }, svg).textContent = k;
    S("text", { x: 11, y: at(0, k)[1] + 6, class: "mark" }, svg).textContent = k;
  }
  const shade = group(svg, { class: "shade" }), dots = [];
  for (let b = 0; b < N; b++) for (let a = 0; a < N; a++) {
    const g = group(svg), [x, y] = at(a, b);
    S("circle", { cx: x, cy: y, r: 18, class: "far" }, g);
    const c = S("circle", { cx: x, cy: y, r: 6 }, g);
    if (tap) press(g, `(${a}, ${b})`, () => tap(a, b));
    dots.push({ a, b, g, c });
  }
  return (named, last) => {
    shade.replaceChildren();
    for (const [a, b] of named) if (a < N && b < N) {
      const [x, y] = at(a, b);
      S("rect", { x: x - 14, y: 0, width: 500 - x + 14, height: y + 14 }, shade);
    }
    for (const d of dots) {
      const on = named.some((s) => s[0] === d.a && s[1] === d.b), off = !on && X.gone(named, [d.a, d.b]);
      d.c.setAttribute("r", on ? 12 : off ? 3 : 6);
      d.c.setAttribute("class", `dot${on ? " dot--on" : off ? " dot--off" : ""}${last && last[0] === d.a && last[1] === d.b ? " dot--last" : ""}`);
      if (tap) d.g.setAttribute("aria-label", `(${d.a}, ${d.b})${on ? ", named" : off ? ", gone" : ""}`);
    }
  };
};

export const pieces = {
  orbit(box) {
    let i = 1, k, v;
    const svg = picture(box, "0 0 500 360", "The curve and the points so far"), curve = group(svg), dots = group(svg);
    const info = line(), says = line(), row = el('<div class="lamps"></div>');
    const lamp = () => {
      const on = X.rules[i].on(v);
      const [x, y] = [0, 1].map((j) => Number((v[j] * 10000n) / v[2]) / 10000), [px, py] = X.place(i, x, y);
      const inside = px > 0 && px < 500 && py > 0 && py < 360;
      dots.querySelector(".dot--last")?.classList.remove("dot--last");
      if (inside) S("circle", { cx: px, cy: py, r: 10, class: `dot ${on ? "dot--on" : ""} dot--last` }, dots);
      row.append(el(`<span class="${on ? "on" : ""}">${k}</span>`));
      while (row.children.length > 24) row.firstChild.remove();
      say(says, X.orbitWords(i, k, v));
    };
    const load = () => {
      k = 1;
      v = X.rules[i].start;
      dots.replaceChildren();
      curve.replaceChildren();
      const [ox, oy] = X.place(i, 0, 0);
      S("path", { d: `M0 ${oy}H500M${ox} 0V360`, class: "axis" }, curve);
      for (const part of X.drawn(i)) S("path", { d: `M${part.map((p) => X.place(i, ...p).map((c) => c.toFixed(1)).join(" ")).join("L")}`, class: "path" }, curve);
      row.replaceChildren();
      say(info, `The curve is $${X.rules[i].curve}$. The point begins at $(${X.coord(v[0], v[2])}, ${X.coord(v[1], v[2])})$.`);
      lamp();
    };
    const jump = (n) => () => {
      for (let j = 0; j < n; j++) {
        v = X.rules[i].next(v);
        k++;
        lamp();
      }
    };
    const pick = choice(X.rules.map((r, j) => [j, `$${r.name}$`]), i, (j) => ((i = j), load()));
    const right = side();
    box.append(right);
    right.append(pick, info, row, says, buttons([["Jump", jump(1)], ["Jump ten times", jump(10)], ["Begin again", load]]));
    load();
  },

  looks(box) {
    let i = 0, n, all;
    const info = line(), list = el('<div class="looks"></div>'), says = line();
    const load = () => {
      n = 0;
      all = X.looks(X.cases[i]);
      list.replaceChildren(el(`<p>${inline(`$p_0 = ${X.show(all[0])}$`)}</p>`));
      say(info, `Rule $(x, y) \\mapsto ${X.cases[i].rule}$, condition $p_0 = 0$.`);
      ask();
    };
    const ask = () => say(says, "What does the next look ask for? First think, then look.");
    const next = (guess) => () => {
      if (n === all.length - 1) return;
      n++;
      const fresh = n < all.length - 1;
      list.append(el(`<p>${inline(`$p_{${n}} = ${X.show(all[n])}$`)}</p>`));
      say(says, `${guess === fresh ? "Yes." : "No."} ${X.looksWords(n, fresh)}`);
    };
    const pick = choice(X.cases.map((c, j) => [j, `$${c.rule}$`]), i, (j) => ((i = j), load()));
    box.append(pick, info, list, says, buttons([["The next look is new", next(true)], ["It says nothing new", next(false)], ["Begin again", load]]));
    load();
  },

  board(box) {
    let named = [];
    const right = side(), says = line(), names = el('<p class="names"></p>');
    const name = (a, b) => {
      if (X.gone(named, [a, b])) return say(says, `$(${a}, ${b})$ is gone already.`);
      named.push([a, b]);
      draw();
    };
    const paint = board(box, "A part of the board", name);
    const draw = () => {
      paint(named, named[named.length - 1]);
      say(says, X.boardWords(named));
      names.innerHTML = inline(named.slice(-8).map((s) => `$(${s.join(", ")})$`).join(" "));
    };
    right.append(says, names, buttons([["Name $(1000, 0)$", () => name(1000, 0)], ["Name $(0, 1000)$", () => name(0, 1000)], ["Take back", () => (named.pop(), draw())], ["Begin again", () => ((named = []), draw())]]));
    box.append(right);
    draw();
  },

  dice(box) {
    let r = 3, points, G, n, same;
    const rnd = (k) => Math.floor(Math.random() * k);
    const right = side(), says = line(), hidden = line(), paint = board(box, "The largest terms of the ideal");
    const draw = () => {
      const tops = G.map(X.D.top);
      paint(tops);
      say(says, X.diceWords(n, X.left(tops), same));
    };
    const load = () => {
      points = [];
      while (points.length < r) {
        const p = [rnd(101), rnd(101)];
        if (!points.some((q) => q.join() === p.join())) points.push(p);
      }
      G = [];
      n = 0;
      same = false;
      hidden.textContent = "The points are hidden.";
      draw();
    };
    const roll = () => {
      const f = X.throwDice(points, rnd);
      same = n > 0 && X.D.rest(f, G).size === 0;
      if (!same) G = X.D.corners([...G, f]);
      n++;
      draw();
    };
    right.append(slider("Hidden points", 1, 5, 1, r, (v) => ((r = v), load())), says, buttons([["Throw the dice", roll], ["New points", load], ["Show the points", () => say(hidden, points.map((p) => `$(${p.join(", ")})$`).join(" "))]]), hidden);
    box.append(right);
    load();
  },

  slow(box) {
    let m = 1, named = [];
    const right = side(), says = line(), names = el('<p class="names"></p>');
    const name = (a, b) => {
      if (X.gone(named, [a, b])) return say(says, `$(${a}, ${b})$ is gone already.`);
      if (a + b > m + named.length) return say(says, `$${a} + ${b}$ is more than $${m + named.length}$. That is not allowed yet.`);
      named.push([a, b]);
      draw();
    };
    const paint = board(box, "A part of the board", name);
    const draw = () => {
      paint(named, named[named.length - 1]);
      say(says, X.slowWords(m, named));
      names.innerHTML = inline(named.slice(-12).map((s) => `$(${s.join(", ")})$`).join(" "));
    };
    right.append(choice([0, 1, 2].map((k) => [k, `$m = ${k}$`]), m, (k) => ((m = k), (named = []), draw())), says, names, buttons([["Take back", () => (named.pop(), draw())], ["Begin again", () => ((named = []), draw())]]));
    box.append(right);
    draw();
  },

  cut(box) {
    let a = 0, b = 1;
    const seen = new Set(), svg = picture(box, "0 0 500 500", "The curves of the four factors"), right = side(), says = line(), end = line();
    const X0 = (x) => 250 + 34 * x, Y0 = (y) => 250 - 34 * y;
    const part = [["M10 250H490"], [`M${X0(3)} 10V490`], ["M80 250a170 170 0 1 0 340 0a170 170 0 1 0 -340 0"]].map(([d]) => S("path", { d, class: "curve" }, svg));
    const marks = group(svg);
    const draw = () => {
      seen.add(`${a},${b}`);
      const on = new Set([a ? 1 : 0, b ? 2 : 0]);
      part.forEach((p, i) => p.setAttribute("class", `curve${on.has(i) ? " curve--on" : ""}`));
      marks.replaceChildren();
      const pts = { "0,1": [[5, 0], [-5, 0]], "1,0": [[3, 0]], "1,1": [[3, 4], [3, -4]] }[`${a},${b}`];
      if (pts) for (const [x, y] of pts) S("circle", { cx: X0(x), cy: Y0(y), r: 12, class: "dot dot--on" }, marks);
      else S("path", { d: "M10 250H490", class: "whole" }, marks);
      say(says, X.pieceWords[`${a},${b}`]);
      say(end, seen.size === 4 ? X.cutEnd : `${seen.size} of the four choices seen.`);
    };
    right.append(el(`<p class="label">${inline("$y(x - 3) = 0$")}</p>`), choice([[0, "$y = 0$"], [1, "$x = 3$"]], a, (v) => ((a = v), draw())),
      el(`<p class="label">${inline("$y(x^2 + y^2 - 25) = 0$")}</p>`), choice([[0, "$y = 0$"], [1, "$x^2 + y^2 = 25$"]], b, (v) => ((b = v), draw())), says, end);
    box.append(right);
    draw();
  },

  back(box) {
    let i = 0, S, k, over;
    const right = side(), says = line(), rule = line(), paint = board(box, "The dangerous mixtures: to the right the number of A, upwards the number of B");
    const draw = () => {
      paint(S);
      say(says, X.backWords(k, S, over));
    };
    const load = () => {
      S = X.vessels[i].start;
      k = 0;
      over = false;
      say(rule, `To the right the number of $A$, upwards the number of $B$. Too many are ${X.vessels[i].bad}.`);
      draw();
    };
    const step = () => {
      if (over) return;
      const T = X.back(X.vessels[i].all, S);
      over = T.join() === S.join();
      if (!over) k++;
      S = T;
      draw();
    };
    right.append(choice(X.vessels.map((v, j) => [j, v.name]), i, (j) => ((i = j), load())), rule, says, buttons([["One step back", step], ["Begin again", load]]));
    box.append(right);
    load();
  },

  times(box) {
    let p = 2, n = 0;
    const row = el('<div class="lamps lamps--small"></div>'), says = line();
    const draw = () => {
      row.replaceChildren(...Array.from({ length: 82 }, (_, i) => el(`<span class="${i > n ? "wait" : X.holds(i, p) ? "on" : ""}">${i}</span>`)));
      say(says, X.timesWords(p, n));
    };
    const go = (k) => () => ((n = Math.min(81, n + k)), draw());
    box.append(choice([2, 3, 5].map((q) => [q, `Clock $${q}$`]), p, (q) => ((p = q), (n = 0), draw())), row, says, buttons([["One step", go(1)], ["Ten steps", go(10)], ["Begin again", () => ((n = 0), draw())]]));
    draw();
  },
};
