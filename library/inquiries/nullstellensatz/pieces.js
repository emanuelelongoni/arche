// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group, num } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
const sign = (x) => (x === 1 ? "+" : "−");
const write = (g, x, y, text, cls) => (S("text", { x, y, class: cls }, g).textContent = text);

/** Boxes for signs that can be pressed. `places` are their middles. */
function boxes(svg, places, r, label, start, change) {
  const signs = places.map((_, i) => (start.includes(i) ? -1 : 1)), shown = places.map(([x, y], i) => {
    const g = group(svg, { class: "box" });
    S("rect", { x: x - r, y: y - r, width: 2 * r, height: 2 * r, rx: 8 }, g);
    const t = S("text", { x, y: y + r * 0.36, class: "sign" }, g);
    press(g, "", () => {
      signs[i] = -signs[i];
      draw();
    });
    return [g, t];
  });
  const draw = () => {
    shown.forEach(([g, t], i) => {
      t.textContent = sign(signs[i]);
      g.classList.toggle("minus", signs[i] < 0);
      g.setAttribute("aria-label", `${label(i)}: ${signs[i] < 0 ? "minus" : "plus"}`);
    });
    change(signs);
  };
  return draw;
}

export const pieces = {
  /** Nine signs and six wishes. */
  signs(box) {
    const svg = picture(box, "0 0 400 340", "A table of three times three boxes, each with a sign"), says = line();
    svg.setAttribute("role", "group");
    const marks = X.TABLE.map(([, want], i) => {
      const [x, y] = i < 3 ? [330, 70 + 90 * i] : [70 + 90 * (i - 3), 330 - 5], g = group(svg, { class: "wish" });
      S("circle", { cx: x, cy: y - 11, r: 21 }, g);
      write(g, x, y - 1, want === 1 ? "+" : "−", "want");
      return g;
    });
    const draw = boxes(svg, X.range(9).map((i) => [70 + 90 * (i % 3), 59 + 90 * Math.floor(i / 3)]), 36, (i) => `Row ${Math.floor(i / 3) + 1}, column ${(i % 3) + 1}`, X.FIRST.signs, (s) => {
      X.kept(X.TABLE, s).forEach((ok, i) => marks[i].classList.toggle("ok", ok));
      say(says, X.tell(X.TABLE, s));
    });
    box.append(says);
    draw();
  },

  /** Asking about three people until every branch ends. */
  search(box) {
    const W = 720, H = 330, svg = picture(box, `0 0 ${W} ${H}`, "A tree of questions"), says = line(), sum = el('<p class="sum"></p>');
    svg.setAttribute("role", "group");
    let tree = null, at = [];
    const get = (p) => p.reduce((t, [, v]) => t.sides[v], tree);
    const open = () => X.ends(tree).filter((p) => X.violated(p) < 0);
    const same = (p, q) => p.length === q.length && p.every(([a, v], i) => a === q[i][0] && v === q[i][1]);
    const ask = (who) => {
      const node = { ask: who, sides: [null, null] };
      if (!at.length) tree = node;
      else get(at.slice(0, -1)).sides[at.at(-1)[1]] = node;
      at = open()[0] ?? [];
      draw();
    };
    const row = buttons([...Object.entries(X.PEOPLE).map(([k, n]) => [`Ask about ${n}`, () => ask(k)]), ["Begin again", () => ((tree = null), (at = []), draw())]]);
    const draw = () => {
      svg.replaceChildren();
      const walk = (t, path, x, w) => {
        const y = 38 + path.length * 84;
        if (t) {
          for (const v of [0, 1]) {
            const nx = x + (v ? w : -w);
            S("line", { x1: x, y1: y + 16, x2: nx, y2: y + 62, class: "twig" }, svg);
            write(svg, (x + nx) / 2 + (v ? 9 : -9), y + 38, v ? "yes" : "no", `small ${v ? "left" : "right"}`);
            walk(t.sides[v], [...path, [t.ask, v]], nx, w / 2);
          }
          write(svg, x, y + 7, `${X.PEOPLE[t.ask]}?`, "who");
          return;
        }
        const bad = X.violated(path);
        if (bad >= 0) {
          const g = group(svg, { class: "end" });
          S("circle", { cx: x, cy: y, r: 17 }, g);
          write(g, x, y + 7, String(bad + 1), "number");
          return;
        }
        const g = group(svg, { class: `ask${same(path, at) ? " on" : ""}` });
        S("circle", { cx: x, cy: y, r: 20 }, g);
        write(g, x, y + 8, "?", "number");
        press(g, `Open branch: ${path.map(([p, v]) => `${X.PEOPLE[p]} ${v ? "comes" : "does not come"}`).join(", ") || "nothing is known"}`, () => {
          at = path;
          draw();
          svg.querySelector(".ask.on")?.focus();
        });
      };
      walk(tree, [], W / 2, 180);
      const all = X.ends(tree), left = open();
      [...row.children].slice(0, 3).forEach((b, i) => (b.disabled = !left.length || at.some(([p]) => p === "abc"[i])));
      const last = all.filter((p) => X.violated(p) >= 0).length;
      say(says, left.length ? (last ? `${last === 1 ? "One branch has" : `${last} branches have`} ended. The number tells which condition is violated.` : tree ? "No branch has ended yet. Whom do you ask about next?" : "Nothing is known yet. Whom do you ask about?") : `All ${all.length} branches have ended. Nobody can fulfil the six conditions.`);
      sum.innerHTML = `Together the ends give ${all.map((p, i) => `<span class="whole-term">${inline(`$${i ? "+" : "1 ="}\\;${X.term(p)}$`)}</span>`).join(" ")}`;
    };
    box.append(row, says, sum);
    draw();
  },

  /** Is there still hope for x = a? */
  plane(box) {
    const U = 130, O = [220, 235], svg = picture(box, "0 0 520 470", "The complex plane with a point a"), says = line();
    svg.setAttribute("role", "group");
    for (const k of [-1, 0, 1, 2]) S("line", { x1: O[0] + k * U, y1: 0, x2: O[0] + k * U, y2: 470, class: k ? "grid" : "axis" }, svg);
    for (const k of [-1, 0, 1]) S("line", { x1: 0, y1: O[1] - k * U, x2: 520, y2: O[1] - k * U, class: k ? "grid" : "axis" }, svg);
    for (const [k, x, y] of [["0", 0, 0], ["1", 1, 0], ["2", 2, 0], ["i", 0, 1], ["−i", 0, -1]]) write(svg, O[0] + x * U + 8, O[1] - y * U + 22, k, "small left");
    const disc = S("circle", { class: "reach" }, svg);
    let a = [1.5, 0.5];
    const g = grip(svg, {
      label: () => `The number a = ${num(a[0], 2)} + ${num(a[1], 2)} i`, cls: "", step: 2.6,
      at: () => [O[0] + a[0] * U, O[1] - a[1] * U],
      to: ([x, y]) => {
        const b = [(x - O[0]) / U, (O[1] - y) / U].map((t) => Math.round(t * 100) / 100);
        if (b[0] < -1.5 || b[0] > 2.2 || Math.abs(b[1]) > 1.7) return;
        a = b;
        draw();
      },
    });
    const draw = () => {
      const root = X.near(a), c = X.left(a), n = Math.hypot(...c), [x, y] = [O[0] + a[0] * U, O[1] - a[1] * U];
      Object.entries({ cx: x, cy: y, r: Math.min(n * 40, 600) }).forEach(([k, v]) => disc.setAttribute(k, v));
      g.classList.toggle("open", !!root);
      g.draw();
      const z = ([u, v], k = 2) => `${num(u, k)} ${v < 0 ? "-" : "+"} ${num(Math.abs(v), k)}\\,i`.replace(/−/g, "-");
      say(says, root ? `$a = ${z(a)}$, and $a^2 - a + 1 \\approx ${z(c, 4)}$. There is still a reason, with numbers of about the size $${num(1 / n, 0)}$. But very near to your point lies $\\frac{1 ${a[1] > 0 ? "+" : "-"} i\\sqrt3}2$. Exactly there $a^2 - a + 1 = 0$, and there is no reason.` : `$a = ${z(a)}$. A sum of multiples of the three polynomials is the number $a^2 - a + 1 \\approx ${z(c)}$. The smaller the disc, the nearer it is to $0$. One divides by it, and there is a reason. The factors in it contain $\\frac1{a^2-a+1}$, which has about the size $${num(1 / n, 1)}$.`);
    };
    box.append(says);
    draw();
  },

  /** Sixteen steps: in which order does one cut? */
  dominoes(box) {
    const n = 16, D = 44, svg = picture(box, `0 0 ${n * D + 40} 250`, "Seventeen dominoes in a row"), says = line();
    svg.setAttribute("role", "group");
    let cuts = [];
    const back = group(svg), spots = X.range(n + 1).map((i) => {
      const x = 20 + i * D, g = group(svg, { class: "stone" });
      S("rect", { x: x - 21, y: 150, width: 42, height: 96, class: "strip" }, g);
      S("rect", { x: x - 6, y: 170, width: 12, height: 60, rx: 2, class: "tile" }, g);
      if (i && i < n)
        press(g, `Cut at domino ${i}`, () => {
          if (!cuts.includes(i)) cuts.push(i);
          draw();
        });
      return g;
    });
    const row = buttons([["Take back", () => (cuts.pop(), draw())], ["Begin again", () => ((cuts = []), draw())]]);
    const draw = () => {
      back.replaceChildren();
      const parts = X.depths(cuts), d = X.degree(cuts), most = Math.max(...parts.map((p) => p[2]));
      for (const [a, b, k] of parts) {
        const y = 12 + (k * 140) / Math.max(4, most);
        S("line", { x1: 23 + a * D, y1: y, x2: 17 + b * D, y2: y, class: b === a + 1 ? "part done" : "part" }, back);
      }
      spots.forEach((g, i) => g.classList.toggle("cut", cuts.includes(i)));
      const longest = Math.max(...parts.map(([a, b]) => b - a));
      say(says, d ? `All parts have one step. The degree is $${d}$.${d === 6 ? " It cannot be smaller in this way." : ""}` : `${cuts.length ? `The longest part has ${longest} steps. The lowest bars come from ${most === 1 ? "one cut" : `${most} cuts, one inside the other`}.` : "The bar is the whole row with its 16 steps. Press a domino, and the bar breaks in two."} ${cuts.length ? `The degree will be at least $${2 + most}$.` : ""}`);
    };
    box.append(row, says);
    draw();
  },

  /** Seven people who cannot form pairs, and chances that agree nevertheless. */
  ghost(box) {
    const svg = picture(box, "0 0 420 400", "Seven people in a circle"), says = line(), v = X.OFFER.map((l) => l.at(-1)), controls = el('<div class="controls"></div>');
    let s = 0;
    const at = (i) => [210 + 150 * Math.sin((i * 2 * Math.PI) / 7), 200 - 150 * Math.cos((i * 2 * Math.PI) / 7)];
    const names = ["was one named pair there", "were two named pairs there together, with four different people", "were three named pairs there together, with six different people"];
    controls.append(el("<p>How many pairs are given?</p>"), choice([[0, "none"], [1, "one"], [2, "two"], [3, "three"]], 0, (x) => ((s = x), draw())));
    names.forEach((n, i) => controls.append(el(`<p>How often ${n}?</p>`), choice(X.OFFER[i].map((d) => [d, `$\\frac1{${d}}$`]), v[i], (d) => ((v[i] = d), draw()))));
    const draw = () => {
      svg.replaceChildren();
      const lines = (a, b, cls) => S("line", { x1: at(a)[0], y1: at(a)[1], x2: at(b)[0], y2: at(b)[1], class: cls }, svg);
      X.range(s).forEach((k) => lines(2 * k, 2 * k + 1, "given"));
      X.range(6 - 2 * s).forEach((k) => lines(2 * s, 2 * s + 1 + k, "maybe"));
      X.range(7).forEach((i) => S("circle", { cx: at(i)[0], cy: at(i)[1], r: 19, class: i < 2 * s ? "body-in" : i === 2 * s ? "body-now" : "body-out" }, svg));
      const ok = X.agrees(v, s), good = [0, 1, 2].filter((k) => X.agrees(v, k)).length, want = s ? `\\frac1{${v[s - 1]}}` : "1";
      const part = s === 3 ? "Three pairs are given. For the person who is left there is no partner, so the sum over the partners is $0$." : `${["Nobody is paired yet", "One pair is given", "Two pairs are given"][s]}. The marked person has ${6 - 2 * s} possible partners. For each of them take the chance that this new pair was there${s ? " together with the given ones" : ""}. The sum is $${6 - 2 * s} \\cdot \\frac1{${v[s]}}$.`;
      say(says, `${part} This should be $${want}$, and it ${ok ? "is" : "is not"}. With at most two given pairs the rumour agrees with itself in ${good} of 3 cases.`);
    };
    box.append(controls, says);
    draw();
  },

  /** Four cards and nine actions. */
  cards(box) {
    const svg = picture(box, "0 0 300 330", "Four cards in two rows"), says = line(), grid = el('<div class="nine"></div>');
    let s = X.START, done = 0;
    X.ACTIONS.forEach((f, i) => {
      const b = el(`<button type="button"><span>${X.NAMES[i]}</span></button>`);
      b.setAttribute("aria-label", `Row ${Math.floor(i / 3) + 1}, column ${(i % 3) + 1}: ${i === 8 ? "both of the two on the left" : i === 2 || i === 5 ? `both: ${X.NAMES[i - 2]}, ${X.NAMES[i - 1]}` : X.NAMES[i]}`);
      b.addEventListener("click", () => ((s = f(s)), done++, draw()));
      grid.append(b);
    });
    const draw = () => {
      svg.replaceChildren();
      s.forEach(([c, up], p) => {
        const x = 30 + (p % 2) * 130, y = 12 + Math.floor(p / 2) * 160, g = group(svg, { class: up === 1 ? "card" : "card down" });
        S("rect", { x, y, width: 104, height: 144, rx: 10 }, g);
        if (up !== 1) S("rect", { x: x + 9, y: y + 9, width: 86, height: 126, rx: 6, class: "net" }, g);
        write(g, x + 52, y + 88, "ABCD"[c], "letter");
      });
      say(says, `${done ? `${done === 1 ? "One action" : `${done} actions`} since the beginning.` : "Do the three actions of a row, one after another."} ${done ? X.seen(s) : ""}`);
    };
    const again = buttons([["Begin again", () => ((s = X.START), (done = 0), draw())]]);
    box.append(grid, says, again);
    draw();
  },

  /** What is left of x^4 - 4x + 3.2 when a square is taken away. */
  rest(box) {
    const svg = picture(box, "0 0 520 330", "The curve of the rest"), says = line(), g = group(svg), U = 120, V = 32, O = [120, 230];
    let t = 0.3;
    const curve = (h) => {
      const l = X.range(131).map((k) => -1 + k * 0.034).map((x) => [O[0] + x * U, O[1] - h(x) * V]);
      return l.filter(([, y]) => y > -60 && y < 400).map(([x, y]) => `${x.toFixed(1)},${y.toFixed(1)}`).join(" ");
    };
    const draw = () => {
      g.replaceChildren();
      S("line", { x1: 0, y1: O[1], x2: 520, y2: O[1], class: "axis" }, g);
      S("line", { x1: O[0], y1: 0, x2: O[0], y2: 330, class: "axis" }, g);
      for (const k of [1, 2, 3]) write(g, O[0] + k * U, O[1] + 24, String(k), "small mid");
      S("polyline", { points: curve(X.f), class: "whole" }, g);
      const low = X.lowest(t);
      S("polyline", { points: curve((x) => X.rest(t, x)), class: low >= 0 ? "rest good" : "rest" }, g);
      const c = num(3.2 - t * t, 4).replace("−", "-");
      say(says, `$t = ${num(t, 2)}$. The rest is $${num(2 * t, 2)}\\,x^2 - 4x ${c.startsWith("-") ? c : `+ ${c}`}$. ${low >= 0 ? `It is nowhere negative. Its smallest value is about $${num(low, 3)}$.` : "Somewhere it is negative."}`);
    };
    box.append(slider("$t$", 0.1, 2, 0.01, t, (x) => ((t = x), draw())), says);
    draw();
  },

  /** Ten signs on a star with five lines. */
  star(box) {
    const svg = picture(box, "0 0 460 450", "A star of five lines with ten signs"), says = line();
    svg.setAttribute("role", "group");
    const tip = (k, r = 170) => [230 + r * Math.sin((k * 2 * Math.PI) / 5), 230 - r * Math.cos((k * 2 * Math.PI) / 5)];
    const ends = X.range(5).map((k) => [tip(k), tip((k + 2) % 5)]);
    const lines = ends.map(([p, q]) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "ray" }, svg));
    const meet = ([[a, b], [c, d]], [[e, f], [g, h]]) => {
      const n = (a - c) * (f - h) - (b - d) * (e - g), t = ((a - e) * (f - h) - (b - f) * (e - g)) / n;
      return [a + t * (c - a), b + t * (d - b)];
    };
    // what a line wants stands beyond its first end
    const marks = X.STAR.map(([, want], k) => {
      const [[a, b], [c, d]] = ends[k], l = Math.hypot(c - a, d - b), [x, y] = [a - ((c - a) / l) * 44, b - ((d - b) / l) * 44], g = group(svg, { class: "wish" });
      S("line", { x1: a, y1: b, x2: x, y2: y, class: "ray tail" }, g);
      S("circle", { cx: x, cy: y, r: 17 }, g);
      write(g, x, y + 8, sign(want), "want");
      return g;
    });
    const draw = boxes(svg, X.PAIRS.map(([i, j]) => meet(ends[i], ends[j])), 19, (p) => `Point where line ${X.PAIRS[p][0] + 1} and line ${X.PAIRS[p][1] + 1} cross`, X.FIRST.star, (s) => {
      X.kept(X.STAR, s).forEach((ok, i) => (marks[i].classList.toggle("ok", ok), lines[i].classList.toggle("ok", ok)));
      say(says, X.tell(X.STAR, s));
    });
    box.append(says);
    draw();
  },
};
