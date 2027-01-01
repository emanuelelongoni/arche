// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, press, grip, inline, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
/** Draw again, and give the focus back to the thing with the same name. */
const keep = (node, redraw) => {
  const now = focused(node), name = node.contains(now) && now.getAttribute("aria-label");
  redraw();
  if (name) [...node.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const keys = (act) => {
  const pad = el('<div class="keys" role="group" aria-label="Digits"></div>');
  for (let d = 0; d < 10; d++) {
    const b = el(`<button type="button" aria-label="Digit ${d}">${d}</button>`);
    b.addEventListener("click", () => act(d));
    pad.append(b);
  }
  return pad;
};
const says = (node, words) => (node.innerHTML = inline(words));
const pick = (table, first, act) => choice(Object.entries(table).map(([k, v]) => [k, v.name ?? v]), first, act);
/** An arrow from p to q, a little bent, that ends before the dot at q. */
const arrow = (parent, p, q, r, bend, cls) => {
  const d = [q[0] - p[0], q[1] - p[1]], l = Math.hypot(...d) || 1, n = [-d[1] / l, d[0] / l], k = l < 60 ? 0.42 : 0.36;
  // the bend goes towards the middle of the circle, past the numbers between p and q
  const c = [0, 1].map((i) => (p[i] + q[i]) * k + n[i] * bend);
  const u = [q[0] - c[0], q[1] - c[1]], m = Math.hypot(...u) || 1, e = [q[0] - (u[0] / m) * r, q[1] - (u[1] / m) * r], a = Math.atan2(u[1], u[0]);
  S("path", { d: `M${p}Q${c} ${e}`, class: cls }, parent);
  tip(parent, e, a, cls.includes("open") ? "tip tip--open" : "tip");
};
const tip = (parent, e, a, cls) => {
  const at = (s, t) => `${(e[0] + s * Math.cos(a) - t * Math.sin(a)).toFixed(1)} ${(e[1] + s * Math.sin(a) + t * Math.cos(a)).toFixed(1)}`;
  S("path", { d: `M${at(0, 0)}L${at(-13, 6)}L${at(-13, -6)}Z`, class: cls }, parent);
};

export const pieces = {
  pen(box) {
    const row = el('<p class="pen__row" aria-live="polite"></p>'), words = line();
    let wish = "fraction", digits = [], who = [], turns = 0, fresh = 0;
    const draw = () => {
      const from = Math.max(0, digits.length - 24);
      row.innerHTML = `<span>0.${from ? " … " : ""}</span>${digits.slice(from).map((d, i) => `<span class="${who[from + i] ? "pen__mine" : "pen__yours"}">${d}</span>`).join("")}<span class="pen__next"> </span>`;
      says(words, digits.length > 300 ? "Enough for one sitting. The game would go on like this for ever." : fresh ? "Hand over the pen when you are ready." : X.penWords(wish, digits, turns));
    };
    const write = (d) => digits.length <= 300 && (digits.push(d), who.push(0), fresh++, draw());
    const hand = () => {
      if (!fresh) return says(words, "Write at least one digit first.");
      for (const d of X.reply(wish, digits)) digits.push(d), who.push(1);
      turns++, (fresh = 0), draw();
    };
    const start = () => ((digits = []), (who = []), (turns = 0), (fresh = 0), draw());
    box.append(el('<p class="quiet">You wish for a number that is, or has:</p>'), pick(X.wishes, wish, (w) => ((wish = w), start())), row, words, keys(write), buttons([["Hand over the pen", hand], ["Begin again", start]]), el('<p class="quiet"><span class="pen__yours">your digits</span> <span class="pen__mine">my digits</span></p>'));
    start();
  },

  zoom(box) {
    const row = el('<p class="pen__row" aria-live="polite"></p>'), words = line(), grid = el('<div class="zoom__grid" role="group" aria-label="The next digit"></div>');
    let set = "seven", d = [];
    const draw = () => {
      row.innerHTML = `<span>0.${d.length > 22 ? " … " : ""}</span>${d.slice(-22).map((x) => `<span class="pen__yours">${x}</span>`).join("")}<span class="pen__next"> </span>`;
      says(words, X.zoomWords(set, d));
      const now = X.sets[set].state(d);
      [...grid.children].forEach((b, x) => (b.className = `zoom__box zoom__box--${now === "out" ? "out" : X.sets[set].state([...d, x])}`));
    };
    for (let x = 0; x < 10; x++) {
      const b = el(`<button type="button" aria-label="Go on with ${x}">${x}</button>`);
      b.addEventListener("click", () => d.length < X.DEEP && (d.push(x), draw()));
      grid.append(b);
    }
    const start = () => ((d = []), draw());
    box.append(pick(X.sets, set, (s) => ((set = s), start())), row, words, grid, buttons([["One digit back", () => (d.pop(), draw())], ["Begin again", start]]));
    start();
  },

  plan(box) {
    const row = el('<ol class="plan__row" aria-label="Your row, and what the plan would have said"></ol>'), words = line();
    let plan = "last", d = [];
    const draw = () => {
      const f = X.followed(plan, d);
      row.replaceChildren(
        ...d.map((x, i) => {
          const said = X.plans[plan].says(d.slice(0, i + 1)).join("");
          return el(`<li class="plan__at plan__at--${f[i]}"><b>${x}</b><span>${said.length > 3 ? `${said.slice(0, 3)}…` : said}</span></li>`);
        }),
      );
      says(words, X.planWords(plan, d));
    };
    const start = () => ((d = []), draw());
    box.append(el('<p class="quiet">The plan writes:</p>'), pick(X.plans, plan, (p) => ((plan = p), draw())), row, words, keys((x) => d.length < 14 && (d.push(x), draw())), buttons([["One digit back", () => (d.pop(), draw())], ["Begin again", start]]), el('<p class="quiet">Large: your digit. Small: what the plan would write next, three digits at most. Gold: your row went on with the whole answer. Dotted: too few digits to tell. Solid grey: it went on differently.</p>'));
    start();
  },

  cycles(box) {
    const svg = picture(box, "-250 -250 500 500", "Numbers on a circle, and arrows between them"), words = line(), N = 24;
    const place = (n) => [Math.sin((2 * Math.PI * (n - 1)) / N) * 205, -Math.cos((2 * Math.PI * (n - 1)) / N) * 205];
    let to = new Map(), from = 0, turn = 1, drawn = 0, note = "";
    const arrived = (n) => [...to.values()].includes(n);
    const go = (n) => {
      note = "";
      if (!from) to.has(n) ? (note = `An arrow leaves $${n}$ already. `) : (from = n);
      else if (arrived(n)) (note = `An arrow arrives at $${n}$ already. `), (from = 0);
      else to.set(from, n), (from = 0), drawn++;
      keep(svg, draw);
    };
    const draw = () => {
      svg.replaceChildren();
      const { rings, chains } = X.walks(to), open = new Set(chains.flat());
      for (const [a, b] of to) {
        const cls = open.has(a) ? "arrow arrow--open" : "arrow";
        if (a === b) {
          const [x, y] = place(a).map((v) => v * 1.0), u = [x / 205, y / 205], c = [x + u[0] * 26, y + u[1] * 26];
          S("circle", { cx: c[0], cy: c[1], r: 12, class: cls }, svg);
        } else arrow(svg, place(a), place(b), 19, 14, cls);
      }
      for (let n = 1; n <= N; n++) {
        const g = S("g", {}, svg), p = place(n);
        dot(g, p, 25, "far"), dot(g, p, 17, n === from ? "node node--from" : to.has(n) || arrived(n) ? "node node--used" : "node"), text(g, [p[0], p[1] + 6], n === from ? "node__num node__num--on" : "node__num", n);
        press(g, `Number ${n}`, () => go(n));
      }
      const touched = [...Array(N).keys()].every((i) => to.has(i + 1) || arrived(i + 1));
      says(words, `${note}${from ? `The arrow from $${from}$ goes to which number?` : `${X.arrowWords(to)} ${to.size === N ? "Every number of the picture is taken. Think of infinitely many others." : touched ? "Every number has been touched. You can still join free ends, or hand over, and I close the chains." : chains.length ? "Hand over when you like." : turn > 1 ? "I have closed everything, and added new rings as far as there was room." : "Draw some arrows."}`}`);
      note = "";
    };
    const hand = () => {
      if (!drawn) return says(words, "Draw at least one arrow first.");
      (from = 0), (to = X.myArrows(to, turn, N)), turn++, (drawn = 0), draw();
    };
    const start = () => ((to = new Map()), (from = 0), (turn = 1), (drawn = 0), draw());
    box.append(side(words, buttons([["Hand over", hand], ["Begin again", start]])));
    start();
  },

  same(box) {
    const words = line(), pair = el('<div class="same__pair"></div>'), table = el('<p class="same__list"></p>');
    box.append(words, pair, table);
    const sides = ["digits", "primes"], start = [X.firstPoints("digits", 12), X.firstPoints("primes", 12)], C = 170;
    const svgs = sides.map((s) => {
      const d = el(`<div><p class="quiet">${s === "digits" ? "Digits" : "Primes"}</p></div>`);
      pair.append(d);
      return picture(d, "-225 -225 450 450", s === "digits" ? "The drawing with the digits" : "The drawing with the primes");
    });
    let pairs = [];
    const draw = (note) => {
      sides.forEach((s, k) => {
        const svg = svgs[k], mine = pairs.map((p) => p[k]), rest = start[k].filter((x) => !mine.includes(x));
        svg.replaceChildren();
        const at = (i) => [Math.sin((2 * Math.PI * i) / 7) * 100, -Math.cos((2 * Math.PI * i) / 7) * 100];
        mine.forEach((a, i) => mine.forEach((b, j) => j < i && X.drawings[s].joined(a, b) && S("line", { x1: at(i)[0], y1: at(i)[1], x2: at(j)[0], y2: at(j)[1], class: "same__line" }, svg)));
        mine.forEach((a, i) => (dot(svg, at(i), 30, "same__dot"), text(svg, [at(i)[0], at(i)[1] + 7], a > 9999 ? "same__num same__num--long" : "same__num", a)));
        rest.forEach((x, i) => {
          const t = (2 * Math.PI * i) / rest.length, p = [Math.sin(t) * (C + 27), -Math.cos(t) * (C + 27)], g = S("g", {}, svg);
          dot(g, p, 24, "node"), text(g, [p[0], p[1] + 6], "node__num", x);
          press(g, `${s === "digits" ? "Number" : "Prime"} ${x}`, () => take(k, x));
        });
      });
      says(words, note ?? (pairs.length === 7 ? "Seven pairs, and the same lines on both sides. One could go on for ever." : pairs.length ? `$${pairs.at(-1)[0]}$ and $${pairs.at(-1)[1]}$ are partners. Lines go with lines.` : "Press any point, on either side."));
      table.textContent = pairs.length ? pairs.map((p) => `${p[0]} and ${p[1]}`).join(", ") : " ";
    };
    const take = (k, x) => {
      if (pairs.length === 7) return draw("Seven pairs are enough for this picture. Begin again, if you like.");
      const y = X.partner(pairs, sides[k], x);
      if (y === null) return draw("There is a partner, but it is a very large number. Take another point.");
      pairs.push(k ? [y, x] : [x, y]), keep(svgs[k], draw);
    };
    box.append(buttons([["Begin again", () => ((pairs = []), draw())]]));
    draw();
  },

  series(box) {
    // The curves stay below 1.46 in size, so that with the margin everything fits into the picture.
    const UNIT = 158;
    const svg = picture(box, "-40 -250 760 500", "Your curve and the sum of the series"), words = line(), px = (x) => x * 660, py = (y) => -y * UNIT;
    const { at, wt } = X.points(2400);
    let h = [0.5, 0.8, 0.3, -0.4, 0], s = at.map(() => 0), m = 0, stages = [];
    const path = (cls) => S("path", { class: cls }, svg);
    S("line", { x1: 0, x2: 660, y1: 0, y2: 0, class: "axis" }, svg);
    const band = path("series__band"), mine = path("series__mine"), sum = path("series__sum");
    const d = (xs, ys) => `M${xs.map((x, i) => `${px(x).toFixed(1)} ${py(ys[i]).toFixed(1)}`).join("L")}`;
    const thin = at.map((_, i) => i).filter((i) => i % 4 === 0 || i === at.length - 1), few = (v) => thin.map((i) => v[i]);
    const grips = h.map((_, i) => grip(svg, { label: () => `Height at ${(i + 1) / 5}: ${h[i].toFixed(2)}`, cls: "series__grip", step: 10, at: () => [px((i + 1) / 5), py(h[i])], to: ([, y]) => ((h[i] = Math.max(-1, Math.min(1, -y / UNIT))), draw(), tell("Let the series follow this curve.")) }));
    const tell = (w) => says(words, w);
    const draw = () => {
      const f = X.curve(h), up = X.xs.map((x) => f(x) + X.EPS), down = X.xs.map((x) => f(x) - X.EPS);
      mine.setAttribute("d", d(X.xs, X.xs.map(f)));
      band.setAttribute("d", `${d([...X.xs, ...[...X.xs].reverse()], [...up, ...down.reverse()])}Z`);
      sum.setAttribute("d", d(few(at), few(s)));
      grips.forEach((g) => g.draw());
    };
    const go = () => {
      const r = X.follow(at, wt, s, at.map(X.curve(h)), m, X.EPS, X.MOST);
      if (!r) return tell(X.seriesWords(stages, true));
      if (r.m > m) stages.push([m + 1, r.m]);
      (s = r.sum), (m = r.m), draw(), tell(X.seriesWords(stages));
    };
    const start = () => ((s = at.map(() => 0)), (m = 0), (stages = []), draw(), tell(X.seriesWords(stages)));
    box.append(side(words, buttons([["Follow the curve", go], ["Begin again", start]]), el('<p class="quiet"><span class="key key--mine"></span> your curve, with a margin of $\\frac1{10}$ <span class="key key--sum"></span> the sum of the series</p>'.replace(/\$([^$]+)\$/, (t) => inline(t)))));
    start();
  },

  cut(box) {
    const svg = picture(box, "-10 -70 1020 140", "A stick with pieces and gaps"), words = line();
    let list, part = 0.6;
    const act = (g) => {
      if (part === 1) return says(words, X.cutWords(list, true));
      const old = list, full = list.length >= X.LIMIT;
      if (!full) list = X.lay(list, g, part);
      keep(svg, () => draw(full ? "full" : old === list ? "narrow" : ""));
    };
    const draw = (why, thin) => {
      svg.replaceChildren();
      S("line", { x1: 0, x2: 1000, y1: 0, y2: 0, class: "cut__rest" }, svg);
      for (const [a, b] of list) S("rect", { x: a * 1000, width: (b - a) * 1000, y: -24, height: 48, class: "cut__piece" }, svg);
      const all = X.gaps(list);
      // of very narrow gaps only the widest can be pressed
      const widest = [...all.keys()].sort((i, j) => all[j][1] - all[j][0] - all[i][1] + all[i][0]).slice(0, 8);
      widest.sort((i, j) => i - j).forEach((i, k) => {
        const [a, b] = all[i], mid = (a + b) * 500, w = Math.max(26, (b - a) * 1000), g = S("g", {}, svg);
        // the places to press do not overlap: two neighbours meet in the middle of what lies between the gaps
        const from = k ? (all[widest[k - 1]][1] + a) * 500 : -Infinity, to = k + 1 < widest.length ? (b + all[widest[k + 1]][0]) * 500 : Infinity;
        const x = Math.max(mid - w / 2, from), end = Math.min(mid + w / 2, to);
        S("rect", { x, width: end - x, y: -50, height: 100, class: "cut__far" }, g);
        press(g, `Gap ${i + 1} of ${all.length}`, () => act(i));
      });
      says(words, X.cutWords(list, false, why, thin));
    };
    const start = () => ((list = X.firstPieces), draw());
    const kinds = choice([[0.6, "a piece in the middle"], [0.96, "nearly the whole gap"], [1, "from end to end"]], part, (p) => (part = p));
    box.append(side(words, el('<p class="quiet">Lay into the gap that I press:</p>'), kinds, buttons([["Into every gap", () => {
      if (part === 1) return says(words, X.cutWords(list, true));
      const all = X.layAll(list, part);
      list = all.list;
      draw(all.why, all.thin);
    }], ["Begin again", start]]), el('<p class="quiet">The narrowest pieces and gaps cannot be seen in the picture. Count on the words.</p>')));
    start();
  },
};
