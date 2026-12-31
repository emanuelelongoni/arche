// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused, inline } from "../draw.js";
import * as X from "./math.js";

const range = (n) => Array.from({ length: n }, (_, i) => i);
const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, [p, q], cls) => S("line", { x1: p[0].toFixed(1), y1: p[1].toFixed(1), x2: q[0].toFixed(1), y2: q[1].toFixed(1), class: cls }, parent);
/** A bent line, so that several on one straight line can be told apart. */
const arc = (parent, [a, b], [c, d]) => S("path", { d: `M${a.toFixed(1)} ${b.toFixed(1)}Q${((a + c) / 2 + (d - b) * 0.45).toFixed(1)} ${((b + d) / 2 - (c - a) * 0.45).toFixed(1)} ${c.toFixed(1)} ${d.toFixed(1)}`, class: "spread__line stages__arc" }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const say = (node, words) => (node.innerHTML = inline(words));
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const minus = (x) => `${x}`.replace("-", "−");
const round = (n, i, r, start = -90) => { const a = ((start + (360 * i) / n) * Math.PI) / 180; return [r * Math.cos(a), r * Math.sin(a)]; };
/** r^2s with a raised 2, as text in a picture. */
const power = (node, w) => {
  let up = false;
  for (const c of w.match(/\^\d|[^^]/g)) {
    const raised = c.length === 2, t = S("tspan", raised ? { dy: -7, "font-size": 14 } : up ? { dy: 7 } : {}, node);
    t.textContent = c.slice(-1), up = raised;
  }
};
const terms = (list) => { const some = list.filter(([c]) => c); return `$${some.map(([c, z], i) => `${c < 0 ? "-" : i ? "+" : ""}${z && Math.abs(c) === 1 ? "" : Math.abs(c)}${z}`).join(" ") || "0"}$`; };

const board = (box, g, sides) => {
  let pairs = [], first, both = false;
  const svg = picture(box, "-200 -200 400 400", "The elements of a group as places"), says = line(), quiet = el('<p class="quiet" aria-live="polite"></p>');
  const draw = () => {
    const n = g.names.length, c = X.spread(g, pairs, both);
    svg.replaceChildren();
    for (const a of range(n)) for (const b of range(a)) if (c[a] === c[b]) seg(svg, [round(n, a, 140), round(n, b, 140)], "spread__line");
    for (const i of range(n)) {
      const e = S("g", {}, svg), [x, y] = round(n, i, 140);
      dot(e, [x, y], 34, `class--${c[i]}${first === i ? " spread__first" : ""}`);
      power(S("text", { x: x.toFixed(1), y: (y + 7).toFixed(1), class: "spread__name" }, e), g.names[i]);
      press(e, `Place ${g.names[i]}`, () => { if (first === undefined) first = i; else { if (first !== i) pairs.push([first, i]); first = undefined; } keep(svg, draw); });
    }
    say(says, X.saysSpread(c));
    say(quiet, first === undefined ? "Press two places to make them alike." : `$${g.names[first]}$ is chosen. Now a second one.`);
  };
  const fresh = () => ((pairs = []), (first = undefined), draw());
  box.append(side(choice(X.groups.map((v) => [v, v.name]), g, (v) => ((g = v), fresh())), ...(sides ? [choice([[false, "From the left"], [true, "From both sides"]], both, (v) => ((both = v), draw()))] : []), says, quiet, buttons([["Begin again", fresh]])));
  draw();
};

export const pieces = {
  lamps(box) {
    let p = [...X.lamps], on = [];
    const says = line(), top = el('<div class="lamps__row"></div>'), below = el('<div class="lamps__row lamps__row--out"></div>'), factors = el('<div class="buttons lamps__factors"></div>');
    const draw = () => {
      const values = range(8).slice(1).filter((a) => p.includes(a));
      on = on.filter((a) => values.includes(a));
      top.replaceChildren(...p.map((v, i) => { const b = el(`<button type="button" aria-label="Lamp ${i + 1}">${v}</button>`); b.addEventListener("click", () => { p[i] = (v % 7) + 1; keep(box, draw); }); return b; }));
      factors.replaceChildren(...values.map((a) => { const b = el(`<button type="button" aria-label="Factor p minus ${a}" aria-pressed="${on.includes(a)}">${inline(`$p - ${a}$`)}</button>`); b.addEventListener("click", () => { on = on.includes(a) ? on.filter((x) => x !== a) : [...on, a]; keep(box, draw); }); return b; }));
      below.replaceChildren(...X.product(p, on).map((v) => { const s = el(`<span>${minus(v)}</span>`); s.classList.toggle("lamps__dark", !v); return s; }));
      say(says, X.saysLamps(p, on));
    };
    box.append(side(el(`<p class="quiet">${inline("The row $p$")}</p>`), top, factors, says, el('<p class="quiet">The product</p>'), below));
    draw();
  },

  chord(box) {
    let p = range(12).map((i) => +[0, 4, 7].includes(i)), k = 2;
    const svg = picture(box, "-200 -200 400 400", "Twelve notes on a clock, inside the shifted chord"), says = line(), quiet = el('<p class="quiet" aria-live="polite"></p>');
    const draw = () => {
      const q = X.shifted(p, k);
      svg.replaceChildren();
      for (const i of range(12)) {
        const both = p[i] && q[i], g = S("g", {}, svg);
        if (both) seg(svg, [round(12, i, 92), round(12, i, 150)], "chord__both");
        dot(g, round(12, i, 158), 25, `chord__note${p[i] ? " chord__note--on" : ""}${both ? " chord__note--both" : ""}`);
        const [x, y] = round(12, i, 158);
        text(g, [x, y + 6], `chord__num${p[i] ? " chord__num--on" : ""}`, i);
        press(g, `Note ${i}`, () => { p[i] = 1 - p[i]; keep(svg, draw); });
        dot(svg, round(12, i, 84), 14, `chord__small${q[i] ? " chord__small--on" : ""}${both ? " chord__note--both" : ""}`);
      }
      say(says, X.saysChord(p, k));
      say(quiet, "Outside the chord, inside the shifted one.");
    };
    const s = slider("Shift by", 1, 11, 1, k, (v) => ((k = v), draw(), show())), many = el('<p class="chord__k"></p>'), show = () => (many.textContent = `Shifted by ${X.many(k, "step")}`);
    box.append(side(says, s, many, quiet));
    draw(), show();
  },

  signs(box) {
    let c = [1, 1, 1, 0];
    const svg = picture(box, "-200 -150 400 300", "Four values at the corners of a rectangle"), says = line(), it = el('<p class="number"></p>');
    const draw = () => {
      const v = X.fourValues(c), k = X.classes(v);
      svg.replaceChildren();
      S("rect", { x: -120, y: -85, width: 240, height: 170, class: "signs__frame" }, svg);
      X.signs.forEach(([s, t], i) => {
        const [x, y] = [t > 0 ? -120 : 120, s > 0 ? -85 : 85];
        S("rect", { x: x - 62, y: y - 36, width: 124, height: 72, rx: 10, class: `class--${k[i]}` }, svg);
        text(svg, [x, y - 6], "signs__value", minus((Math.abs(v[i]) < 5e-4 ? 0 : v[i]).toFixed(3)));
        text(svg, [x, y + 22], "signs__name", `${s > 0 ? "+" : "−"}√2, ${t > 0 ? "+" : "−"}√5`);
      });
      say(it, terms([[c[0], ""], [c[1], "\\sqrt2"], [c[2], "\\sqrt5"], [c[3], "\\sqrt{10}"]]));
      say(says, X.saysFour(v));
    };
    box.append(side(it, says, ...["a", "b", "c", "d"].map((z, i) => slider(["$a$", "$b$, with $\\sqrt2$", "$c$, with $\\sqrt5$", "$d$, with $\\sqrt{10}$"][i], -3, 3, 1, c[i], (x) => ((c[i] = x), draw())))));
    draw();
  },

  spread(box) { board(box, X.groups[0]); },

  sides(box) { board(box, X.groups[1], true); },

  values(box) {
    let c = [2, 1, 1];
    const svg = picture(box, "-200 -200 400 400", "Six values in the complex plane"), says = line(), it = el('<p class="number"></p>');
    const draw = () => {
      const v = X.sixValues(c), k = X.classes(v, X.close), n = X.sizes(k), u = 175 / Math.max(3, ...v.map((p) => Math.hypot(...p)));
      svg.replaceChildren();
      seg(svg, [[-196, 0], [196, 0]], "values__axis"), seg(svg, [[0, -196], [0, 196]], "values__axis");
      const points = n.map((_, i) => v[k.indexOf(i)]).map(([x, y]) => [u * x, -u * y]), { r, at, beside } = X.marks(points);
      points.forEach((p) => dot(svg, p, r, "values__dot"));
      n.forEach((m, i) => text(svg, [at[i][0], at[i][1] + 6], `values__num${beside ? " values__num--beside" : ""}`, m));
      say(it, terms([[c[0], "\\sqrt[3]2"], [c[1], "\\omega\\sqrt[3]2"], [c[2], "\\omega"]]));
      say(says, X.saysSix(v));
    };
    box.append(side(it, says, ...["$a$, with $\\sqrt[3]2$", "$b$, with $\\omega\\sqrt[3]2$", "$c$, with $\\omega$"].map((z, i) => slider(z, -3, 3, 1, c[i], (x) => ((c[i] = x), draw())))));
    draw();
  },

  stages(box) {
    let e = X.equations[0], n = 2, w = 4;
    const svg = picture(box, "-200 -200 400 400", "The roots of an equation in the complex plane"), says = line(), h = el('<p class="stages__h"></p>');
    const draw = () => {
      const r = X.roots(e.f), c = X.grouped(e.f, n, w), u = 165 / Math.max(...r.map((p) => Math.hypot(...p)));
      svg.replaceChildren();
      seg(svg, [[-196, 0], [196, 0]], "values__axis"), seg(svg, [[0, -196], [0, 196]], "values__axis");
      if (X.sizes(c).length < c.length) r.forEach((p, i) => r.forEach((q, j) => j < i && c[i] === c[j] && (r.every((z) => Math.abs(z[1]) < 1e-6) ? arc(svg, [u * p[0], -u * p[1]], [u * q[0], -u * q[1]]) : seg(svg, [[u * p[0], -u * p[1]], [u * q[0], -u * q[1]]], "spread__line"))));
      r.forEach(([x, y], i) => dot(svg, [u * x, -u * y], 14, `class--${c[i]}`));
      say(h, `$h = x^${n}${w ? ` ${w < 0 ? "-" : "+"} ${Math.abs(w) === 1 ? "" : Math.abs(w)}x` : ""}$`);
      say(says, X.saysRoots(c));
    };
    box.append(side(choice(X.equations.map((v) => [v, `$${v.name}$`]), e, (v) => ((e = v), draw())), says, h, choice([[2, "$x^2 + wx$"], [3, "$x^3 + wx$"]], n, (v) => ((n = v), draw())), slider("$w$", -20, 20, 1, w, (v) => ((w = v), draw()))));
    draw();
  },

  limit(box) {
    let g = X.goals[0], n = 1;
    const svg = picture(box, "-20 -10 440 260", "A goal and what is calculated from the cosine"), says = line();
    const draw = () => {
      const c = X.cosines(g.f, n), xs = range(201).map((i) => (2 * Math.PI * i) / 200), top = g === X.goals[1] ? 3.6 : 1.3, low = g === X.goals[1] ? -0.4 : -1.3;
      const path = (f) => xs.map((x, i) => `${i ? "L" : "M"}${((400 * x) / (2 * Math.PI)).toFixed(1)} ${(240 - (240 * (f(x) - low)) / (top - low)).toFixed(1)}`).join("");
      svg.replaceChildren();
      const y0 = 240 + (240 * low) / (top - low);
      seg(svg, [[0, y0], [400, y0]], "values__axis"), seg(svg, [[200, 0], [200, 240]], "limit__fold");
      S("path", { d: path(g.f), class: "limit__goal" }, svg), S("path", { d: path((x) => X.sum(c, x)), class: "limit__made" }, svg);
      say(says, `With powers of $\\cos x$ up to ${n} the largest error of this curve is about ${X.error(g.f, c).toFixed(3)}.`);
    };
    box.append(side(choice(X.goals.map((v) => [v, `$${v.name}$`]), g, (v) => ((g = v), draw())), says, slider("$n$", 1, 40, 1, n, (v) => ((n = v), draw()))));
    draw();
  },
};
