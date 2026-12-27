// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, el, picture, line, buttons, choice, slider, press, grip, focused } from "../draw.js";
import * as X from "./math.js";

const { range } = X;
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const minus = (t) => String(t).replace("-", "−");
/** Draw again, and give the focus back to the thing in the same place. */
const keep = (box, redraw) => {
  const all = () => [...box.querySelectorAll("button,[role=button],input")], at = all().indexOf(focused(box));
  redraw();
  if (at >= 0) all()[at]?.focus({ preventScroll: true });
};
const ringAt = (n, r) => range(n).map((i) => [r * Math.sin((2 * Math.PI * i) / n), -r * Math.cos((2 * Math.PI * i) / n)]);

export const pieces = {
  cloud(box) {
    let P = X.clouds.long.map((p) => [...p]), a = 0.9, seen = { max: false, min: false };
    const says = line(), svg = picture(box, "-200 -140 400 280", "A cloud of points and a line through its centre"), under = S("g", {}, svg);
    const bars = el('<div class="sp-bars"><p>along the line</p><div><i class="sp-long"></i></div><p>from the line</p><div><i class="sp-wide"></i></div></div>');
    const grips = range(8).map((i) => grip(svg, { label: () => `Point ${i + 1}`, cls: "sp-grip", step: 8, at: () => P[i], to: ([x, y]) => ((P[i] = [Math.max(-185, Math.min(185, x)), Math.max(-125, Math.min(125, y))]), draw()) }));
    const draw = () => {
      const m = [0, 1].map((k) => P.reduce((s, p) => s + p[k], 0) / P.length), C = X.centred(P), u = [Math.cos(a), Math.sin(a)];
      under.replaceChildren();
      S("line", { x1: m[0] - 260 * u[0], y1: m[1] - 260 * u[1], x2: m[0] + 260 * u[0], y2: m[1] + 260 * u[1], class: "sp-turn" }, under);
      C.forEach((c, i) => {
        const t = X.dot(c, u);
        S("line", { x1: P[i][0], y1: P[i][1], x2: m[0] + t * u[0], y2: m[1] + t * u[1], class: "sp-fall" }, under);
      });
      S("circle", { cx: m[0], cy: m[1], r: 5, class: "sp-mid" }, under);
      grips.forEach((g) => g.draw());
      const along = X.spread(C, a), wide = X.spread(C, a + Math.PI / 2), top = X.spread(C, X.longest(C)), all = along + wide || 1;
      bars.querySelector(".sp-long").style.width = `${(100 * along) / all}%`;
      bars.querySelector(".sp-wide").style.width = `${(100 * wide) / all}%`;
      const deg = (((a * 180) / Math.PI) % 180).toFixed(0);
      says.textContent = `The line stands at ${deg}°. ${top - along < 0.002 * top ? "In no other position is the first bar longer." : along - (all - top) < 0.002 * top ? "In no other position is the first bar shorter." : `The first bar has ${Math.round((100 * along) / all)} of 100 parts.`}`;
    };
    box.append(slider("Turn the line", 0, 179, 1, 128, (v) => ((a = ((180 - v) * Math.PI) / 180), draw())), says, bars, choice([["long", "A long cloud"], ["round", "A rounder one"], ["bent", "A bent one"]], "long", (k) => ((P = X.clouds[k].map((p) => [...p])), draw())));
    a = (52 * Math.PI) / 180;
    draw();
  },

  jacobi(box) {
    let key = "first", A, n;
    const says = line(), place = el('<div class="sp-table"></div>');
    const load = (k) => ((key = k), (A = X.tables[k]), (n = 0), draw());
    const hit = (i, j) => ((A = X.turnAway(A, i, j)), n++, keep(box, draw));
    const show = (x) => (Math.abs(x) < 0.005 ? "0" : minus(x.toFixed(2).replace(/\.?0+$/, "")));
    const draw = () => {
      const top = Math.max(...A.flat().map(Math.abs)), S0 = X.beside(A);
      place.replaceChildren(...A.flatMap((r, i) => r.map((x, j) => {
        const on = i !== j && Math.abs(x) >= 0.005, b = el(on ? '<button type="button"></button>' : "<span></span>");
        b.className = `sp-cell${i === j ? " sp-dia" : on ? "" : " sp-nil"}`;
        b.style.setProperty("--w", `${Math.round((60 * Math.abs(x)) / top)}%`);
        b.textContent = show(x);
        if (on) b.setAttribute("aria-label", `Row ${i + 1}, column ${j + 1}: ${show(x)}`), b.addEventListener("click", () => hit(Math.min(i, j), Math.max(i, j)));
        return b;
      })));
      const all = A.every((r, i) => r.every((x, j) => i === j || Math.abs(x) < 0.005));
      says.textContent = `${n ? `After ${many(n, "turn", "turns")} the` : "The"} squares beside the diagonal have the sum ${S0 < 0.005 ? (S0 ? "less than 0.01" : "0") : S0.toFixed(2)}. ${all ? "Rounded, only the diagonal is left." : ""}`;
      tools.children[0].disabled = all;
    };
    const tools = buttons([["Press the largest", () => hit(...X.largest(A))], ["Begin again", () => load(key)]]);
    box.append(says, place, tools, choice([["first", "A table"], ["ones", "Only ones"], ["path", "Three pairs of ones"]], key, load));
    load(key);
  },

  ball(box) {
    const R = 130, says = line(), svg = picture(box, "-165 -165 330 330", "The ball of directions, with the way of the spin"), under = S("g", {}, svg);
    // the ball is seen from a corner: rows are right, up, towards the eye, in the axes 1, 2, 3
    const unit = (v) => v.map((x) => x / Math.hypot(...v)), eye = unit([0.75, 1, 0.62]), up = unit([0, 0, 1].map((x, i) => x - eye[2] * eye[i])), right = [up[1] * eye[2] - up[2] * eye[1], up[2] * eye[0] - up[0] * eye[2], up[0] * eye[1] - up[1] * eye[0]];
    const flat = (L) => [R * X.dot(L, right), -R * X.dot(L, up), X.dot(L, eye)];
    let L = unit([0.97, 0.2, 0.18]);
    const g = grip(svg, { label: () => "Direction of the spin", cls: "sp-grip", step: 5, at: () => flat(L).slice(0, 2), to: ([x, y]) => {
      const l = Math.hypot(x, y), k = l > 0.97 * R ? (0.97 * R) / l : 1, a = (x * k) / R, b = (-y * k) / R, c = Math.sqrt(1 - a * a - b * b);
      L = unit(range(3).map((i) => a * right[i] + b * up[i] + c * eye[i]));
      draw();
    } });
    const draw = () => {
      under.replaceChildren();
      S("circle", { r: R, class: "sp-ball" }, under);
      const W = X.way(L), path = (front) => { let d = "", pen = false; W.forEach((p) => { const [x, y, z] = flat(p); if (z >= 0 === front) (d += `${pen ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`), (pen = true); else pen = false; }); return d; };
      const axes = (front) => range(3).forEach((i) => [1, -1].forEach((s) => {
        const e = [0, 0, 0];
        e[i] = s;
        const [x, y, z] = flat(e);
        if (z >= 0 !== front) return;
        S("circle", { cx: x, cy: y, r: front ? 6 : 4, class: front ? "sp-pole" : "sp-pole sp-back" }, under);
        S("text", { x: x * 1.0 + 9, y: y - 9, class: front ? "sp-name" : "sp-name sp-back" }, under).textContent = i + 1;
      }));
      S("path", { d: path(false), class: "sp-way sp-back" }, under);
      axes(false);
      S("path", { d: path(true), class: "sp-way" }, under);
      axes(true);
      g.draw();
      const far = Math.max(...W.map((p) => X.angle(L, p))), i = [0, 1, 2].reduce((a, b) => (Math.abs(L[b]) > Math.abs(L[a]) ? b : a));
      const from = X.angle(L, range(3).map((k) => (k === i ? Math.sign(L[i]) : 0)));
      says.textContent = from < 0.7 ? `The spin begins on axis ${i + 1} and stays there.` : `It begins ${from.toFixed(0)}° away from axis ${i + 1}, and on its way it gets as far as ${far.toFixed(0)}° from where it began.${far > 150 ? " The book turns over." : ""}`;
    };
    const set = (v) => () => ((L = unit(v)), draw());
    box.append(says, buttons([["Near axis 1", set([1, 0.09, 0.09])], ["Near axis 2", set([0.09, 1, 0.05])], ["Near axis 3", set([0.09, 0.09, 1])]]), el('<p class="quiet">Axis 1 runs along the back of the book, axis 2 from the back to the open side, axis 3 through the covers. What lies behind the ball is pale.</p>'));
    draw();
  },

  friends(box) {
    let n = 5, lines = new Set(["0,1", "1,2"]), from = null;
    const names = ["Ann", "Bo", "Cy", "Di", "Ed", "Flo", "Gus"], says = line(), place = el('<div class="sp-party"></div>');
    const hit = (i) => {
      if (from == null) from = i;
      else {
        const k = [Math.min(from, i), Math.max(from, i)].join();
        if (from !== i) lines.has(k) ? lines.delete(k) : lines.add(k);
        from = null;
      }
      keep(box, draw);
    };
    const draw = () => {
      const at = ringAt(n, 105), A = X.net(n, [...lines].map((l) => l.split(",").map(Number))), svg = S("svg", { viewBox: "-160 -140 320 280", role: "group", "aria-label": "The guests" });
      for (const l of lines) { const [a, b] = l.split(",").map(Number); S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: "sp-line" }, svg); }
      at.forEach(([x, y], i) => {
        const g = S("g", { transform: `translate(${x} ${y})`, class: `sp-guest${from === i ? " sp-held" : ""}` }, svg);
        S("circle", { r: 24 }, g);
        S("text", { "text-anchor": "middle", dy: ".35em" }, g).textContent = names[i];
        press(g, names[i], () => hit(i));
      });
      place.replaceChildren(svg);
      const pairs = range(n).flatMap((a) => range(a).map((b) => X.common(A, a, b))), none = pairs.filter((c) => c === 0).length, more = pairs.filter((c) => c > 1).length;
      says.textContent = from != null ? `${names[from]} and who else?` : none + more === 0 ? `Any two of the ${n} have exactly one common friend.` : `Of the ${pairs.length} pairs, ${pairs.length - none - more} ${pairs.length - none - more === 1 ? "has" : "have"} exactly one common friend, ${none} ${none === 1 ? "has" : "have"} none, and ${more} ${more === 1 ? "has" : "have"} several.`;
    };
    box.append(says, place, choice([3, 4, 5, 6, 7].map((k) => [k, String(k)]), n, (k) => ((n = k), (from = null), (lines = new Set([...lines].filter((l) => +l.split(",")[1] < k))), draw())), buttons([["Nobody knows anybody", () => ((lines = new Set()), (from = null), draw())]]));
    draw();
  },

  cube(box) {
    let n = 3, on = Array(8).fill(0);
    const says = line(), place = el('<div class="sp-cube"></div>');
    const at = (k) => {
      const [a, b, c, d] = range(4).map((i) => (k >> i) & 1);
      if (n === 3) return [-75 + 110 * a + 50 * c, 75 - 110 * b - 50 * c];
      return [-140 + 82 * a + 40 * c + 165 * d, 118 - 82 * b - 40 * c - 88 * d];
    };
    const hit = (k) => ((on[k] ^= 1), keep(box, draw));
    const draw = () => {
      const svg = S("svg", { viewBox: n === 3 ? "-160 -120 320 230" : "-175 -125 350 275", role: "group", "aria-label": `The cube in ${n} dimensions` }), near = X.near(n, on), N = 2 ** n;
      X.cube(n).forEach((l, a) => l.forEach((b) => a < b && S("line", { x1: at(a)[0], y1: at(a)[1], x2: at(b)[0], y2: at(b)[1], class: `sp-line${on[a] && on[b] ? " sp-both" : ""}` }, svg)));
      range(N).forEach((k) => {
        const g = S("g", { transform: `translate(${at(k)})`, class: `sp-corner${on[k] ? " sp-on" : ""}` }, svg);
        S("circle", { r: 14 }, g);
        if (on[k]) S("text", { "text-anchor": "middle", dy: ".35em" }, g).textContent = near[k];
        press(g, `Corner ${k + 1}${on[k] ? `, chosen, ${near[k]} chosen neighbours` : ""}`, () => hit(k));
      });
      place.replaceChildren(svg);
      const c = on.reduce((s, x) => s + x, 0), top = Math.max(...near);
      says.textContent = c === 0 ? `Choose at least ${N / 2 + 1} of the ${N} corners.` : `${many(c, "corner is", "corners are")} chosen, ${c > N / 2 ? "more than half" : c === N / 2 ? "exactly half" : "less than half"}. The largest number is ${top}.`;
    };
    const load = (k) => ((n = k), (on = Array(2 ** k).fill(0)), draw());
    box.append(says, place, choice([[3, "Three dimensions"], [4, "Four dimensions"]], n, load), buttons([["Choose none", () => load(n)]]));
    draw();
  },

  drawing(box) {
    let key = "grid", G, L, d, k;
    const says = line(), svg = picture(box, "-200 -170 400 340", "A net that is being drawn");
    const load = (x) => ((key = x), (G = X.nets[x]), (L = X.laplace(G)), (d = X.scatter(G.n)), (k = 0), draw());
    const go = (m) => {
      for (let i = 0; i < m; i++) d = X.step(L, d);
      k += m;
      draw();
    };
    const draw = () => {
      svg.replaceChildren();
      const r = Math.max(...d[0].map(Math.abs)) / 175, q = Math.max(...d[1].map(Math.abs)) / 150, f = 1 / Math.max(r, q), at = d[0].map((x, i) => [f * x, f * d[1][i]]);
      G.lines.forEach(([a, b]) => S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: "sp-line" }, svg));
      at.forEach(([x, y]) => S("circle", { cx: x, cy: y, r: 6, class: "sp-dot" }, svg));
      says.textContent = `${k ? `After ${many(k, "step", "steps")} the` : "The"} squares of the lengths of the lines have the sum ${X.lengths(L, d).toFixed(3)}.`;
    };
    box.append(says, buttons([["One step", () => go(1)], ["Ten steps", () => go(10)], ["A hundred", () => go(100)], ["Scatter", () => load(key)]]), choice(Object.entries(X.nets).map(([v, g]) => [v, g.name]), key, load));
    load(key);
  },

  touch(box) {
    let e = 0;
    const says = line(), row = el('<div class="sp-two"></div>');
    const left = S("svg", { viewBox: "-150 -150 300 300", role: "img", "aria-label": "The numbers of the table without symmetry, in the complex plane" }), right = S("svg", { viewBox: "-150 -150 300 300", role: "img", "aria-label": "The numbers of the symmetrical table, on the line of real numbers" });
    row.append(left, right);
    const calm = X.numbers(X.pathTable(8));
    const draw = () => {
      const eps = e ? 10 ** (e - 17) : 0;
      left.replaceChildren();
      right.replaceChildren();
      for (const s of [left, right]) S("line", { x1: -148, y1: 0, x2: 148, y2: 0, class: "sp-axis" }, s);
      S("line", { x1: 0, y1: -148, x2: 0, y2: 148, class: "sp-axis" }, left);
      const tick = (s, x, t) => (S("line", { x1: x, y1: -6, x2: x, y2: 6, class: "sp-axis" }, s), (S("text", { x, y: 38, "text-anchor": "middle", class: "sp-tick" }, s).textContent = t));
      tick(left, 130, "1"), tick(left, -130, "−1");
      for (const t of [-2, -1, 1, 2]) tick(right, 65 * t, minus(t));
      S("line", { x1: 0, y1: -16, x2: 0, y2: 16, class: "sp-was" }, left);
      X.roots(eps).forEach(([a, b]) => S("circle", { cx: 130 * a, cy: -130 * b, r: 7, class: "sp-dot" }, left));
      const now = X.numbers(X.pathTable(8, eps));
      calm.forEach((x) => S("line", { x1: 65 * x, y1: -16, x2: 65 * x, y2: 16, class: "sp-was" }, right));
      now.forEach((x) => S("circle", { cx: 65 * x, cy: 0, r: 7, class: "sp-dot" }, right));
      const small = (x) => (x >= 1e-3 ? x.toFixed(3) : "less than 0.001");
      says.textContent = e ? `The touch is ${e === 17 ? "1" : e >= 15 ? eps.toFixed(17 - e) : `1 divided by a 1 with ${17 - e} zeros`}. Without the symmetry the numbers have moved by ${(eps ** (1 / 8)).toFixed(3)}. With it none has moved by more than ${small(Math.max(...now.map((x, i) => Math.abs(x - calm[i]))))}${eps >= 1e-3 ? "" : ""}.`.replace("more than less than", "as much as") : "Nothing has been touched yet.";
    };
    box.append(slider("The touch", 0, 17, 1, 0, (v) => ((e = v), draw())), says, row);
    draw();
  },
};
