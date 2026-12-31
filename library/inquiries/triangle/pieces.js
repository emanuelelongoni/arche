// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, inline, S, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const TAU = 2 * Math.PI;
const say = (node, words) => (node.innerHTML = inline(words));
const seg = (parent, a, b, cls) => S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const sign = (parent, [x, y], s) => (S("text", { x, y, class: "sign", "text-anchor": "middle", "dominant-baseline": "central" }, parent).textContent = s);
const path = (pts, close) => "M" + pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L") + (close ? "Z" : "");
const draw = (parent, pts, cls, close = true) => S("path", { d: path(pts, close), class: cls }, parent);
const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
/** Points of the plane into the picture, with `k` units of the picture for 1. */
const plane = (k, ox = 0, oy = 0) => Object.assign(([x, y]) => [ox + k * x, oy - k * y], { back: ([x, y]) => [(x - ox) / k, (oy - y) / k] });
const names = (parent, at, tri, far = 1.13, letters = "ABC") => {
  const m = X.by(1 / 3, tri.reduce(X.add));
  tri.forEach((p, i) => { const d = X.sub(p, m), l = X.len(d) || 1; sign(parent, at(X.add(p, X.by((far - 1) / l, d))), letters[i]); });
};
/** Two pictures side by side, each with a line below. */
const pair = (box, left, right, a, b) => {
  const row = el(`<div class="two"><div></div><div></div></div>`);
  box.append(row);
  const out = [[left, a], [right, b]].map(([name, p], i) => { const svg = picture(row.children[i], "-300 -300 600 600", name); row.children[i].append(el(`<p>${p}</p>`)); return svg; });
  return out;
};
const ON = plane(250, 0, 60);
/** So close to a right angle the drawing of the feet stops. */
const NEAR = 1e-7;
/** So many decimals that no angle looks like 0, 90 or 180 that is not. */
const fine = (s, d) => { while (d < 13 && s.some((x) => [0, 90, 180].some((b) => x !== b && Number(x.toFixed(d)) === b))) d++; return d; };
/** The word before angles that are rounded. */
const about = (s, d) => (s.some((x) => Math.abs(Number(x.toFixed(d)) - x) > 1e-9) ? "about " : "");
/** An angle with all its decimals, if there are at most four. */
const exact = (x) => `${Number(x.toFixed(4))}^\\circ`;
const land = (parent) => (draw(parent, X.CORNERS.map(ON), "land"), names(parent, ON, X.CORNERS, 1.11));
const drag = (svg, name, get, set, step = 5) => grip(svg, { cls: "map__hand", step, label: () => `${name}: ${get().map((x) => X.say(x)).join(", ")} degrees`, at: () => ON(X.place(get())), to: (p) => set(X.whole(X.angles(ON.back(p)))) });

const cutting = (box, disc) => {
  const [left, right] = pair(box, "A triangle and the points on its sides", disc ? "The numbers P/Q on the disc" : "The angles on the map", "The triangle, blown up", disc ? "Its places on the disc" : "Its places on the map"), says = line(), at = plane(190);
  const first = X.inCircle([100, 50, 30]);
  const settle = (t) => { const g = X.by(1 / 3, t.reduce(X.add)), u = t.map((p) => X.sub(p, g)), k = Math.max(...u.map(X.len)); return u.map((p) => X.by(1.25 / k, p)); };
  let cut = 1 / 3, tri = settle(first), way = [tri];
  const gl = S("g", {}, left), gr = S("g", {}, right);
  const at2 = (t) => { const { P, Q } = X.parts(t); return disc ? plane(250)(X.over(P, Q)) : ON(X.place(X.shapeOf(t))); };
  const show = () => {
    gl.replaceChildren();
    gr.replaceChildren();
    draw(gl, tri.map(at), "shape");
    draw(gl, X.cut(cut, tri).map(at), "next");
    names(gl, at, tri, 1.13);
    if (disc) dot(gr, [0, 0], 250, "disc"), dot(gr, [0, 0], 5, "spot");
    else land(gr);
    way.forEach((w) => dot(gr, at2(w), 6, "spot--old"));
    dot(gr, at2(tri), 10, "spot--ring");
    const n = way.length - 1;
    say(says, `${n ? `After ${n} ${n === 1 ? "step" : "steps"}` : "First triangle"}: ${X.tell(X.shapeOf(tri), 1)}.`);
  };
  const step = () => ((tri = settle(X.cut(cut, tri))), way.push(tri));
  const begin = () => ((tri = settle(first)), (way = [tri]), show());
  box.append(says, choice([[1 / 2, "Half"], [1 / 3, "A third"], [1 / 4, "A quarter"], [1 / 10, "A tenth"]], cut, (v) => ((cut = v), begin())), buttons([["Next triangle", () => (step(), show())], ["Ten times", () => (X.range(10).forEach(step), show())], ["Begin again", begin]]));
  show();
};

export const pieces = {
  map(box) {
    const svg = picture(box, "-300 -300 600 600", "The map of the shapes"), other = el("<div></div>"), says = line();
    const tri = picture(other, "-300 -230 600 460", "The triangle that belongs to the place");
    let s = [80, 60, 40], marks = [];
    const g = S("g", {}, svg), h = S("g", {}, tri), at = plane(180);
    const hand = drag(svg, "The place on the map", () => s, (v) => ((s = v), show()));
    const show = () => {
      g.replaceChildren();
      h.replaceChildren();
      land(g);
      for (const m of marks) dot(g, ON(X.place(m)), 7, X.letter(m) === "O" ? "spot--old" : "spot--ring");
      const t = X.inCircle(s);
      dot(h, [0, 0], 180, "circle");
      draw(h, t.map(at), "shape");
      names(h, at, t, 1.14);
      hand.draw();
      say(says, `The angles are ${X.tell(s)}. The triangle is ${X.kind(s)}.${marks.length ? " The filled marks are acute triangles." : ""}`);
    };
    box.append(side(other, buttons([["Leave a mark here", () => (marks.push(s), show())], ["Take the marks away", () => ((marks = []), show())]]), says));
    show();
  },

  arcs(box) {
    const svg = picture(box, "-300 -300 600 600", "A triangle in its circle, and the middles of the arcs"), says = line(), at = plane(235);
    let t = [100, 200, 235].map((x) => x * X.RAD), n = 1;
    const g = S("g", {}, svg);
    const hands = [0, 1, 2].map((i) => grip(svg, {
      cls: "arcs__hand", step: 6, label: () => `The corner ${"ABC"[i]}`, at: () => at(X.dir(t[i])),
      to: (p) => {
        const [x, y] = at.back(p), u = Math.atan2(y, x), v = t.map((o, k) => (k === i ? u : o)), gap = (a, b) => (((b - a) % TAU) + TAU) % TAU;
        const all = [gap(v[0], v[1]), gap(v[1], v[2]), gap(v[2], v[0])];
        if (Math.min(...all) > 0.1 && Math.abs(all[0] + all[1] + all[2] - TAU) < 1e-6) (t = v), show();
      },
    }));
    const show = () => {
      g.replaceChildren();
      dot(g, [0, 0], 235, "circle");
      let u = t;
      const rows = [t];
      for (let i = 0; i < n; i++) rows.push((u = X.middles(u)));
      rows.slice(1, -1).forEach((r) => draw(g, r.map((x) => at(X.dir(x))), "ghost"));
      draw(g, t.map((x) => at(X.dir(x))), "shape");
      if (n) draw(g, u.map((x) => at(X.dir(x))), "next");
      names(g, at, t.map(X.dir), 1.13);
      hands.forEach((h) => h.draw());
      say(says, `At the beginning the angles are ${X.tell(X.shapeOf(t.map(X.dir)), 1)}. After ${n === 1 ? "one step" : `${n} steps`} they are ${X.tell(X.shapeOf(u.map(X.dir)), 1)}.`);
    };
    box.append(side(slider("Number of steps", 0, 9, 1, n, (v) => ((n = v), show())), says));
    show();
  },

  feet(box) {
    const [left, right] = pair(box, "The triangle, its heights and their feet", "The map with the way of the shape", "The triangle, blown up", "Its places on the map"), says = line();
    let any = true, twin = false, s = [79.7, 57.4, 42.9], way = [s], t2 = null, gone = -1, met = false;
    const gl = S("g", {}, left), gr = S("g", {}, right), at = plane(185);
    const begin = (v) => ((s = v), (way = [v]), (gone = -1), (t2 = twin ? [v[0] + 0.01, v[1] - 0.01, v[2]] : null));
    const hand = grip(right, { cls: "map__hand", step: 5, label: () => `The first place: ${about(way[0], fine(way[0], 1))}${way[0].map((x) => X.say(x, fine(way[0], 1))).join(", ")} degrees`, at: () => ON(X.place(way[0])), to: (p) => { const v = X.angles(ON.back(p)), w = X.whole(v); begin(any && Math.min(...v) > 0.5 ? v : w); show(); } });
    const show = () => {
      gl.replaceChildren();
      gr.replaceChildren();
      const t = X.inCircle(s), l = X.letter(s, NEAR), f = X.feetOf(t);
      dot(gl, [0, 0], 185, "circle");
      if (l !== "O") f.forEach((p, i) => { const [a, b] = [t[(i + 1) % 3], t[(i + 2) % 3]], near = X.len(X.sub(p, a)) < X.len(X.sub(p, b)) ? a : b; seg(gl, at(near), at(p), "help"); });
      t.forEach((p, i) => seg(gl, at(p), at(f[i]), "help"));
      draw(gl, t.map(at), "shape");
      if (l) draw(gl, f.map(at), "next");
      names(gl, at, t, 1.13);
      land(gr);
      if (way.length > 1) draw(gr, way.slice(-6).map((w) => ON(X.place(w))), "path", false);
      way.forEach((w) => dot(gr, ON(X.place(w)), 6, "spot--old"));
      if (t2) dot(gr, ON(X.place(t2)), 8, "skater");
      dot(gr, ON(X.place(s)), 10, "spot--ring");
      hand.draw();
      say(says, `${way.length === 1 ? "First triangle" : `After ${way.length - 1} ${way.length === 2 ? "step" : "steps"}`}: ${about(s, fine(s, any ? 1 : 0))}${X.tell(s, fine(s, any ? 1 : 0))}. ${l ? `It is ${X.kind(s)}.` : s.includes(90) ? "It has a right angle. Two of the feet fall together, and there is no next triangle." : "One angle is not $90^\\circ$, but so close to it that the drawing stops here."}${way.length > 40 ? " The drawing stops after $40$ steps, because rounding errors can grow if the angles are not whole numbers." : ""}${t2 ? ` The neighbour began $0.01^\\circ$ away. Now it is $${X.say(Math.max(...s.map((x, k) => Math.abs(x - t2[k]))), 2)}^\\circ$ away.` : gone >= 0 ? (met ? ` The neighbour met a right angle after ${gone} ${gone === 1 ? "step" : "steps"} and has no next place.` : ` After ${gone} ${gone === 1 ? "step" : "steps"} the neighbour was too close to $90^\\circ$ to go on reliably.`) : ""}`);
    };
    const step = () => { if (!X.letter(s, NEAR) || way.length > 40) return; s = X.feet(s); way.push(s); if (t2) X.letter(t2, NEAR) ? (t2 = X.feet(t2)) : ((met = t2.includes(90)), (gone = way.length - 2), (t2 = null)); };
    box.append(says, buttons([["Take the feet", () => (step(), show())], ["Ten times", () => (X.range(10).forEach(step), show())], ["Begin again", () => (begin(way[0]), show())], ["A close neighbour, on or off", () => ((twin = !twin), begin(way[0]), show())]]), choice([[true, "Any angles"], [false, "Whole degrees"]], true, (v) => ((any = v), begin(v ? way[0] : X.whole(way[0])), show())));
    show();
  },

  word(box) {
    const svg = picture(box, "-300 -300 600 600", "The map and the part that belongs to a word"), says = line(), other = el("<div></div>");
    const tri = picture(other, "-300 -230 600 460", "A triangle with this word");
    let w = "O";
    const g = S("g", {}, svg), h = S("g", {}, tri), at = plane(180);
    const show = () => {
      g.replaceChildren();
      h.replaceChildren();
      land(g);
      for (const i of X.range(w.length + 1)) for (const l of i < w.length || w.length < 6 ? "O" : "") draw(g, X.part(w.slice(0, i) + l).map((s) => ON(X.place(s))), "ghost");
      const p = X.part(w), m = X.middle(w), t = X.inCircle(m);
      if (w) draw(g, p.map((s) => ON(X.place(s))), "here");
      dot(g, ON(X.place(m)), 5, "spot");
      dot(h, [0, 0], 180, "circle");
      draw(h, t.map(at), "shape");
      names(h, at, t, 1.14);
      say(says, `${w ? `The words that begin with $${[...w].join("\\,")}$ fill the dark part.` : "No letter yet: all triangles."} The triangle in its middle has the angles $${m.map(exact).join(",\\ ")}$. No angle in this part differs from these by more than $${exact(Math.max(...p.map((q) => Math.max(...q.map((x, i) => Math.abs(x - m[i]))))))}$.`);
    };
    const put = (l) => () => (w.length < 6 && (w += l), show());
    box.append(side(other, buttons([..."OABC"].map((l) => [l, put(l)]).concat([["Remove the first letter", () => ((w = w.slice(1)), show())], ["New word", () => ((w = ""), show())]])), says));
    show();
  },

  wheel(box) {
    cutting(box, false);
  },

  disc(box) {
    cutting(box, true);
  },

  cat(box) {
    const [left, right] = pair(box, "Three skaters on the ice", "The way of the shape on the disc", "The skaters", "Their shape on the disc"), says = line(), at = plane(135), on = plane(250);
    let rho = 0.5, chi = 0;
    const gl = S("g", {}, left), gr = S("g", {}, right);
    const show = () => {
      gl.replaceChildren();
      gr.replaceChildren();
      const a = chi * TAU, k = X.cat(rho, a), stand = (c, turn) => X.fromNumber(X.by(rho, X.dir(c))).map((p) => X.mul(X.dir(turn), p)).map((p) => X.by(1.35, p));
      for (const i of X.range(Math.floor(chi * 6))) draw(gl, stand((i * TAU) / 6, X.cat(rho, (i * TAU) / 6)).map(at), "ghost");
      draw(gl, stand(0, 0).map(at), "next");
      const t = stand(a, k);
      draw(gl, t.map(at), "shape");
      t.forEach((p) => dot(gl, at(p), 13, "skater"));
      names(gl, at, t, 1.2);
      dot(gr, on([0, 0]), 250, "disc");
      dot(gr, on([0, 0]), 5, "spot");
      dot(gr, on([0, 0]), 250 * rho, "loop");
      dot(gr, on(X.by(rho, X.dir(a))), 11, "spot");
      say(says, chi === 1 ? `The shape is the first one again. The triangle is turned by $${X.say(k / X.RAD)}^\\circ$.` : `${X.say(100 * chi)} per cent of the round. Only pulls and pushes along the poles, and at no time any angular momentum.`);
    };
    box.append(says, slider("Go through the shapes", 0, 1, 0.01, chi, (v) => ((chi = v), show())), slider("How far from the equilateral shape", 0.1, 0.9, 0.05, rho, (v) => ((rho = v), show())));
    show();
  },
};
