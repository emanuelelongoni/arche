// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, inline, S, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const TAU = 2 * Math.PI, RAD = Math.PI / 180;
const say = (node, words) => (node.innerHTML = inline(words));
const seg = (parent, a, b, cls) => S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const text = (parent, [x, y], s, cls = "") => (S("text", { x, y, class: `sign ${cls}` }, parent).textContent = s);
const path = (pts, close) => "M" + pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L") + (close ? "Z" : "");
const draw = (parent, pts, cls, close) => S("path", { d: path(pts, close), class: cls }, parent);
const arrow = (parent, a, b, cls) => {
  const d = X.sub(b, a), l = X.len(d);
  if (l < 6) return;
  const u = X.by(1 / l, d), n = [-u[1], u[0]], q = X.sub(b, X.by(13, u));
  seg(parent, a, q, `shaft ${cls}`);
  draw(parent, [b, X.add(q, X.by(7, n)), X.sub(q, X.by(7, n))], `tip ${cls}`, true);
};
const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
/** Points of the plane into the picture, with `k` units of the picture for 1. */
const plane = (k, ox = 0, oy = 0) => Object.assign(([x, y]) => [ox + k * x, oy - k * y], { back: ([x, y]) => [(x - ox) / k, (oy - y) / k] });
const clip = (r, [x, y]) => [Math.max(-r, Math.min(r, x)), Math.max(-r, Math.min(r, y))];

export const pieces = {
  ladder(box) {
    const at = plane(52), svg = picture(box, "-370 -370 740 740", "A ladder on a wall, with a dot of paint"), says = line();
    let q = 1, deg = 62, low = 62, high = 62, through = false;
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const phi = deg * RAD, { foot, top, mark } = X.ladder(phi, q), far = 2.1 * X.LADDER, [c, s] = X.dir(phi);
      seg(g, at(through ? [-7, 0] : [0, 0]), at([7, 0]), "ground");
      seg(g, at(through ? [0, -7] : [0, 0]), at([0, 7]), "ground");
      if (q < 0 || q > X.LADDER) seg(g, at(q < 0 ? foot : top), at(mark), "rod");
      seg(g, at(foot), at(top), "wood");
      if (high > low) draw(g, X.range(121).map((i) => at(X.ladder((low + ((high - low) * i) / 120) * RAD, q).mark)), "trace");
      dot(g, at(foot), 8, "pin");
      dot(g, at(top), 8, "pin");
      dot(g, at(mark), 13, "paint");
      say(says, X.ladderWords(q, mark));
    };
    const move = (v) => ((deg = v), (low = Math.min(low, v)), (high = Math.max(high, v)), show());
    const clean = () => ((low = high = deg), show());
    let turn = null;
    const place = el("<div></div>");
    const make = () => {
      place.replaceChildren((turn = slider("Let the ladder slide", through ? -180 : 2, through ? 180 : 88, 1, deg, move)));
    };
    make();
    box.append(side(choice([[false, "Wall and floor"], [true, "Through wall and floor"]], false, (v) => {
      through = v;
      deg = Math.max(2, Math.min(88, deg));
      make();
      clean();
    }), place, slider("Move the dot along the ladder", -2, 7, 0.5, q, (v) => ((q = v), clean())), buttons([["Wipe the paint away", clean]]), says));
    show();
  },

  board(box) {
    const at = plane(50), svg = picture(box, "-370 -370 740 740", "A ladder with a board and a pen"), says = line();
    let w = [0.8, -1.4], deg = 40;
    const under = S("g", {}, svg), pen = grip(svg, {
      cls: "board__pen", step: 6,
      label: () => `The pen, ${X.len(w).toFixed(1)} from the middle`,
      at: () => at(X.board(deg * RAD, w)),
      to: (p) => {
        const v = X.clampBoard(X.onBoard(deg * RAD, at.back(p))), l = X.len(v);
        w = Math.abs(l - X.ALPHA) < 0.08 ? X.by(X.ALPHA / l, v) : l < 0.08 ? [0, 0] : v;
        show();
      },
    });
    const show = () => {
      under.replaceChildren();
      const phi = deg * RAD, m = X.by(X.ALPHA, X.dir(phi)), foot = [2 * X.ALPHA * Math.cos(phi), 0], top = [0, 2 * X.ALPHA * Math.sin(phi)];
      seg(under, at([-7, 0]), at([7, 0]), "ground");
      seg(under, at([0, -7]), at([0, 7]), "ground");
      const corner = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([a, b]) => X.board(phi, [a * X.BOARD[0], b * X.BOARD[1]]));
      draw(under, corner.map(at), "plank", true);
      draw(under, X.range(181).map((i) => at(X.board((TAU * i) / 180, w))), "trace");
      seg(under, at(foot), at(top), "wood");
      dot(under, at(foot), 8, "pin");
      dot(under, at(top), 8, "pin");
      dot(under, at(m), 6, "pin");
      pen.draw();
      say(says, X.boardWords(w));
    };
    box.append(side(slider("Let the ladder slide", 0, 360, 1, deg, (v) => ((deg = v), show())), says));
    show();
  },

  spring(box) {
    const at = plane(90), svg = picture(box, "-370 -330 740 660", "A ball on a spring, its start and its first velocity"), says = line();
    let A = [1.9, 0.4], B = [0.5, 1.2], t = 0; // both clipped so that the whole ellipse and both arrows stay in the picture
    const g = S("g", {}, svg);
    const hand = (cls, name, from, get, set) => grip(svg, { cls, step: 5, label: () => `${name}`, at: () => at(X.add(from(), get())), to: (p) => (set(X.sub(at.back(p), from())), show()) });
    const start = hand("spring__a", "The start of the ball", () => [0, 0], () => A, (v) => (A = X.rest(clip(2, v))));
    const kick = hand("spring__b", "The tip of the first velocity", () => A, () => B, (v) => (B = X.snap(A, clip(1.4, v))));
    const show = () => {
      g.replaceChildren();
      for (const i of X.range(12)) {
        const pts = X.range(11).map((j) => at(X.place(1, A, B, ((i + j / 10) * TAU) / 12)));
        draw(g, [at([0, 0]), ...pts], i % 2 ? "wedge wedge--odd" : "wedge", true);
      }
      draw(g, X.range(181).map((i) => at(X.place(1, A, B, (TAU * i) / 180))), "trace");
      const z = X.place(1, A, B, t), v = X.speed(1, A, B, t);
      arrow(g, at(A), at(X.add(A, B)), "shaft--you");
      seg(g, at([0, 0]), at(z), "thread");
      arrow(g, at(z), at(X.add(z, v)), "shaft--ink");
      dot(g, at([0, 0]), 8, "pin");
      dot(g, at(z), 15, "ball");
      start.draw();
      kick.draw();
      say(says, X.springWords(A, B, t));
    };
    box.append(side(slider("Time", 0, 6.28, 0.02, 0, (v) => ((t = v), show())), says));
    show();
  },

  square(box) {
    const row = el('<div class="two"><div></div><div></div></div>'), says = line();
    box.append(row);
    const left = picture(row.children[0], "-300 -300 600 600", "The point z and its path"), right = picture(row.children[1], "-300 -300 600 600", "The square of z and its path");
    row.children[0].append(el("<p>The point $z$</p>".replace(/\$(.)\$/, (_, x) => inline(`$${x}$`))));
    row.children[1].append(el(`<p>Its square ${inline("$w = z^2$")}</p>`));
    const clocks = el(`<p>The slider goes evenly by the clock $t$ of the left side, and the small dots on the left mark equal steps of it. Right one sees the square at the same moment. The small dots on the right mark equal steps of another clock $s$, which we shall look for below. What is said about a pull or a push on the right belongs to this clock.</p>`.replace(/\$(.)\$/g, (_, x) => inline(`$${x}$`)));
    const at = plane(88), SCALE = { 1: 46, 0: 30, "-1": 17 };
    let k = 1, B = [0.4, 1.1], u = 0; // u runs from 0 to 1 over the interval that is drawn
    const A = [1.9, 0], gl = S("g", {}, left), gr = S("g", {}, right);
    const kick = grip(left, { cls: "square__b", step: 5, label: () => "The tip of the first velocity", at: () => at(X.add(A, B)), to: (p) => ((B = clip(2.6, X.sub(at.back(p), A))), (B = X.snap(A, [Math.min(1.2, B[0]), B[1]])), k < 0 && Math.abs(X.len(B) - X.len(A)) < 0.03 && (B = X.by(X.len(A) / X.len(B), B)), show()) });
    const show = () => {
      gl.replaceChildren();
      gr.replaceChildren();
      const [from, end] = k > 0 ? [0, TAU] : X.visible(k, A, B, ...(k ? [-1.6, 1.6] : [-3.5, 3.5]), 3.2), turn = k > 0 ? Math.PI : end;
      const pts = X.range(241).map((i) => X.place(k, A, B, from + ((end - from) * i) / 240));
      const to = plane(Math.min(SCALE[k], 245 / Math.max(...pts.flatMap((z) => X.square(z).map(Math.abs)))), -40);
      draw(gl, pts.map(at), "trace");
      draw(gr, pts.map((z) => to(X.square(z))), "trace");
      for (const i of X.range(24)) dot(gl, at(X.place(k, A, B, from + ((end - from) * i) / 24)), 4, "tick");
      for (const t of X.ticks(k, A, B, from, turn, 24)) dot(gr, to(X.square(X.place(k, A, B, t))), 4, "tick");
      const z = X.place(k, A, B, from + (end - from) * u);
      dot(gl, at([0, 0]), 7, "pin");
      dot(gr, to([0, 0]), 13, "sun");
      if (k) seg(gl, at([0, 0]), at(z), "thread");
      seg(gr, to([0, 0]), to(X.square(z)), "thread");
      arrow(gl, at(A), at(X.add(A, B)), "shaft--you");
      dot(gl, at(z), 12, "ball");
      dot(gr, to(X.square(z)), 12, "ball");
      kick.draw();
      say(says, X.squareWords(k, A, B));
    };
    const place = el("<div></div>");
    const make = () => ((u = k > 0 ? 0 : 0.5), place.replaceChildren(slider(k > 0 ? "Let both points run" : "Move both points along the paths that are drawn", 0, 1, 0.005, u, (v) => ((u = v), show()))));
    const law = (v) => {
      if (v !== k && (v < 0 || k < 0)) B = v < 0 ? [0.6, 2.2] : [0.4, 1.1];
      k = v;
      make();
      show();
    };
    box.append(side(choice([[1, "A pull"], [0, "Nothing"], [-1, "A push"]], 1, law), place, says), clocks);
    make();
    show();
  },

  throw(box) {
    const svg = picture(box, "-370 -330 740 660", "Curves of throws from one point"), says = line();
    let sun = false, foci = false, deg = 70, all = [70];
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const at = sun ? plane(76, -70) : plane(165, 0, 130), here = sun ? [X.SUN.r, 0] : [0, 0];
      if (!sun) seg(g, [-370, 130], [370, 130], "ground");
      for (const d of all) {
        const now = d === deg, a = d * RAD;
        if (sun) draw(g, X.orbit(X.sunFocus(a), X.SUN.a).map(at), now ? "trace" : "old");
        else if (Math.abs(d) === 90) seg(g, at([0, -1.25]), at([0, d > 0 ? 1 : 0]), now ? "trace" : "old");
        else draw(g, X.thrown(a, 1.25, 2.3).map(at), now ? "trace" : "old");
      }
      if (sun) dot(g, at([0, 0]), 15, "sun");
      if (foci) for (const d of all) {
        const now = d === deg, look = now ? "ring ring--now" : "ring", F = at(sun ? X.sunFocus(d * RAD) : X.flatFocus(d * RAD));
        if (Math.abs(d) !== 90) dot(g, F, now ? 9 : 6, look);
        else if (sun) dot(g, F, 22, `${look} ring--open`); // the circle: this focus is in the Sun, so its ring goes around the Sun
        else if (d > 0) seg(g, X.add(F, [-14, 0]), X.add(F, [14, 0]), "limit"); // no parabola and no focus, only a top
      }
      dot(g, at(here), 11, "ball");
      arrow(g, at(here), X.add(at(here), X.by(80, [Math.cos(deg * RAD), -Math.sin(deg * RAD)])), "shaft--you");
      say(says, X.throwWords(all.length, sun, foci, all.includes(90), all.includes(-90)));
    };
    const place = el("<div></div>");
    const make = () => place.replaceChildren(slider("Direction of the throw", sun ? 10 : -178, sun ? 170 : 178, 4, deg, (v) => ((deg = v), all.includes(v) || all.push(v), show())));
    const begin = () => ((deg = 70), (all = [70]), make(), show());
    box.append(side(choice([[false, "On Earth"], [true, "Around a Sun"]], false, (v) => ((sun = v), begin())), place, buttons([["Throw in many directions", () => ((all = X.range(sun ? 41 : 90).map((i) => (sun ? 10 : -178) + 4 * i)), all.includes(deg) || all.push(deg), show())], ["Foci on or off", () => ((foci = !foci), show())], ["Begin again", begin]]), says));
    make();
    show();
  },

  folds(box) {
    const row = el('<div class="two"><div></div><div></div></div>'), says = line();
    box.append(row);
    const left = picture(row.children[0], "-300 -300 600 600", "A disc of paper with creases"), right = picture(row.children[1], "-300 -300 600 600", "The velocities, drawn from one point");
    row.children[0].append(el("<p>The disc</p>"));
    row.children[1].append(el("<p>The velocities from one point</p>"));
    const at = plane(28), to = plane(250, 0, -30);
    const ANGLE = Math.PI / 36; // the point of the edge moves by steps of 5 degrees, counted from 0 to 71
    let g0 = 23, all = [23];
    const gl = S("g", {}, left), gr = S("g", {}, right);
    const hand = grip(left, {
      cls: "folds__g", step: 18, label: () => "The point of the edge that is folded onto the mark",
      at: () => at(X.fold(g0 * ANGLE).G),
      to: (p) => {
        const [x, y] = at.back(p);
        g0 = (Math.round(Math.atan2(y, x) / ANGLE) + 72) % 72;
        all.includes(g0) || all.push(g0);
        show();
      },
    });
    const show = () => {
      gl.replaceChildren();
      gr.replaceChildren();
      dot(gl, [0, 0], 280, "paper");
      for (const g of all) {
        const f = X.fold(g * ANGLE), [p, q] = X.crease(f), now = g === g0;
        seg(gl, at(p), at(q), now ? "crease crease--now" : "crease");
        if (!now) dot(gr, to(f.v), 6, "tick"), seg(gr, to([0, 0]), to(f.v), "old");
      }
      const f = X.fold(g0 * ANGLE);
      seg(gl, at(f.F), at(f.G), "thread");
      seg(gl, at([0, 0]), at(f.G), "radius");
      arrow(gl, at(f.P), at(X.add(f.P, X.by(3.4, f.v))), "shaft--ink");
      dot(gl, at([0, 0]), 13, "sun");
      dot(gl, at(f.F), 9, "ring ring--now");
      dot(gl, at(f.P), 11, "ball");
      arrow(gr, to([0, 0]), to(f.v), "shaft--ink");
      dot(gr, to([0, 0]), 7, "pin");
      hand.draw();
      say(says, X.foldWords(f, all.length));
    };
    box.append(side(says, buttons([["Fold all around", () => ((all = [...new Set([...all, ...X.range(36).map((i) => 2 * i)])]), show())], ["A new disc", () => ((all = [g0]), show())]])));
    show();
  },

  lid(box) {
    const svg = picture(box, "-370 -400 740 620", "A cone on its tip, a flat board and the shadow of the cut"), says = line();
    const K = 38, TOP = 8.2, at = ([x, y, h]) => [K * (x - 0.3 * y) - 20, 100 - K * (0.36 * y + 0.92 * h)];
    let q = 2, e = 0.2;
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const round = (r, h) => X.range(73).map((i) => { const u = X.dir((TAU * i) / 72); return at([r * u[0], r * u[1], h]); });
      draw(g, [[-9, -6.5], [9, -6.5], [9, 6.5], [-9, 6.5]].map(([x, y]) => at([x, y, 0])), "floor", true);
      for (const i of X.range(24)) { const u = X.dir((TAU * i) / 24); seg(g, at([0, 0, 0]), at([TOP * u[0], TOP * u[1], TOP]), "cone"); }
      for (const h of [2, 4, 6, TOP]) draw(g, round(h, h), "cone");
      const cut = X.range(721).map((i) => { const t = (TAU * i) / 720, r = X.lidR(q, e, t), u = X.dir(t); return r <= TOP ? [r * u[0], r * u[1], r] : null; });
      const parts = [[]];
      for (const p of cut) p ? parts.at(-1).push(p) : parts.at(-1).length && parts.push([]);
      const lo = cut.filter(Boolean), xs = lo.map((p) => p[0]), ys = lo.map((p) => p[1]);
      const [x0, x1, y1] = [Math.min(...xs) - 0.6, Math.max(...xs) + 0.6, Math.max(...ys) + 0.6];
      draw(g, [[x0, -y1], [x1, -y1], [x1, y1], [x0, y1]].map(([x, y]) => at([x, y, q + e * x])), "lid__board", true);
      for (const i of X.range(12)) { const p = cut[i * 60]; if (p) seg(g, at(p), at([p[0], p[1], 0]), "pole"); }
      for (const part of parts) if (part.length > 1) draw(g, part.map((p) => at([p[0], p[1], 0])), "shadow"), draw(g, part.map(at), "trace");
      dot(g, at([0, 0, 0]), 11, "sun");
      say(says, X.lidWords(q, e, TOP));
    };
    box.append(side(slider("Slope of the board", 0, 1.3, 0.05, e, (v) => ((e = v), show())), slider("Height above the Sun", 1, 4, 0.1, q, (v) => ((q = v), show())), says));
    show();
  },

  rosette(box) {
    const at = plane(130), svg = picture(box, "-370 -370 740 740", "An orbit that turns"), says = line();
    let m = 96, n = 1;
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const N = 180 * n, pts = X.range(N + 1).map((i) => { const t = (TAU * i) / 180; return at(X.by(X.rosette(m, t), X.dir(t))); });
      draw(g, pts, n > 8 ? "trace trace--thin" : "trace");
      dot(g, at([0, 0]), 13, "sun");
      dot(g, pts.at(-1), 11, "ball");
      say(says, X.rosetteWords(m, n) + (n === MOST ? ` More than ${MOST} rounds are not drawn.` : ""));
      more.children[0].disabled = more.children[1].disabled = n === MOST;
    };
    const MOST = 100, go = (k) => () => ((n = Math.min(MOST, n + k)), show());
    const more = buttons([["One more round", go(1)], ["Up to ten more rounds", go(10)], ["Begin again", () => ((n = 1), show())]]);
    box.append(side(slider("Make the second pull stronger", 0, 30, 1, 4, (v) => ((m = 100 - v), (n = 1), show())), more, says));
    show();
  },
};
