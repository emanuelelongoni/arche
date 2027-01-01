// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const say = (node, words) => (node.innerHTML = inline(words));
const seg = (parent, a, b, cls) => S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
/** Points of the plane into the picture, with `k` units of the picture for 1. */
const plane = (k, ox = 0, oy = 0) => Object.assign(([x, y]) => [ox + k * x, oy - k * y], { back: ([x, y]) => [(x - ox) / k, (oy - y) / k], k });
const path = (z, at, end = "Z") => "M" + z.map((p) => at(p).map((x) => x.toFixed(1)).join(" ")).join("L") + end;
const shape = (parent, z, at, cls, end) => S("path", { d: path(z, at, end), class: cls }, parent);

/** An island and rings that are thrown at it, with the sentence that `words` makes. */
function thrower(box, words) {
  const svg = picture(box, "-330 -220 660 440", "An island and the rings that were thrown at it"), says = line();
  let name = "oval", r = 1.2, l = [], last = [];
  const g = S("g", {}, svg), land = () => X.SHAPES.find((s) => s[0] === name)[1];
  const show = () => {
    const at = plane(X.ringScale(r));
    g.replaceChildren();
    shape(g, land(), at, "si-land");
    last.forEach((c, i) => dot(g, at(c), at.k * r, i === last.length - 1 ? "si-ring" : "si-thin"));
    say(says, words(name, r, l));
  };
  const go = (k) => { for (let i = 0; i < k; i++) { const c = X.thrown(name, r); l.push(X.hits(name, c, r)); last.push(c); } last = last.slice(-12); show(); };
  const clear = () => ((l = []), (last = []), show());
  box.append(says, buttons([["Throw one", () => go(1)], ["Throw a hundred", () => go(100)]]), choice([["disc", "Disc"], ["oval", "Oval"], ["track", "Running track"]], name, (v) => ((name = v), clear())), slider("Radius of the ring", 0.2, 2, 0.05, r, (v) => ((r = v), clear())));
  show();
}

export const pieces = {
  first(box) {
    const svg = picture(box, "-340 -190 680 380", "A round island and a star, from above"), says = line();
    const both = [[X.DISC, plane(82, -190, 0)], [X.STAR, plane(82, 150, 0)]];
    both.forEach(([z, at]) => shape(svg, z, at, "si-land"));
    const g = S("g", {}, svg);
    const show = (on) => {
      g.replaceChildren();
      if (on) both.forEach(([, at], f) => X.speeds(f ? X.starRadius : () => [1, 0, 0], f ? 20 : 12).forEach(({ p, to: q }) => { seg(g, at(p), at(q), "si-go"); dot(g, at(q), 3, "si-tip"); }));
      say(says, on ? "Each stroke begins at the coast and goes the way that the coast would go in a very short time at this speed. At the capes it is long and points inland. In the narrow bays it is longer still and points to the sea." : X.sayIslands(0, X.STAR));
    };
    box.append(says, choice([[false, "The coasts"], [true, "The speeds"]], false, show));
    show(false);
  },

  islands(box) {
    const svg = picture(box, "-340 -190 680 380", "The round island and the star, some time later"), says = line();
    const g = S("g", {}, svg), film = X.life(X.STAR);
    const show = (k) => {
      g.replaceChildren();
      const f = (0.985 * k) / 60, r = Math.sqrt(1 - f);
      [[X.DISC, X.DISC.map(([x, y]) => [r * x, r * y]), plane(82, -190, 0)], [X.STAR, film[k], plane(82, 150, 0)]].forEach(([a, b, at]) => (shape(g, a, at, "si-old"), shape(g, b, at, "si-land")));
      say(says, X.sayIslands(f, film[k]));
    };
    box.append(says, slider("Time", 0, 60, 1, 0, show));
    show(0);
  },

  pull(box) {
    const svg = picture(box, "-300 -270 600 540", "An island whose coast you can pull"), says = line();
    const at = plane(130), START = [1.1, 1.5, 0.7, 1.4, 1, 1.6, 0.6, 1.2, 1.5, 0.8];
    let r = [...START], film = null, k = 0;
    const g = S("g", {}, svg);
    const time = slider("Time", 0, 40, 1, 0, (v) => { k = v; film ??= X.life(X.even(X.handed(r)), 40, 0.98); show(); });
    const grips = r.map((_, i) => {
      const w = (X.TAU * i) / r.length, ray = [Math.cos(w), Math.sin(w)];
      return grip(svg, { cls: "si-hand", step: 8, label: () => `Place ${i + 1} of the coast, ${X.say(r[i], 1)} from the middle`, at: () => at([r[i] * ray[0], r[i] * ray[1]]), to: (p) => { const [x, y] = at.back(p); (r[i] = Math.min(1.95, Math.max(0.3, x * ray[0] + y * ray[1]))), (film = null), (k = 0), (time.querySelector("input").value = 0), show(); } });
    });
    const show = () => {
      g.replaceChildren();
      const z = X.even(X.handed(r));
      if (k) shape(g, z, at, "si-old");
      shape(g, k ? film[k] : z, at, "si-land");
      grips.forEach((h) => (h.draw(), (h.style.visibility = k ? "hidden" : "visible")));
      say(says, X.sayPull(k ? film[k] : z, k ? (X.area(z) - X.area(film[k])) / X.TAU : 0, r.every((x) => x === r[0]) ? r[0] : 0));
    };
    box.append(says, time, buttons([["As at the beginning", () => ((r = [...START]), (film = null), (k = 0), (time.querySelector("input").value = 0), show())], ["A disc", () => ((r = r.map(() => 1.2)), (film = null), (k = 0), (time.querySelector("input").value = 0), show())]]));
    show();
  },

  between(box) {
    const svg = picture(box, "-300 -270 600 540", "A small island in a lake"), says = line();
    const at = plane(105);
    let c = [0.3, 0.1], k = 0, film = null;
    const g = S("g", {}, svg), here = () => X.SMALL.map(([x, y]) => [x + c[0], y + c[1]]);
    const make = () => { let y = X.LAKE, z = here(); film = [[y, z]]; for (let i = 0; i < 36; i++) { for (let j = 0; j < 4; j++) (y = X.step(y, 0.0015)), (z = X.step(z, 0.0015)); film.push([y, z]); } };
    const time = slider("Time", 0, 36, 1, 0, (v) => { k = v; if (!film) make(); show(); });
    const hand = grip(svg, { cls: "si-hand", step: 6, label: () => `The small island, at ${X.say(c[0], 1)}, ${X.say(c[1], 1)}`, at: () => at(c), to: (p) => { const was = c; c = at.back(p); if (X.crossing(X.LAKE, here()) || !X.inside(X.LAKE, c)) return void (c = was); (film = null), (k = 0), (time.querySelector("input").value = 0), show(); } });
    const show = () => {
      g.replaceChildren();
      S("rect", { x: -300, y: -270, width: 600, height: 540, class: "si-ground" }, g);
      const [y, z] = k ? film[k] : [X.LAKE, here()], [d, p, q] = X.nearest(y, z);
      if (k) shape(g, X.LAKE, at, "si-old"), shape(g, here(), at, "si-old");
      shape(g, y, at, "si-water");
      shape(g, z, at, "si-land");
      seg(g, at(p), at(q), "si-link");
      dot(g, at(p), 5, "si-tip");
      dot(g, at(q), 5, "si-tip");
      hand.draw();
      hand.style.visibility = k ? "hidden" : "visible";
      say(says, k ? `Time ${X.say(0.006 * k, 3)}. The two nearest places have the distance ${X.say(d, 3)}. At the beginning it was ${X.say(X.nearest(...film[0])[0], 3)}.` : `The two nearest places have the distance ${X.say(d, 3)}. Pull the small island close to the shore, but not across it, and let time run.`);
    };
    box.append(says, time);
    show();
  },

  cape(box) {
    const svg = picture(box, "-330 -250 660 440", "Three capes that retreat"), says = line();
    let w = 1, t = 0;
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      [[2.4, -190], [1.2, 40], [w, 220]].forEach(([b, x], i) => {
        const at = plane(75, x, 170), h = (Math.PI / b) * t;
        seg(g, at([-b / 2, 0]), at([-b / 2, 5.7]), "si-hair");
        seg(g, at([b / 2, 0]), at([b / 2, 5.7]), "si-hair");
        shape(g, X.reaper(b, h, 5.7), at, i === 2 ? "si-land" : "si-other", "Z");
        dot(g, at([0, h]), 5, "si-tip");
      });
      say(says, X.sayCape(w, t));
    };
    box.append(says, slider("Width of your cape", 0.4, 1.6, 0.1, w, (v) => ((w = v), show())), slider("Time", 0, 0.6, 0.01, 0, (v) => ((t = v), show())));
    show();
  },

  clip(box) {
    const svg = picture(box, "-330 -130 660 260", "A long island between two walls"), says = line();
    const g = S("g", {}, svg), at = plane(72);
    const show = (k) => {
      const T = 0.05 + (3.2 * (40 - k)) / 40, turn = (z) => z.map(([x, y]) => [y, x]), tip = Math.acosh(Math.exp(T)), one = X.reaper(Math.PI, 0, 5);
      g.replaceChildren();
      for (const y of [-Math.PI / 2, Math.PI / 2]) seg(g, at([-4.6, y]), at([4.6, y]), "si-hair");
      shape(g, turn(X.paperclip(T)), at, "si-land");
      shape(g, one.map(([x, y]) => [y - tip, x]), at, "si-old", "");
      shape(g, one.map(([x, y]) => [tip - y, x]), at, "si-old", "");
      say(says, X.sayClip(T));
    };
    box.append(says, slider("Time", 0, 40, 1, 0, show));
    show(0);
  },

  ripples(box) {
    const svg = picture(box, "-240 -240 480 480", "A circle with waves"), says = line();
    let n = 5, R = 1;
    const g = S("g", {}, svg), at = plane(190);
    const show = () => {
      g.replaceChildren();
      const e = X.wave(n, R);
      shape(g, X.DISC, at, "si-old");
      shape(g, X.polar((u) => 1 + e * Math.cos(n * u), 360), at, "si-land");
      say(says, X.sayRipples(n, R));
    };
    box.append(says, choice([[2, "$n = 2$"], [3, "$n = 3$"], [5, "$n = 5$"], [8, "$n = 8$"]], n, (v) => ((n = v), show())), slider("The radius shrinks", 0, 0.8, 0.01, 0, (v) => ((R = 1 - v), show())));
    show();
  },

  rings(box) {
    thrower(box, (_, __, l) => X.sayThrows(l));
  },

  hits(box) {
    thrower(box, X.sayRings);
  },

  tongue(box) {
    const svg = picture(box, "-330 -110 660 220", "Two round islands with a tongue of land between them"), says = line(), g = S("g", {}, svg);
    const show = (l) => {
      g.replaceChildren();
      shape(g, X.tongue(l).z, plane(620 / (l + 4)), "si-land");
      say(says, X.sayTongue(l));
    };
    box.append(says, slider("Length of the tongue", 2, 60, 1, 4, show));
    show(4);
  },

  honey(box) {
    const svg = picture(box, "-330 -200 660 400", "A honeycomb with one row that can be stretched"), says = line(), g = S("g", {}, svg), w = Math.sqrt(3) / 2, at = plane(46);
    const show = (e) => {
      g.replaceChildren();
      for (let j = -4; j <= 4; j++) for (let i = -6; i <= 6; i++) {
        const x = 2 * w * (i + (j % 2 ? 0.5 : 0)), up = 0.5 + (j === 0 ? e / 2 : 0), y = 1.5 * j + Math.sign(j) * (e / 2);
        shape(g, [[x - w, y - up], [x, y - up - 0.5], [x + w, y - up], [x + w, y + up], [x, y + up + 0.5], [x - w, y + up]], at, j === 0 ? "si-land" : "si-other");
      }
      say(says, X.sayHoney(e));
    };
    box.append(says, slider("Stretch the middle row", 0, 2, 0.05, 0, show));
    show(0);
  },

  cell(box) {
    const svg = picture(box, "-260 -230 520 460", "A cell of a foam with the walls around it"), says = line();
    let n = 7, t = 0;
    const g = S("g", {}, svg);
    const time = slider("Time", 0, 0.5, 0.005, 0, (v) => ((t = Math.min(v, X.cellEnd(n))), show()));
    const show = () => {
      g.replaceChildren();
      const A = X.cellArea(n, t), z = X.cellPath(n), s = A > 1e-9 ? 95 * Math.sqrt(A / X.area(z)) : 0, at = plane(s);
      for (let k = 0; k < n; k++) { const w = (X.TAU * k) / n; seg(g, [s * Math.cos(w), -s * Math.sin(w)], [420 * Math.cos(w), -420 * Math.sin(w)], "si-wall"); }
      if (s) shape(g, z, at, "si-land");
      say(says, X.sayCell(n, t));
    };
    box.append(says, choice([2, 3, 4, 5, 6, 7, 8, 9].map((k) => [k, String(k)]), n, (v) => ((n = v), (t = 0), (time.querySelector("input").value = 0), show())), time);
    show();
  },

  loop(box) {
    const svg = picture(box, "-300 -190 600 380", "A line that crosses itself"), says = line();
    let name = "eight", k = 0;
    const films = {}, g = S("g", {}, svg), start = { eight: X.EIGHT, inner: X.INNER };
    const film = () => (films[name] ??= X.crossedLife(start[name]));
    const time = slider("Time", 0, 50, 1, 0, (v) => ((k = v), show()));
    const show = () => {
      g.replaceChildren();
      const at = name === "eight" ? plane(150, 10) : plane(120, -95), now = k ? film()[k] : [0, start[name]];
      if (k) shape(g, start[name], at, "si-old");
      shape(g, now[1], at, "si-line");
      say(says, X.sayLoop(name, now) + (k === 50 ? " Here the calculation stops, because the small loop is nearly gone and the bend at its end is very sharp." : ""));
    };
    box.append(says, choice([["eight", "A figure eight"], ["inner", "A loop inside"]], name, (v) => ((name = v), (k = 0), (time.querySelector("input").value = 0), show())), time);
    show();
  },
};
