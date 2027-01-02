// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, choice, slider, group, inline } from "../draw.js";
import * as X from "./math.js";

const text = (g, x, y, says, cls = "word") => (S("text", { x, y, class: cls }, g).textContent = says);
const path = (g, pts, cls) => pts.length > 1 && S("path", { d: `M${pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`, class: cls }, g);
const between = (a, b, n) => X.range(n + 1).map((i) => a + ((b - a) * i) / n);
const dot = (g, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, g);
const round = (n) => X.range(n).map((i) => (X.TAU * (i + 0.5)) / n);

export const pieces = {
  sparks(box) {
    let t = 0, ways = false;
    const svg = picture(box, "0 0 660 420", "The burst and its sparks, seen from the side"), g = group(svg), says = line(), at = ([x, y]) => [330 + 190 * x, 120 - 190 * y];
    const draw = () => {
      g.replaceChildren();
      const all = round(28);
      if (ways) for (const a of all) path(g, between(0, t, 60).map((s) => at(X.thrown(a, s))), "way");
      dot(g, at([0, 0]), 5, "start");
      for (const a of all) dot(g, at(X.thrown(a, t)), 7, "spark");
      says.textContent = t === 0 ? "The rocket bursts." : `The time is ${t.toFixed(2)}.`;
    };
    box.append(says, slider("The time", 0, 1.8, 0.02, 0, (v) => ((t = v), draw())), choice([[false, "The sparks alone"], [true, "With their ways"]], ways, (v) => ((ways = v), draw())));
    draw();
  },

  gather(box) {
    let k = -1, t = 0, p = 0.6;
    const svg = picture(box, "0 0 660 400", "The centre, the burst and the sparks"), g = group(svg), says = line();
    const draw = () => {
      g.replaceChildren();
      // without a pull back the sphere outgrows the picture, so the picture is drawn smaller and smaller
      const z = k < 0 ? 130 : Math.min(130, 185 / (X.D(k, t) + 0.25 * X.C(k, t))), at = ([x, y]) => [330 + z * x, 200 - z * y];
      const P = [-p, 0.25], inside = ([x, y]) => x > -20 && x < 680 && y > -20 && y < 420;
      for (const a of round(20)) path(g, between(0, t, 80).map((s) => at(X.linear(k, P, [Math.cos(a), Math.sin(a)], s))).filter(inside), "way");
      if (k !== 0) { const [x, y] = at([0, 0]); path(g, [[x - 8, y], [x + 8, y]], "cross"); path(g, [[x, y - 8], [x, y + 8]], "cross"); }
      dot(g, at(P), 5, "start");
      for (const a of round(20)) { const q = at(X.linear(k, P, [Math.cos(a), Math.sin(a)], t)); if (inside(q)) dot(g, q, 7, "spark"); }
      says.textContent = t === 0 ? "The rocket bursts." : `The time is ${(t / Math.PI).toFixed(2)} half periods of the rubber threads.${k < 0 ? "" : " The picture is drawn smaller as the sparks fly away."}`;
    };
    box.append(says, slider("The time", 0, 2, 0.02, 0, (v) => ((t = v * Math.PI), draw())), slider("How far from the centre it bursts", 0, 1.2, 0.1, p, (v) => ((p = v), draw())), choice([[-1, "Pulled to the cross"], [0, "No force"], [1, "Pushed from the cross"]], k, (v) => ((k = v), draw())));
    draw();
  },

  sky(box) {
    let u = 1, t = 0;
    const svg = picture(box, "0 0 660 460", "The Earth, the place of the break and the pieces"), g = group(svg), says = line(), R = 0.1;
    const draw = () => {
      g.replaceChildren();
      const A = X.axis(u), T = X.TAU * A ** 1.5, z = 400 / (4 * A), at = ([x, y]) => [330 + z * (x - 0.5), 230 - z * y];
      const all = round(36).filter((a) => X.nearest(u, a) > R);
      for (const a of all) path(g, between(0, t * T, 160).map((s) => at(X.orbit(u, a, s))), "way");
      dot(g, at([0, 0]), R * z, "earth");
      dot(g, at([1, 0]), 5, "start");
      for (const a of all) dot(g, at(X.orbit(u, a, t * T)), 7, "spark");
      says.textContent = t === 0 ? `${all.length} of 36 pieces miss the Earth. Only these are shown.` : `${Math.round(100 * t)} percent of the common period have passed.`;
    };
    box.append(says, slider("The time", 0, 1, 0.01, 0, (v) => ((t = v), draw())), slider("The speed, if 1 is that of a circle", 0.8, 1.2, 0.05, u, (v) => ((u = v), draw())));
    draw();
  },

  valley(box) {
    let k = 0.6, a = 1, t = 0;
    const svg = picture(box, "0 0 660 340", "An upright valley and a tilted one, with a ball in each"), g = group(svg), says = line();
    const draw = () => {
      g.replaceChildren();
      for (const [c, tilt, cls] of [[165, 0, "ball ball--one"], [465, k, "ball"]]) {
        const at = ([x, y]) => [c + 95 * x, 300 - 300 * y];
        path(g, between(-1.28, 1.28, 80).map((s) => at([s + (tilt * s * s) / 2, (s * s) / 2])), "wall");
        path(g, [-a, a].map((s) => at([s + (tilt * s * s) / 2, (s * s) / 2])), "level");
        dot(g, at(X.tilted(tilt, a, t * X.TAU)), 11, cls);
      }
      says.textContent = t === 0 ? "Both balls are held at the same height, on the right." : `The time is ${t.toFixed(2)}. The left ball needs the time 1 for one swing.`;
    };
    box.append(says, slider("The time", 0, 3, 0.02, 0, (v) => ((t = v), draw())), slider("Tilt the right valley", 0, 0.75, 0.05, k, (v) => ((k = v), draw())), slider("Where the balls begin", 0.3, 1.2, 0.05, a, (v) => ((a = v), draw())));
    draw();
  },

  drift(box) {
    let w = "rest", f = 0.5, t = 0;
    const begin = { rest: [0, 0], east: [1, 0], west: [-1, 0], north: [0, 1] };
    const svg = picture(box, "0 0 660 460", "The way of a charged particle, seen from above"), g = group(svg), says = line(), at = ([x, y]) => [330 + 42 * x, 385 - 42 * y];
    const draw = () => {
      g.replaceChildren();
      const way = between(0, t * X.TAU, 400).map((s) => X.drifting(begin[w], f, s));
      if (f > 0) { path(g, [[40, 40], [40 + 140 * f, 40]], "pull"); S("path", { d: `M${40 + 140 * f + 16} 40l-18 -9v18z`, class: "pulltip" }, g); text(g, 40, 76, "the constant force", "word word--start"); }
      path(g, way.map(at), "way way--strong");
      dot(g, at([0, 0]), 5, "start"), dot(g, at(way.at(-1)), 9, "spark");
      const [x, y] = way.at(-1), say = (v, a, b) => `${Math.abs(v).toFixed(2)} ${v >= 0 ? a : b}`, clean = (v) => (Math.abs(v) < 0.005 ? 0 : v);
      says.textContent = `After ${t.toFixed(2)} rounds: ${say(clean(x), "to the east", "to the west")}, ${say(clean(y), "to the north", "to the south")} of the start.`;
    };
    box.append(says, slider("The time", 0, 2, 0.02, 0, (v) => ((t = v), draw())), slider("The constant force", 0, 0.6, 0.1, f, (v) => ((f = v), draw())), choice([["rest", "From rest"], ["east", "To the east"], ["west", "To the west"], ["north", "To the north"]], w, (v) => ((w = v), draw())));
    draw();
  },

  cloud(box) {
    let how = "none", t = 0;
    const svg = picture(box, "0 0 660 420", "The plane of place and velocity with the patch of beginnings"), g = group(svg), says = line(), at = ([x, v]) => [250 + 82 * x, 210 - 82 * v];
    const start = X.edge([-1, 0.9], 0.4, 150), memo = {}, STEP = 0.02;
    const shape = () => {
      const m = (memo[how] ??= [start]), k = Math.round(t / STEP);
      while (m.length <= k) m.push(m.at(-1).map((s) => X.pendulumStep(how, s, STEP)));
      return m[k];
    };
    const draw = () => {
      g.replaceChildren();
      path(g, [[10, 210], [650, 210]], "axis"), path(g, [[250, 10], [250, 410]], "axis");
      text(g, 648, 234, "place", "word word--end"), text(g, 262, 28, "velocity", "word word--start");
      const now = shape(), d = (p) => `M${p.map((q) => at(q).map((v) => v.toFixed(1)).join(" ")).join("L")}Z`;
      S("path", { d: d(start), class: "before" }, g), S("path", { d: d(now), class: "patch" }, g);
      says.textContent = `The time is ${t.toFixed(1)}. The patch has the area ${X.area(now).toFixed(3)}.`;
    };
    box.append(says, slider("The time", 0, 4, 0.1, 0, (v) => ((t = v), draw())), choice([["none", "No force"], ["constant", "A constant force"], ["spring", "A rubber thread"], ["pendulum", "A swing"], ["friction", "A swing with friction"]], how, (v) => ((how = v), draw())));
    draw();
  },

  spanner(box) {
    let way = "ahead", t = 0;
    const throws = { ahead: [1, 0], behind: [-1, 0], up: [0, 1], down: [0, -1] };
    const svg = picture(box, "0 0 660 330", "The spanner as seen from the station. The Earth is below"), g = group(svg), says = line(), at = ([x, y]) => [330 + x / 58, 165 - y / 58];
    const draw = () => {
      g.replaceChildren();
      path(g, [[10, 165], [650, 165]], "axis");
      text(g, 648, 318, "ahead", "word word--end"), text(g, 12, 318, "behind", "word word--start");
      const w = throws[way], now = X.spanner(...w, t * X.ROUND);
      path(g, between(0, t * X.ROUND, 200).map((s) => at(X.spanner(...w, s))), "way way--strong");
      S("rect", { x: 320, y: 155, width: 20, height: 20, rx: 4, class: "station" }, g);
      dot(g, at(now), 8, "spark");
      const km = (v, a, b) => `${(Math.abs(v) / 1000).toFixed(1)} kilometres ${v >= 0 ? a : b}`;
      says.textContent = t === 0 ? "The spanner leaves the hand." : `After ${t.toFixed(2)} rounds the spanner is ${km(now[0], "ahead", "behind")} and ${km(now[1], "above", "below")}.`;
    };
    box.append(says, slider("Rounds of the station", 0, 1, 0.01, 0, (v) => ((t = v), draw())), choice([["ahead", "Forwards"], ["behind", "Backwards"], ["up", "Upwards"], ["down", "Towards the Earth"]], way, (v) => ((way = v), draw())));
    draw();
  },
};
