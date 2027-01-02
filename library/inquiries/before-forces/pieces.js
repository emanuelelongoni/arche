// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, group, inline, focused } from "../draw.js";
import * as X from "./math.js";

const text = (g, x, y, says, cls = "word") => (S("text", { x, y, class: cls }, g).textContent = says);
const path = (g, pts, cls) => S("path", { d: `M${pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`, class: cls }, g);
const between = (a, b, n) => X.range(n + 1).map((i) => a + ((b - a) * i) / n);

export const pieces = {
  river(box) {
    let who = "bank", t = 0;
    const svg = picture(box, "0 0 660 360", "The bridge, the hat and the boat, and their ways in the course of time"), g = group(svg), says = line();
    const px = (x) => 330 + 128 * x, py = (s) => 330 - 420 * s;
    const things = [["bridge", () => 0, "the bridge"], ["hat", X.hat, "the hat"], ["boat", X.boat, "the boat"]];
    const draw = () => {
      const me = X.teller[who];
      g.replaceChildren();
      S("rect", { x: 0, y: 26, width: 660, height: 52, class: "stream" }, g);
      for (const [cls, f] of things) {
        if (t > 0) path(g, between(0, t, 60).map((s) => [px(f(s) - me(s)), py(s)]), `way way--${cls}`);
      }
      const x = things.map(([, f]) => px(f(t) - me(t)));
      S("rect", { x: x[0] - 7, y: 12, width: 14, height: 80, class: "bridge" }, g);
      S("path", { d: `M${x[2] - 24} 46h48l-9 17h-30z`, class: "boat" }, g);
      S("path", { d: `M${x[1] - 13} 42h26v-4h-7v-11h-12v11h-7z`, class: "hat" }, g);
      S("line", { x1: 40, x2: 620, y1: py(t), y2: py(t), class: "nowline" }, g);
      text(g, 8, 352, "time runs upwards", "word word--start");
      const min = Math.round(60 * t);
      says.textContent = t === 0 ? "The hat falls." : min < 15 ? `${min} minutes later. The man has not noticed.` : min === 15 ? "15 minutes later. He turns round." : min < 30 ? `${min} minutes later. He rows back.` : "30 minutes later. He has the hat, and the bridge is 2 kilometres away.";
    };
    box.append(el('<p class="key"><span class="k-boat">the boat</span> <span class="k-hat">the hat</span> <span class="k-bridge">the bridge</span></p>'), says, slider("The time", 0, 30, 1, 0, (v) => ((t = v / 60), draw())), choice([["bank", "The bank is at rest"], ["water", "The water is at rest"], ["boat", "The boat is at rest"]], who, (v) => ((who = v), draw())));
    draw();
  },

  walkers(box) {
    let k = 1, q = 0.6, t = 0, view = "above";
    const svg = picture(box, "0 0 660 520", "Four roads and four walkers"), g = group(svg), says = line();
    const table = el('<p class="meets"></p>');
    const draw = () => {
      const W = X.walkers(k, q), o = view === "above" ? [0, 0] : X.at(W.A, t), pl = ([x, y]) => (view === "above" ? [180 + 7.4 * x, 372 - 6.4 * y] : [330 + 5 * (x - o[0]), 260 - 5 * (y - o[1])]);
      g.replaceChildren();
      for (const n of "ABCD") {
        const [p, v] = W[n], w = view === "above" ? v : [v[0] - W.A[1][0], v[1] - W.A[1][1]], s = view === "above" ? p : [p[0], p[1]];
        if (view === "above") path(g, [-9, 9].map((r) => pl([s[0] + r * v[0], s[1] + r * v[1]])), "road");
        else if (Math.hypot(...w) > 0) path(g, [-60, 60].map((r) => [330 + 5 * (p[0] + r * w[0] - W.A[0][0]), 260 - 5 * (p[1] + r * w[1] - W.A[0][1])]), `road${n === "D" ? " road--d" : ""}`);
      }
      for (const n of "ABCD") {
        const [x, y] = pl(X.at(W[n], t));
        S("circle", { cx: x, cy: y, r: 13, class: n === "D" ? "walker walker--d" : "walker" }, g);
        text(g, x, y + 5.5, n, "word word--on");
      }
      says.textContent = `The time is ${t.toFixed(1)}. ${view === "above" ? "" : "A stays in the middle, and the others move as A sees them."}`;
      table.replaceChildren(...[..."ABC"].map((n) => {
        const [d, a] = X.crossing(W.D, W[n]), e = d - a, meet = Math.abs(e) < 0.005;
        return el(`<span class="${meet ? "yes" : ""}"><b>D and ${n}:</b> ${meet ? "meet" : `D is at the crossing ${Math.abs(e).toFixed(2)} ${e > 0 ? "after" : "before"} ${n}`}</span>`);
      }));
    };
    box.append(says, slider("The time", 0, 5, 0.1, t, (v) => ((t = v), draw())), slider("Where $D$ starts", -1, 1.5, 0.1, k, (v) => ((k = Math.round(v * 10) / 10), draw())), slider("How fast $D$ goes", 0.5, 1.5, 0.05, q, (v) => ((q = Math.round(v * 20) / 20), draw())), table, choice([["above", "Seen from above"], ["A", "As A sees it"]], view, (v) => ((view = v), draw())));
    draw();
  },

  ants(box) {
    const ants = [[8, 1], [19, 1], [30, -1], [44, 1], [57, -1], [71, 1], [82, -1], [94, -1]];
    let t = 0, how = "ants";
    const tones = ["#0e5a6b", "#c4541c", "#6a4fb0", "#2f7d32", "#b8860b", "#a3195b", "#33475b", "#6b8e00"];
    const svg = picture(box, "0 0 660 410", "Ants on a stick, and their ways in the course of time"), g = group(svg), says = line(), px = (x) => 30 + 6 * x, py = (s) => 84 + 3.1 * s;
    const draw = () => {
      const had = focused(box)?.dataset?.ant;
      g.replaceChildren();
      S("rect", { x: 30, y: 50, width: 600, height: 9, class: "stick" }, g);
      const start = ants.map((a, i) => i), end = X.points(ants, t);
      // the ways: with names for points one straight line each, with names for ants one path in order
      if (t > 0) {
        if (how === "points") start.forEach((i) => { const stop = ants[i][1] > 0 ? 100 - ants[i][0] : ants[i][0]; path(g, [[px(ants[i][0]), py(0)], [px(ants[i][0] + ants[i][1] * Math.min(t, stop)), py(Math.min(t, stop))]], "trace").setAttribute("style", `stroke:${tones[i]}`); });
        else {
          const ts = between(0, t, Math.max(2, Math.ceil(t * 4))), rows = ts.map((s) => X.ordered(ants, s));
          start.forEach((i) => { const pts = ts.map((s, j) => [rows[j][i], s]).filter(([x]) => x >= 0 && x <= 100).map(([x, s]) => [px(x), py(s)]); path(g, pts, "trace").setAttribute("style", `stroke:${tones[i]}`); });
        }
      }
      const now = how === "points" ? end : X.ordered(ants, t);
      now.forEach((x, i) => {
        if (x < 0 || x > 100) return;
        const j = how === "points" ? i : end.indexOf(x), d = ants[j][1], a = S("path", { d: `M${px(x) + 13 * d} 36L${px(x) - 11 * d} 24V48Z`, style: `fill:${tones[i]}` }, g);
        if (t === 0) {
          const c = S("rect", { x: px(x) - 24, y: 8, width: 48, height: 52, fill: "transparent" }, g);
          c.dataset.ant = i;
          press(c, `Ant ${i + 1} looks to the ${d > 0 ? "right" : "left"}. Turn it round`, () => ((ants[i][1] *= -1), draw()));
          if (had === String(i)) c.focus();
        } else a.setAttribute("aria-hidden", "true");
      });
      const on = end.filter((x) => x >= 0 && x <= 100).length;
      says.textContent = t === 0 ? "At the start you can turn them round." : on ? `After ${t} seconds ${on === 1 ? "one is" : `${on} are`} still on the stick.` : `After ${t} seconds the stick is empty.`;
    };
    const s = slider("Seconds", 0, 100, 1, 0, (v) => ((t = v), draw()));
    box.append(says, s, choice([["ants", "Each ant keeps its colour"], ["points", "They exchange colours when they meet"]], how, (v) => ((how = v), draw())));
    draw();
  },

  wedge(box) {
    let e = 0, aim = 0.5, psi = -66, open = false;
    const svg = picture(box, "0 0 660 420", "Three balls on a line, and one point in a corner"), g = group(svg), says = line(), O = [330, 380];
    const draw = () => {
      const m = 10 ** (-e), al = X.angle(1, m, 1), foot = Math.PI / 2 - (1 - aim) * al, n = X.hits(al, foot), z = 62;
      const place = (r, th) => [O[0] + z * r * Math.cos(th), O[1] - z * r * Math.sin(th)];
      g.replaceChildren();
      const ray = between(-1.47, 1.47, 900).map((a) => [1 / Math.cos(a), foot + a]);
      const walls = open ? X.range(Math.ceil(Math.PI / al) + 1).map((k) => k * al).filter((a) => a <= Math.PI + 1e-9) : [0, al];
      if (!open) path(g, [O, place(9, 0), place(9, al)], "corner");
      for (const a of walls) path(g, [O, place(12, a)], a < al * 1.01 ? "mirrorwall" : "mirrorwall mirrorwall--copy");
      const shown = ray.map(([r, th]) => [r, open ? th : X.fold(th, al)]).filter(([, th]) => !open || (th >= -0.02 && th <= Math.PI + 0.02));
      path(g, shown.map(([r, th]) => place(r, th)), "light");
      const a = (psi * Math.PI) / 180, r = 1 / Math.cos(a), th = X.fold(foot + a, al), [x, y] = place(r, open ? foot + a : th);
      if (y < 384) S("circle", { cx: x, cy: y, r: 9, class: "point" }, g);
      S("rect", { x: 0, y: 0, width: 660, height: 62, class: "band" }, g);
      const b = X.balls(m, 1, th), big = Math.max(...b.map(Math.abs));
      path(g, [[20, 48], [640, 48]], "ground");
      b.forEach((v, i) => S("circle", { cx: 330 + (260 * v) / big + (i - 1) * 16, cy: i === 1 ? 48 - 5 - 11 * Math.cbrt(m) : 32, r: i === 1 ? 5 + 11 * Math.cbrt(m) : 16, class: i === 1 ? "ball ball--mid" : "ball" }, g));
      const done = X.range(400).filter((k) => { const w = (k - 100) * al; return w > foot - Math.PI / 2 && w < foot + a; }).length;
      says.innerHTML = inline(`The middle ball has ${m >= 0.995 ? "the same mass as the others" : `$${m >= 0.1 ? m.toFixed(2) : m.toFixed(3)}$ of the mass of the others`}. The angle is $${((al * 180) / Math.PI).toFixed(1)}^\\circ$. **${n} collisions** in all, ${done} so far.`);
    };
    box.append(says, slider("Make the middle ball lighter", 0, 3, 0.05, e, (v) => ((e = v), draw())), slider("Another beginning", 0.02, 0.98, 0.04, aim, (v) => ((aim = v), draw())), slider("Let the time run", -84, 84, 1, psi, (v) => ((psi = v), draw())), choice([[false, "The ray is reflected"], [true, "The room is reflected"]], open, (v) => ((open = v), draw())), el('<p class="key">The line of balls is always shown at such a scale that it fills the picture.</p>'));
    draw();
  },

  pushes(box) {
    let x = 50, y = 20, how = "none";
    const svg = picture(box, "0 0 660 330", "Four unit pushes and their sum"), g = group(svg), says = line(), O = [120, 165], u = 82, rad = (d) => (d * Math.PI) / 180;
    const arrow = (from, d, len, cls) => {
      const to = [from[0] + u * len * Math.cos(rad(d)), from[1] - u * len * Math.sin(rad(d))], L = Math.hypot(to[0] - from[0], to[1] - from[1]);
      if (L < 3) return to;
      const [c, s] = [(to[0] - from[0]) / L, (to[1] - from[1]) / L], h = Math.min(14, L / 2);
      path(g, [from, [to[0] - h * c, to[1] - h * s]], `arrow ${cls}`);
      S("path", { d: `M${to[0]} ${to[1]}L${to[0] - h * c + h * 0.45 * s} ${to[1] - h * s - h * 0.45 * c}L${to[0] - h * c - h * 0.45 * s} ${to[1] - h * s + h * 0.45 * c}Z`, class: `tip ${cls}` }, g);
      return to;
    };
    const draw = () => {
      g.replaceChildren();
      path(g, [[20, 165], [650, 165]], "ground");
      const c = (d) => Math.cos(rad(d)), four = [[x + y, "one"], [x - y, how === "mid" ? "one" : "two"], [y - x, "two"], [-x - y, how === "mid" ? "two" : "one"]];
      for (const [d, cls] of four) arrow(O, d, 1, how === "none" ? "plain" : `faded ${cls}`);
      let s = "Four pushes of strength 1.";
      if (how === "mid") {
        arrow(O, x, 2 * c(y), "one"), arrow(O, -x, 2 * c(y), "two");
        s = `Upper pair and lower pair: each makes $${(2 * c(y)).toFixed(3)}$. The two together make $2f(y)\\cdot2f(x) = ${(4 * c(x) * c(y)).toFixed(3)}$ along the line.`;
      } else if (how === "out") {
        const e = arrow([O[0], O[1] - 9], 0, 2 * c(x - y), "two");
        arrow([e[0], O[1] - 9], c(x + y) >= 0 ? 0 : 180, 2 * Math.abs(c(x + y)), "one");
        s = `Outer pair $2f(x+y) = ${(2 * c(x + y)).toFixed(3)}$, inner pair $2f(x-y) = ${(2 * c(x - y)).toFixed(3)}$. Together $${(2 * c(x + y) + 2 * c(x - y)).toFixed(3)}$.`;
      }
      says.innerHTML = inline(`${s}`);
    };
    box.append(says, choice([["none", "All four"], ["mid", "Upper pair, lower pair"], ["out", "Outer pair, inner pair"]], how, (v) => ((how = v), draw())), slider("The angle $x$", 0, 90, 5, x, (v) => ((x = v), draw())), slider("The angle $y$", 0, 45, 5, y, (v) => ((y = v), draw())));
    draw();
  },

  crews(box) {
    let e = 0.25;
    const svg = picture(box, "0 0 660 380", "Race times against the number of rowers, both on scales of factors"), g = group(svg), says = line(), px = (n) => 90 + 170 * Math.log2(n), py = (t) => 40 + (290 * Math.log(410 / t)) / Math.log(410 / 290);
    const draw = () => {
      g.replaceChildren();
      for (const t of [300, 330, 360, 390]) path(g, [[70, py(t)], [630, py(t)]], "gridline"), text(g, 62, py(t) + 6, `${Math.floor(t / 60)}:${String(t % 60).padStart(2, "0")}`, "word word--end");
      for (const n of [1, 2, 4, 8]) text(g, px(n), 368, `${n}`);
      const { c, miss } = X.crewLine(e), y = (n) => py(c * n ** -e);
      const seen = between(-0.12, 3.12, 240).map((l) => [px(2 ** l), y(2 ** l)]).filter(([, v]) => v > 6 && v < 346);
      path(g, seen, "fit");
      for (const [n, t] of X.crews) S("circle", { cx: px(n), cy: py(t), r: 9, class: n === 1 ? "race race--one" : "race" }, g);
      says.innerHTML = inline(`The time falls like the power $${e.toFixed(3)}$ of the crew. The line misses the full points by up to **${(100 * miss).toFixed(1)}%**.`);
    };
    box.append(says, slider("The exponent", 0, 0.3, 0.005, e, (v) => ((e = v), draw())), el('<p class="key">Across: the number of rowers. Up: the time in minutes and seconds. The hollow point is the single rower with two oars.</p>'));
    draw();
  },

  speeds(box) {
    let K = 1, step = 0.5, v = 0, n = 0;
    const svg = picture(box, "0 0 660 150", "The velocity on a line of numbers"), g = group(svg), says = line(), px = (s) => 330 + 100 * s;
    let past = [0];
    const draw = () => {
      g.replaceChildren();
      path(g, [[10, 80], [650, 80]], "ground");
      for (const s of [-3, -2, -1, 0, 1, 2, 3]) path(g, [[px(s), 72], [px(s), 88]], "ground"), text(g, px(s), 118, String(s).replace("-", "−"));
      if (K === 1) for (const s of [-1, 1]) path(g, [[px(s), 24], [px(s), 100]], "border");
      past.forEach((s, i) => Math.abs(s) <= 3.2 && S("circle", { cx: px(s), cy: 80, r: i === past.length - 1 ? 12 : 5, class: i === past.length - 1 ? "point" : "was" }, g));
      const far = Math.abs(v) > 3.2 ? " It is outside the picture." : "";
      says.innerHTML = inline(Number.isNaN(v) ? "$1 + Kvw$ is $0$. There is no such velocity." : `After ${n} ${n === 1 ? "step" : "steps"} the velocity is **${(Math.abs(v) < 5e-13 ? 0 : v).toFixed(K === 1 ? 10 : 4).replace("-", "−")}**.${far}`);
    };
    const reset = () => ((v = 0), (n = 0), (past = [0]), draw());
    box.append(says, buttons([["Add the step", () => { if (Number.isNaN(v)) return; v = X.plus(v, step, K); n++; if (!Number.isNaN(v)) past = [...past.slice(-7), v]; draw(); }], ["Begin at 0", reset]]), slider("The step", 0.1, 0.9, 0.1, step, (s) => ((step = s), draw())), choice([[1, "$K = 1$"], [0, "$K = 0$"], [-1, "$K = -1$"]], K, (k) => ((K = k), reset())));
    draw();
  },
};
