// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const path = (points) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
const between = (lo, hi, n) => X.range(n + 1).map((i) => lo + ((hi - lo) * i) / n);
const drawn = (g, f, xs, px, py, cls) => S("path", { d: path(xs.map((x) => [px(x), py(f(x))])), class: cls }, g);
const flat = (g, px, y, lo = 0, hi = 1) => S("line", { x1: px(lo), x2: px(hi), y1: y, y2: y, class: "axis" }, g);
const thirds = [[1 / 2, "a half"], [1 / 3, "a third"], [2 / 3, "two thirds"], [1 / 4, "a quarter"], [3 / 4, "three quarters"]];
const snap = (a) => { const near = thirds.find(([v]) => Math.abs(v - a) < 0.012); return near ? near[0] : a; };
const spoken = (a) => (thirds.find(([v]) => v === a) || [0, a.toFixed(2)])[1];
const kept = (v) => Math.max(0.06, Math.min(0.94, v));

export const pieces = {
  pluck(box) {
    let a = 1 / 3, t = 0;
    const svg = picture(box, "0 0 640 300", "A plucked string between two walls, and its two halves"), g = group(svg), says = line(), px = (v) => 30 + 580 * v, y = (v) => 140 - 110 * v;
    const hand = grip(svg, { cls: "grip--you", step: 5.8, at: () => [px(a), 278], label: () => `Plucked at ${spoken(a)}`, to: ([v]) => ((a = snap(kept((v - 30) / 580))), draw()) });
    const draw = () => {
      const F = X.plucked(a), xs = between(0, 1, 400);
      g.replaceChildren();
      flat(g, px, y(0));
      drawn(g, (x) => F(x + t) / 2, xs, px, y, "faint");
      drawn(g, (x) => F(x - t) / 2, xs, px, y, "faint faint--two");
      drawn(g, (x) => X.strung(F, x, t), xs, px, y, "main");
      for (const v of [0, 1]) S("circle", { cx: px(v), cy: y(0), r: 6, class: "wall" }, g);
      hand.draw();
      const h = 1 / (2 * a * (1 - a));
      says.innerHTML = `Plucked at ${spoken(a)}, time ${t.toFixed(2)}. ${t === 0 ? "It is just let go." : t === 1 ? "A triangle again, upside down and mirrored." : t === 2 ? "Everything is as in the beginning." : `Whatever moves has the speed ${h.toFixed(2)}.`}`;
    };
    box.append(says, slider("The time $t$", 0, 2, 0.01, t, (v) => ((t = v), draw())));
    draw();
  },

  finger(box) {
    let a = 0.2, m = 2;
    const svg = picture(box, "0 0 640 300", "A plucked string, and what a finger leaves of it"), g = group(svg), says = line(), px = (v) => 30 + 580 * v, y = (v) => 150 - 110 * v;
    const hand = grip(svg, { cls: "grip--you", step: 5.8, at: () => [px(a), 278], label: () => `Plucked at ${spoken(a)}`, to: ([v]) => { const b = kept((v - 30) / 580), k = Math.round(b * m) / m; a = Math.abs(k - b) < 0.012 && k > 0 && k < 1 ? k : snap(b); draw(); } });
    const draw = () => {
      const F = X.plucked(a), G = X.fingered(F, m), xs = [...between(0, 1, 600), a].sort((p, q) => p - q), top = Math.max(...xs.map((x) => Math.abs(G(x))));
      g.replaceChildren();
      flat(g, px, y(0));
      drawn(g, F, xs, px, y, "faint");
      drawn(g, G, xs, px, y, "main");
      for (const v of [0, 1]) S("circle", { cx: px(v), cy: y(0), r: 6, class: "wall" }, g);
      S("path", { d: `M${px(1 / m) - 12} ${y(0) + 34}L${px(1 / m)} ${y(0) + 9}L${px(1 / m) + 12} ${y(0) + 34}Z`, class: "touch" }, g);
      hand.draw();
      says.innerHTML = top < 1e-9 ? "Nothing is left. <b>The string is silent.</b>" : `What is left has the height <b>${top.toFixed(2)}</b>. It stands still under the finger, and the string goes on singing.`;
    };
    box.append(el('<p class="key"><span class="key__hand">the pluck</span> <span class="key__touch">the finger</span></p>'), says, choice([[2, "Finger at a half"], [3, "a third"], [4, "a quarter"], [5, "a fifth"]], m, (v) => ((m = v), draw())));
    draw();
  },

  clap(box) {
    let d = 3;
    const svg = picture(box, "0 0 640 400", "What three listeners hear in the course of time"), g = group(svg), says = line(), px = (t) => 30 + 48 * t, rows = [["on a line", X.heardLine, 1], ["in a plane", X.heardPlane, 0.42], ["in space", X.heardSpace, 0.14]];
    const draw = () => {
      g.replaceChildren();
      rows.forEach(([name, f, top], i) => {
        const y0 = 112 + 124 * i, ts = [...between(0.01, 12, 480), d - 1, d + 1].sort((p, q) => p - q);
        S("rect", { x: px(d - 1), y: y0 - 88, width: 96, height: 88, class: "clap__pass" }, g);
        flat(g, px, y0, 0, 12.3);
        drawn(g, (t) => f(d, t), ts, px, (v) => y0 - (80 * v) / top, "main");
        text(g, 636, y0 - 92, name, "name name--last");
      });
      for (const t of [0, 2, 4, 6, 8, 10, 12]) text(g, px(t), 388, t, "tick");
      says.innerHTML = `At the distance ${d.toFixed(1)}, at the time 12: on the line <b>${X.heardLine(d, 12).toFixed(3)}</b>, in the plane <b>${X.heardPlane(d, 12).toFixed(3)}</b>, in space <b>${X.heardSpace(d, 12).toFixed(3)}</b>.`;
    };
    box.append(el('<p class="key">Time runs to the right. In the shaded time the news from the clap is passing. Each row has a scale of its own.</p>'), says, slider("The distance $d$", 1.5, 9, 0.1, d, (v) => ((d = v), draw())));
    draw();
  },

  twins(box) {
    let k = 0;
    const svg = picture(box, "0 0 640 270", "The temperatures of two rods"), g = group(svg), says = line();
    const draw = () => {
      const t = 0.02 * 10 ** (k / 100), w = Math.max(2.4, 3.2 * Math.sqrt(2 * t)), px = (x) => 320 + (290 * x) / w, xs = between(-w, w, 400), top = X.one(0, t), y = (v) => 235 - (205 * v) / top, q = X.two(0, t) / X.one(0, t);
      g.replaceChildren();
      flat(g, px, 235, -w, w);
      drawn(g, (x) => X.one(x, t), xs, px, y, "other");
      drawn(g, (x) => X.two(x, t), xs, px, y, "main");
      for (const v of [-1, 0, 1]) S("line", { x1: px(v), x2: px(v), y1: 230, y2: 242, class: "tickline" }, g);
      text(g, px(1), 264, "1", "tick");
      text(g, px(-1), 264, "−1", "tick");
      const s = t * 4.35;
      says.innerHTML = `Time ${t < 1 ? t.toFixed(2) : t.toFixed(1)}, for iron ${s < 60 ? `${s.toFixed(1)} seconds` : `${(s / 60).toFixed(1)} minutes`}. In the middle the second rod has <b>${(100 * q).toFixed(1)}%</b> of the temperature of the first.`;
    };
    box.append(el('<p class="key"><span class="key__other">all heat from one point</span> <span class="key__hand">from two points</span></p>'), says, slider("The time runs", 0, 340, 1, k, (v) => ((k = v), draw())));
    draw();
  },

  back(box) {
    let kind = "two", t = 0.01, waves = 4, step = 0.01;
    const svg = picture(box, "0 0 640 300", "The start of a rod, its temperature now, and the start as calculated backwards"), g = group(svg), says = line(), px = (v) => 30 + 580 * v, y = (v) => 215 - 1.55 * Math.max(-45, Math.min(130, v));
    const draw = () => {
      const f = X.start(kind), now = X.fromShares(X.shares(f, 100), t), r = X.read(now, step), b = X.back(r, t, waves), off = Math.max(...b.map((v, i) => Math.abs(v - f[i]))), xs = X.range(X.N + 1), p = (u) => path(xs.map((i) => [px(i / X.N), y(u[i])]));
      g.replaceChildren();
      flat(g, px, y(0));
      S("path", { d: p(f), class: "other" }, g);
      S("path", { d: p(r), class: "faint" }, g);
      S("path", { d: p(b), class: "main" }, g);
      for (const v of [0, 1]) S("circle", { cx: px(v), cy: y(0), r: 6, class: "wall" }, g);
      says.innerHTML = `Calculated backwards with ${waves} ${waves === 1 ? "wave" : "waves"}, the start is wrong by up to <b>${off < 1000 ? off.toFixed(off < 10 ? 1 : 0) : off < 1e6 ? Math.round(off).toLocaleString("en-US") : "more than a million"}</b> degrees.`;
    };
    box.append(el('<p class="key"><span class="key__other">the start</span> <span class="key__faint">the temperature now</span> <span class="key__hand">calculated backwards</span></p>'), says, slider("Number of waves", 1, 24, 1, waves, (v) => ((waves = v), draw())), choice([["two", "Two hot spots"], ["step", "A hot piece"], ["hill", "A gentle hill"]], kind, (v) => ((kind = v), draw())), choice([[0.002, "Time 0.002"], [0.01, "0.01"], [0.05, "0.05"]], t, (v) => ((t = v), draw())), choice([[1, "Read to 1 degree"], [0.01, "to 0.01"], [0.000001, "to a millionth"]], step, (v) => ((step = v), draw())));
    draw();
  },

  shadow(box) {
    let z = [0.35, 0.2], a = 3.9, b = 5.3;
    const svg = picture(box, "0 0 440 440", "A round plate with a hot arc, and the shadow of the arc through a point"), side = el("<div></div>"), g = group(svg), says = line(), px = ([x, y], k = 1) => [220 + 180 * k * x, 220 - 180 * k * y], on = (w) => [Math.cos(w), Math.sin(w)], from = ([x, y]) => Math.atan2(220 - y, x - 220);
    const curve = (p, q, k = 1) => path(between(0, X.arc(p, q), 90).map((s) => px(on(p + s), k)));
    const ends = [[() => a, (w) => X.arc(w, b) > 0.15 && X.arc(w, b) < 6.13 && (a = w), "One end of the hot arc"], [() => b, (w) => X.arc(a, w) > 0.15 && X.arc(a, w) < 6.13 && (b = w), "The other end of the hot arc"]].map(([at, to, name]) => grip(svg, { cls: "grip--rim", step: 8, at: () => px(on(at())), label: () => name, to: (v) => (to(from(v)), draw()) }));
    const hand = grip(svg, { cls: "grip--you", step: 6, at: () => px(z), label: () => "The point", to: ([x, y]) => { const u = [(x - 220) / 180, (220 - y) / 180], r = Math.hypot(...u); z = r > 0.96 ? u.map((v) => (0.96 * v) / r) : u; draw(); } });
    const draw = () => {
      const p = X.behind(z, a), q = X.behind(z, b);
      g.replaceChildren();
      S("circle", { cx: 220, cy: 220, r: 180, class: "plate" }, g);
      for (const [s, e] of [[a, p], [b, q]]) { const [x1, y1] = px(on(s)), [x2, y2] = px(on(e)); S("line", { x1, y1, x2, y2, class: "ray" }, g); }
      S("path", { d: curve(a, b), class: "hot" }, g);
      S("path", { d: curve(p, q, 1.07), class: "cast" }, g);
      ends.forEach((e) => e.draw());
      hand.draw();
      says.innerHTML = `The hot arc covers ${((100 * X.arc(a, b)) / (2 * Math.PI)).toFixed(0)}% of the rim. Its shadow covers <b>${((100 * X.arc(p, q)) / (2 * Math.PI)).toFixed(1)}%</b> of the rim, so it is <b>${X.plateHeat(z, a, b).toFixed(1)} degrees</b> at the point.`;
    };
    side.append(el('<p class="key"><span class="key__hot">the hot arc</span> <span class="key__cast">its shadow</span></p>'), says, buttons([["The point in the middle", () => ((z = [0, 0]), draw())]]));
    box.append(side);
    draw();
  },

  films(box) {
    let t = 0;
    const svg = picture(box, "0 0 640 300", "Two films of values that move with their own speed"), g = group(svg), says = line(), px = (x) => 90 + 170 * x;
    const draw = () => {
      g.replaceChildren();
      [["The first film", [[-0.5, 1], [0.5 + t / 2, 1], [0.5 + t / 2, 0], [3.2, 0]], 125], ["The second film", t < 1 ? [[-0.5, 1], [t, 1], [1, 0], [3.2, 0]] : [[-0.5, 1], [0.5 + t / 2, 1], [0.5 + t / 2, 0], [3.2, 0]], 265]].forEach(([name, p, y0]) => {
        const at = p.map(([x, v]) => [px(x), y0 - 85 * v]);
        S("path", { d: `${path(at)}L${px(3.2)} ${y0}L${px(-0.5)} ${y0}Z`, class: "film__fill" }, g);
        flat(g, px, y0, -0.5, 3.2);
        S("path", { d: path(at), class: "main" }, g);
        text(g, 634, y0 - 92, name, "name name--last");
      });
      for (const v of [0, 1, 2, 3]) text(g, px(v), 292, v, "tick");
      says.innerHTML = `Second ${t.toFixed(2)}. ${t < 1 ? `On its ramp the second film falls with the slope −${(1 / (1 - t)).toFixed(1)}.` : "The two pictures are <b>the same</b>."}`;
    };
    box.append(says, slider("The time $t$", 0, 3, 0.01, t, (v) => ((t = v), draw())));
    draw();
  },

  rub(box) {
    let t = 0.5, e = 0.05;
    const svg = picture(box, "0 0 640 240", "The two films with friction, drawn over each other"), g = group(svg), says = line(), px = (x) => 110 + 145 * x, y = (v) => 195 - 160 * v;
    const draw = () => {
      const xs = between(-0.7, 3.6, 150), one = xs.map((x) => X.rubbed(1, x, t, e, 500)), two = xs.map((x) => X.rubbed(2, x, t, e, 500)), off = Math.max(...one.map((v, i) => Math.abs(v - two[i]))), p = (u) => path(xs.map((x, i) => [px(x), y(u[i])]));
      g.replaceChildren();
      flat(g, px, y(0), -0.7, 3.6);
      S("path", { d: p(one), class: "other" }, g);
      S("path", { d: p(two), class: "main" }, g);
      for (const v of [0, 1, 2, 3]) text(g, px(v), 226, v, "tick");
      says.innerHTML = `Second ${t.toFixed(1)}, friction ${e}. The greatest difference is about <b>${off >= 0.001 ? off.toFixed(3) : off > 1e-7 ? `${(off * 1e6).toFixed(off > 1e-5 ? 0 : 1)} millionths` : "less than a ten millionth"}</b>.`;
    };
    box.append(el('<p class="key"><span class="key__other">the first film</span> <span class="key__hand">the second film</span></p>'), says, slider("The time $t$", 0.1, 4, 0.1, t, (v) => ((t = v), draw())), choice([[0.2, "Friction 0.2"], [0.05, "0.05"], [0.02, "0.02"]], e, (v) => ((e = v), draw())));
    draw();
  },
};
