// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const path = (points) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
const nice = (v, d = 3) => v.toFixed(d).replace(/^-(0\.?0*)$/, "$1").replace("-", "−");
const set = (s, v) => (s.querySelector("input").value = v);
const names = [["even", "The even string"], ["stair", "The rope in the stairwell"], ["wild", "A wild rope"]];

export const pieces = {
  rope(box) {
    let kind = "even", s = 1 / 7, x = 3 / 7;
    const svg = picture(box, "0 0 640 250", "A rope, lying on its side, with a push at one place"), g = group(svg), says = line(), px = (v) => 30 + 580 * v, y0 = 190;
    const put = (v) => Math.max(0.02, Math.min(0.98, v));
    const hand = grip(svg, { cls: "grip--you", step: 5.8, at: () => [px(s), y0 + 26], label: () => `Push at ${s.toFixed(2)}`, to: ([v]) => ((s = put((v - 30) / 580)), draw()) });
    const eye = grip(svg, { cls: "grip--eye", step: 5.8, at: () => [px(x), y0 + 26], label: () => `Look at ${x.toFixed(2)}`, to: ([v]) => ((x = put((v - 30) / 580)), draw()) });
    const draw = () => {
      const r = X.ropes[kind], top = 160 / Math.max(...X.range(41).map((i) => X.yielding(r, i / 40, i / 40))), y = (v) => y0 - top * v, d = X.yielding(r, x, s);
      g.replaceChildren();
      S("line", { x1: px(0), x2: px(1), y1: y0, y2: y0, class: "rope__rest" }, g);
      S("path", { d: path([...X.range(121).map((i) => i / 120), s].sort((a, b) => a - b).map((v) => [px(v), y(X.yielding(r, v, s))])), class: "rope__line" }, g);
      S("line", { x1: px(x), x2: px(x), y1: y0, y2: y(d), class: "rope__seen" }, g);
      for (const v of [0, 1]) S("circle", { cx: px(v), cy: y0, r: 6, class: "rope__end" }, g);
      text(g, px(0), 244, kind === "stair" ? "floor" : "0", "tick__name tick__first");
      text(g, px(1), 244, kind === "stair" ? "ceiling" : "1", "tick__name tick__last");
      hand.draw();
      eye.draw();
      says.innerHTML = `Pushed at ${s.toFixed(2)}, seen at ${x.toFixed(2)}: the rope gives way by <b>${d.toFixed(4)}</b>.`;
    };
    box.append(el('<p class="key"><span class="key__hand">the push</span> <span class="key__eye">where one looks</span></p>'), says, choice(names, kind, (v) => ((kind = v), draw())), buttons([["Exchange the two places", () => (([s, x] = [x, s]), draw())]]));
    draw();
  },

  drive(box) {
    let om = 0.5, s = 0.5;
    const svg = picture(box, "0 0 640 280", "The even string, pushed in time"), g = group(svg), says = line(), px = (v) => 30 + 580 * v, y0 = 130, y = (v) => y0 - 330 * Math.max(-0.375, Math.min(0.375, v));
    const hand = grip(svg, { cls: "grip--you", step: 5.8, at: () => [px(s), 256], label: () => `Push at ${s.toFixed(2)}`, to: ([v]) => ((s = Math.max(0.05, Math.min(0.95, Math.round((v - 30) / 5.8) / 100))), draw()) });
    const draw = () => {
      const near = Math.round(om), tone = Math.abs(om - near) < 1e-9 && near > 0, w = om * Math.PI, still = tone && Math.abs(Math.sin(w * s)) < 1e-9;
      g.replaceChildren();
      S("line", { x1: px(0), x2: px(1), y1: y0, y2: y0, class: "rope__rest" }, g);
      S("line", { x1: px(s), x2: px(s), y1: 240, y2: y0, class: "drive__arm" }, g);
      if (!tone) S("path", { d: path([...X.range(240).map((i) => i / 239), s].sort((a, b) => a - b).map((v) => [px(v), y(X.driven(w, v, s))])), class: "rope__line" }, g);
      if (!tone) S("circle", { cx: px(s), cy: y(X.driven(w, s, s)), r: 8, class: "drive__place" }, g);
      for (const v of [0, 1]) S("circle", { cx: px(v), cy: y0, r: 6, class: "rope__end" }, g);
      hand.draw();
      const d = tone ? 0 : X.driven(w, s, s);
      says.innerHTML = tone ? `The rhythm is ${near === 1 ? "" : near} π, and this is a tone. ${still ? "The hand is at a still point, so there are shapes for this push, more than one." : "For this push there is no shape."}` : `The rhythm is ${om.toFixed(2)} π. The pushed place moves by <b>${nice(d)}</b>, ${Math.abs(d) < 5e-4 ? "so it hardly moves at all" : d > 0 ? "with the push" : "<b>against the push</b>"}.${Math.max(...X.range(60).map((i) => Math.abs(X.driven(w, i / 59, s)))) > 0.375 ? " The swing is too wide for the picture." : ""}`;
    };
    box.append(says, slider("The rhythm $\\omega$", 0.02, 3.98, 0.02, om, (v) => ((om = v), draw())));
    draw();
  },

  shoot(box) {
    let kind = "even", l = 3;
    const svg = picture(box, "0 0 640 270", "A shot along the rope, and the path of its angle"), g = group(svg), says = line(), px = (v) => 16 + 350 * v, cx = 510, cy = 132;
    const draw = () => {
      const r = X.ropes[kind], { X: P, Y } = X.shot(r, l), a = X.lastAngle(r, l) / Math.PI, h = 105 / Math.max(...Y.map(Math.abs)), k = 105 / Math.max(...P.map(Math.abs)), n = Math.round(a), hit = n > 0 && Math.abs(l - X.tone(r, n)) < 0.006 * l;
      g.replaceChildren();
      S("line", { x1: px(0), x2: px(1), y1: cy, y2: cy, class: "rope__rest" }, g);
      S("path", { d: path(Y.map((v, i) => [px(X.PLACES[i]), cy - h * v])), class: "rope__line" }, g);
      S("line", { x1: px(1), x2: px(1), y1: cy, y2: cy - h * Y.at(-1), class: "shoot__miss" }, g);
      for (const v of [0, 1]) S("circle", { cx: px(v), cy, r: 6, class: "rope__end" }, g);
      S("line", { x1: cx - 122, x2: cx + 122, y1: cy, y2: cy, class: "rope__rest" }, g);
      S("line", { x1: cx, x2: cx, y1: cy - 118, y2: cy + 118, class: "rope__rest" }, g);
      S("path", { d: path(P.map((v, i) => [cx + k * v, cy - h * Y[i]])), class: "shoot__path" }, g);
      S("circle", { cx: cx + k, cy, r: 5, class: "rope__end" }, g);
      S("circle", { cx: cx + k * P.at(-1), cy: cy - h * Y.at(-1), r: 8, class: "shoot__point" }, g);
      says.innerHTML = `With λ = ${l.toFixed(1)} the angle at the upper end is <b>${a.toFixed(3)}</b> half turns. ${hit ? `This is a tone up to rounding, with <b>${n} ${n === 1 ? "belly" : "bellies"}</b>.` : "The shot misses."}`;
    };
    const s = slider("The number $\\lambda$", 0.1, 130, 0.1, l, (v) => ((l = v), draw()));
    box.append(says, s, choice(names, kind, (v) => ((kind = v), draw())), buttons([["The next tone", () => {
      const r = X.ropes[kind], n = Math.floor(X.lastAngle(r, l * 1.0001) / Math.PI + 1e-6) + 1, t = X.tone(r, n);
      l = t > 130 ? X.tone(r, 1) : t;
      set(s, l);
      draw();
    }]]));
    draw();
  },

  chain(box) {
    let l = 1;
    const svg = picture(box, "0 0 480 420", "A hanging chain in one rhythm, and threads with small weights"), g = group(svg), side = el("<div></div>"), says = line(), y = (v) => 372 - 330 * v, mid = 150;
    const draw = () => {
      const u = X.PLACES.map((v) => X.B(l * v)), k = X.CHAIN.findIndex((t) => Math.abs(t - l) < 0.006 * t), top = u.at(-1);
      g.replaceChildren();
      S("line", { x1: mid, x2: mid, y1: y(0), y2: y(1), class: "rope__rest" }, g);
      S("path", { d: path(u.map((v, i) => [mid + 110 * v, y(X.PLACES[i])])), class: "rope__line" }, g);
      S("line", { x1: mid - 40, x2: mid + 40, y1: y(1) - 9, y2: y(1) - 9, class: "chain__hand" }, g);
      S("circle", { cx: mid + 110 * top, cy: y(1), r: 7, class: "rope__end" }, g);
      S("line", { x1: 268, x2: 470, y1: y(1) - 9, y2: y(1) - 9, class: "chain__hand" }, g);
      X.CHAIN.slice(0, 3).forEach((t, i) => {
        const x = 296 + 72 * i, on = i === k;
        S("line", { x1: x, x2: x, y1: y(1) - 9, y2: y(1) + 330 / t, class: "chain__thread" }, g);
        S("circle", { cx: x, cy: y(1) + 330 / t, r: 9, class: on ? "chain__bob chain__on" : "chain__bob" }, g);
        text(g, x, 408, (1 / t).toFixed(3), "tick__name");
      });
      says.innerHTML = `λ = ${l.toFixed(2)}. At the hand the shape has the value <b>${nice(top)}</b>, if it is 1 at the free end. ${k >= 0 ? `It fits the hand, up to rounding. This is tone number <b>${k + 1}</b>, with ${k} still ${k === 1 ? "point" : "points"} below the hand.` : "It does not fit the hand."}`;
    };
    const s = slider("The number $\\lambda$", 0.05, 40, 0.05, l, (v) => ((l = v), draw()));
    side.append(says, s, buttons(["first", "second", "third"].map((n, i) => [`The ${n} tone`, () => ((l = X.CHAIN[i]), set(s, l), draw())])));
    box.append(side);
    draw();
  },

  mix(box) {
    let kind = "stair", n = 1, k = 144;
    const svg = picture(box, "0 0 640 270", "A kinked rope and a mixture of tones"), g = group(svg), says = line(), px = (v) => 30 + 580 * v, y0 = 205;
    const hand = grip(svg, { cls: "grip--you", step: 580 / 48, at: () => [px(k / 480), y0 + 30], label: () => `The kink is at ${(k / 480).toFixed(2)}`, to: ([v]) => ((k = 10 * Math.max(3, Math.min(45, Math.round((48 * (v - 30)) / 580)))), draw()) });
    const draw = () => {
      const r = X.ropes[kind], f = X.PLACES.map((v) => X.yielding(r, v, k / 480)), m = X.mixture(r, k, n), h = 165 / Math.max(...X.range(41).map((i) => X.yielding(r, i / 40, i / 40))), M = (a) => X.product(r, a, a), rest = M(f.map((v, i) => v - m[i])) / M(f);
      g.replaceChildren();
      S("line", { x1: px(0), x2: px(1), y1: y0, y2: y0, class: "rope__rest" }, g);
      S("path", { d: path(f.map((v, i) => [px(X.PLACES[i]), y0 - h * v])), class: "mix__goal" }, g);
      S("path", { d: path(m.map((v, i) => [px(X.PLACES[i]), y0 - h * v])), class: "rope__line" }, g);
      for (const v of [0, 1]) S("circle", { cx: px(v), cy: y0, r: 6, class: "rope__end" }, g);
      hand.draw();
      says.innerHTML = `${n} ${n === 1 ? "tone" : "tones"}. Of the size M of the shape there remains <b>${rest < 1e-5 ? "less than 0.001%" : `${(100 * rest).toFixed(3)}%`}</b>. At the kink ${nice(m[k], 4)} of ${f[k].toFixed(4)} are reached.`;
    };
    box.append(says, slider("Number of tones", 1, 16, 1, n, (v) => ((n = v), draw())), choice(names, kind, (v) => ((kind = v), draw())));
    draw();
  },

  sums(box) {
    let kind = "even", n = 1;
    const svg = picture(box, "0 0 640 190", "The mean yielding, and the reciprocals of the tones one after the other"), g = group(svg), says = line();
    const all = () => (kind === "chain" ? [1, X.CHAIN] : [X.meanYield(X.ropes[kind]), X.range(12).map((i) => X.tone(X.ropes[kind], i + 1))]);
    const draw = () => {
      const [T, l] = all(), k = 600 / T;
      let x = 20;
      g.replaceChildren();
      text(g, 20, 24, "from pushes", "sums__name");
      S("rect", { x: 20, y: 34, width: 600, height: 38, class: "sums__push" }, g);
      text(g, 20, 112, "from tones", "sums__name");
      S("rect", { x: 20, y: 122, width: 600, height: 38, class: "sums__frame" }, g);
      l.slice(0, n).forEach((t, i) => {
        S("rect", { x, y: 122, width: Math.max(0.5, k / t - 1), height: 38, class: i % 2 ? "sums__odd" : "sums__tone" }, g);
        x += k / t;
      });
      const got = X.sum(l.slice(0, n).map((t) => 1 / t));
      says.innerHTML = `The pushes say <b>${T.toFixed(4)}</b>. The first ${n === 1 ? "tone gives" : `${n} tones give`} <b>${got.toFixed(4)}</b>, which is ${((100 * got) / T).toFixed(1)}%.`;
    };
    box.append(says, slider("Number of tones", 1, 12, 1, n, (v) => ((n = v), draw())), choice([...names, ["chain", "The hanging chain"]], kind, (v) => ((kind = v), draw())));
    draw();
  },
};
