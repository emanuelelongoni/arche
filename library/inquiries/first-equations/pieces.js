// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, group, inline } from "../draw.js";
import * as X from "./math.js";

const text = (g, x, y, says, cls = "word") => (S("text", { x, y, class: cls }, g).textContent = says);
const path = (g, pts, cls) => S("path", { d: `M${pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`, class: cls }, g);
const between = (a, b, n) => X.range(n + 1).map((i) => a + ((b - a) * i) / n);
const spaced = (n) => String(Math.round(n)).replace(/\B(?=(\d{3})+(?!\d))/g, "\u2009");

export const pieces = {
  beetles(box) {
    let n = 4, w = 0, hunt = null;
    const svg = picture(box, "0 0 660 440", "Beetles that hunt each other, and their ways"), g = group(svg), says = line();
    const tones = ["#96321f", "#33475b", "#b8860b", "#2f7d32", "#6a4fb0", "#a3195b", "#0e5a6b", "#8d6e3f", "#5b6570", "#6b8e00"];
    const draw = () => {
      g.replaceChildren();
      let now, ways, end;
      const H = 0.002;
      if (n === 0) {
        hunt ??= X.hunt(X.crowd, H);
        const k = Math.round((w / 100) * (hunt.length - 1)), at = ([x, y]) => [330 + 205 * (x - 1), 220 - 205 * (y - 1)];
        now = hunt[k].map(at);
        ways = X.range(10).map((i) => hunt.slice(0, k + 1).filter((_, j) => j % 8 === 0 || j === k).map((p) => at(p[i])));
        const left = new Set(hunt[k].map((p) => p.map((v) => v.toFixed(6)).join())).size;
        says.innerHTML = inline(`Each has walked $${(k * H).toFixed(2)}$. The ten distances add up to $${k === hunt.length - 1 ? "0" : X.perimeter(hunt[k]).toFixed(2)}$. ${k === hunt.length - 1 ? "All are together." : left < 10 ? `There are ${left} places left where somebody is.` : ""}`);
      } else {
        end = 1 / X.loss(n);
        const walked = (w / 100) * end, l = X.sideAfter(n, walked), z = n === 6 ? 200 : 300, at = ([x, y]) => [330 + z * x, (n === 3 ? 260 : 220) - z * y];
        now = X.regular(n, l).map(at);
        const steps = l > 0 ? between(0, Math.min(14, Math.log(1 / l)), 260) : between(0, 14, 400);
        ways = X.range(n).map((i) => steps.map((s) => at(X.regular(n, Math.exp(-s))[i])));
        says.innerHTML = inline(`Each has walked $${walked.toFixed(2)}$. The side is now $${l.toFixed(2)}$.`);
      }
      for (let i = 0; i < ways.length; i++) path(g, ways[i], "trail").setAttribute("style", `stroke:${tones[i]}`);
      path(g, [...now, now[0]], "sides");
      now.forEach(([x, y], i) => S("circle", { cx: x, cy: y, r: 9, style: `fill:${tones[i]}` }, g));
    };
    const s = slider("Let them walk", 0, 100, 1, 0, (v) => ((w = v), draw()));
    box.append(says, s, choice([[3, "3"], [4, "4"], [6, "6"], [0, "10, anywhere"]], n, (v) => ((n = v), (w = 0), (s.querySelector("input").value = 0), draw())));
    draw();
  },

  rope(box) {
    let t = 1, mu = 0.3, hand = 100;
    const svg = picture(box, "0 0 660 330", "A rope round a post, seen from above. It is drawn thicker where it pulls more"), g = group(svg), says = line();
    const draw = () => {
      g.replaceChildren();
      const c = [330, 165], R = 62, wide = (a) => 2 + 2.6 * Math.log(X.pull(1, mu, a) + 0.0001), full = t * 2 * Math.PI, rad = (a) => R + 6 + (a / (2 * Math.PI)) * 13;
      S("circle", { cx: c[0], cy: c[1], r: R, class: "post" }, g);
      const p = (a) => [c[0] + rad(a) * Math.sin(a), c[1] + rad(a) * Math.cos(a)];
      // the hand pulls from the left at the bottom; the rope goes round against the clock and leaves along its direction
      const hold = p(0);
      S("path", { d: `M20 ${hold[1]}H${hold[0]}`, class: "rope", "stroke-width": Math.max(2, wide(0)) }, g);
      const N = Math.max(1, Math.ceil(t * 40));
      for (let i = 0; i < N; i++) { const a = (full * i) / N, b = (full * (i + 1)) / N; path(g, [p(a), p((a + b) / 2), p(b)], "rope").setAttribute("stroke-width", Math.max(2, wide(a / (2 * Math.PI)))); }
      const e = p(full), dir = [Math.cos(full), -Math.sin(full)];
      const far = (k) => [e[0] + k * dir[0], e[1] + k * dir[1]];
      let k = 400; while (k > 10 && !(far(k)[0] < 655 && far(k)[0] > 5 && far(k)[1] > 5 && far(k)[1] < 325)) k -= 5;
      path(g, [e, far(k)], "rope").setAttribute("stroke-width", Math.max(2, wide(t)));
      text(g, 20, hold[1] + 32, "the hand", "word word--start");
      const P = X.pull(hand, mu, t);
      says.innerHTML = inline(`The hand pulls with $${hand}$ newtons. After $${String(t)}$ ${t === 1 ? "turn" : "turns"} the rope can hold up to **${spaced(P)} newtons**. That is the weight of ${P / 9.81 < 1000 ? `${spaced(P / 9.81)} kilograms` : `${(P / 9810).toFixed(1)} tons`}.`);
    };
    box.append(says, slider("Turns", 0, 5, 0.25, t, (v) => ((t = v), draw())), slider("The hand", 20, 300, 10, hand, (v) => ((hand = v), draw())), choice([[0.1, "a wet post"], [0.3, "iron"], [0.5, "rough wood"]], mu, (v) => ((mu = v), draw())), el('<p class="key">The three posts stand for the numbers 0.1, 0.3 and 0.5. Real ones differ.</p>'));
    draw();
  },

  lake(box) {
    let h = 0.2, x0 = 0.9, t = 0;
    const T = 40, svg = picture(box, "0 0 660 330", "The rate over the stock, and the stock in the course of time"), g = group(svg), says = line();
    const px = (x) => 30 + 250 * x, py = (r) => 120 - 560 * r, qx = (s) => 350 + (290 * s) / T, qy = (x) => 290 - 260 * x;
    const draw = () => {
      g.replaceChildren();
      const s = X.stock(x0, h, T), now = s[Math.round(t / 0.02)], r = X.rests(h);
      path(g, [[30, py(0)], [290, py(0)]], "axis"), path(g, between(0, 1, 60).map((x) => [px(x), py(X.grow(x, h))]), "curve");
      for (const x of r) S("circle", { cx: px(x), cy: py(0), r: 6, class: "restpt" }, g);
      const f = now > 0 ? X.grow(now, h) : 0, big = Math.min(60, Math.abs(f) * 400);
      if (big > 4) path(g, [[px(now), py(0)], [px(now) + Math.sign(f) * big, py(0)]], "go");
      S("circle", { cx: px(now), cy: py(0), r: 10, class: "fish" }, g);
      text(g, 30, 322, "empty", "word word--start"), text(g, 290, 322, "full", "word word--end");
      path(g, [[350, qy(0)], [645, qy(0)]], "axis"), path(g, [[350, qy(0)], [350, 20]], "axis");
      for (const x of r) path(g, [[350, qy(x)], [645, qy(x)]], "level");
      path(g, s.slice(0, Math.round(t / 0.02) + 1).filter((_, i) => i % 5 === 0 || i === Math.round(t / 0.02)).map((x, i) => [qx(Math.min(t, i * 0.1)), qy(x)]), "trace");
      S("circle", { cx: qx(t), cy: qy(now), r: 7, class: "fish" }, g);
      text(g, 645, 322, "time", "word word--end");
      const gone = now <= 0;
      says.innerHTML = inline(`At the time $${t.toFixed(0)}$ the stock is $${now.toFixed(3)}$. ${gone ? "The lake is empty." : Math.abs(f) < 5e-4 ? "It hardly changes." : f > 0 ? "It grows." : f > -0.03 ? "It falls slowly." : "It falls."}`);
    };
    box.append(says, slider("The catch $h$", 0, 0.3, 0.005, h, (v) => ((h = v), draw())), slider("The stock at the start", 0.05, 1, 0.05, x0, (v) => ((x0 = v), draw())), slider("Time", 0, T, 1, t, (v) => ((t = v), draw())));
    draw();
  },

  sharks(box) {
    let x0 = 2, e = 0, t = 4;
    const svg = picture(box, "0 0 660 340", "Small fish across and sharks upwards, and both in the course of time"), g = group(svg), says = line();
    const px = (x) => 30 + 58 * x, py = (y) => 310 - 58 * y, qx = (s) => 360 + 14 * s, qy = (v) => 310 - 58 * v;
    const draw = () => {
      g.replaceChildren();
      const start = [x0, 1], s = X.sea(...start, e, 20), k = Math.round(t / 0.01), now = s[k];
      path(g, [[30, 310], [320, 310]], "axis"), path(g, [[30, 310], [30, 20]], "axis");
      path(g, [[360, 310], [650, 310]], "axis");
      const thin = (a) => a.filter((_, i) => i % 4 === 0 || i === a.length - 1);
      path(g, thin(s).map(([x, y]) => [px(x), py(y)]), "loop");
      path(g, [[px(1 + e) - 8, py(1 - e)], [px(1 + e) + 8, py(1 - e)]], "cross"), path(g, [[px(1 + e), py(1 - e) - 8], [px(1 + e), py(1 - e) + 8]], "cross");
      S("circle", { cx: px(now[0]), cy: py(now[1]), r: 10, class: "fish" }, g);
      path(g, thin(s.slice(0, k + 1)).map(([x], i, a) => [qx(i === a.length - 1 ? t : i * 0.04), qy(x)]), "trace");
      path(g, thin(s.slice(0, k + 1)).map(([, y], i, a) => [qx(i === a.length - 1 ? t : i * 0.04), qy(y)]), "trace trace--shark");
      text(g, 320, 332, "small fish", "word word--end"), text(g, 40, 32, "sharks", "word word--start"), text(g, 650, 332, "time", "word word--end");
      const P = X.round(x0, e), still = Math.abs(x0 - 1) < 1e-9 && e === 0;
      says.innerHTML = inline(still ? "Both rates are $0$. Nothing changes." : `Small fish $${now[0].toFixed(2)}$, sharks $${now[1].toFixed(2)}$. ${t === 0 ? "This is the beginning." : e === 0 ? `One round takes the time $${P.toFixed(1)}$.` : "The cross is the point at which both would rest."}`);
    };
    box.append(el('<p class="key"><span class="k-fish">small fish</span> <span class="k-shark">sharks</span></p>'), says, slider("Small fish at the start", 0.2, 3, 0.1, x0, (v) => ((x0 = v), draw())), slider("The years pass", 0, 20, 0.1, t, (v) => ((t = v), draw())), slider("Fishing", 0, 0.5, 0.05, e, (v) => ((e = v), draw())));
    draw();
  },

  ridge(box) {
    let digits = [5], all = [0];
    const svg = picture(box, "0 0 660 420", "The slopes that the rule asks for, and one solution"), g = group(svg), says = line(), px = (t) => 30 + 70 * t, py = (x) => 190 - 42 * x;
    for (const t of between(0.25, 8.75, 17)) for (const x of between(-4.5, 4, 17)) {
      const s = x * x - t, a = Math.atan((s * 42) / 70), c = [px(t), py(x)];
      path(svg, [[c[0] - 11 * Math.cos(a), c[1] + 11 * Math.sin(a)], [c[0] + 11 * Math.cos(a), c[1] - 11 * Math.sin(a)]], "slope");
    }
    path(svg, [...between(3, 0, 60).map((r) => [px(r * r), py(r)]), ...between(0, 3, 60).map((r) => [px(r * r), py(-r)])], "zero");
    svg.append(g);
    const value = () => digits.reduce((s, d, i) => s + d / 10 ** (i + 1), 0), write = () => `0.${digits.join("")}`;
    const draw = () => {
      g.replaceChildren();
      const { pts, left, way } = X.ridge(value(), 9);
      path(g, pts.filter(([, x], i) => (i % 16 === 0 || i === pts.length - 1) && x < 4.45 && x > -5.3).map(([t, x]) => [px(t), py(x)]), "trace");
      says.innerHTML = inline(`$x(0) = ${write()}$. ${way > 0 ? `**Too high.** At the time $${left.toFixed(2)}$ it leaves the lane upwards, and it shoots away.` : way < 0 ? `**Too low.** At the time $${left.toFixed(2)}$ it falls below the upper branch.` : "It has not left the lane by the time $9$."}`);
    };
    const change = (d) => () => {
      let v = digits.reduce((s, k) => s * 10n + BigInt(k), 0n) + BigInt(d);
      const top = 10n ** BigInt(digits.length);
      if (v < 0n || v >= top) return;
      digits = String(v).padStart(digits.length, "0").split("").map(Number);
      draw();
    };
    box.append(says, buttons([["Last digit up", change(1)], ["Last digit down", change(-1)], ["One digit more", () => { if (digits.length < 15) digits.push(5); draw(); }], ["One digit less", () => { if (digits.length > 1) digits.pop(); draw(); }]]), el('<p class="key">Across: time from 0 to 9. Upwards: x.</p>'));
    draw();
  },

  wheel(box) {
    let n = 4, x = 0;
    const svg = picture(box, "0 0 660 320", "A wheel with straight sides on its road"), g = group(svg), says = line(), z = 78, O = [130, 120];
    const draw = () => {
      g.replaceChildren();
      const P = ([a, b]) => [O[0] + z * a, O[1] + z * b];
      if (n === 0) {
        // the spiral r = e^a on the line that falls by 45 degrees; the axle is at the distance a0 + x from the top of the road
        const a0 = 0.35 + x * 0.33, Q = ([a, b]) => [60 + 120 * a, 30 + 120 * b], t = Math.log(a0);
        S("path", { d: `M${Q([-0.2, -0.2])}L${Q([2.35, 2.35])}L${Q([-0.2, 2.35])}Z`, class: "earth" }, g);
        path(g, [[10, 30], [650, 30]], "axis");
        path(g, between(t - 7, t + 1.0, 400).map((a) => { const r = Math.exp(a), b = a - t; return Q([a0 + r * Math.sin(b), r * Math.cos(b)]); }), "rim rim--open");
        S("circle", { cx: Q([a0, 0])[0], cy: 30, r: 6, class: "axle" }, g);
        says.innerHTML = inline("The axle stays on its level. The road falls by $45^\\circ$, and the wheel is a spiral. It has been cut off here on the outside.");
        return;
      }
      const top = Math.sqrt(2), pts = between(-1.6, 6.8, 420).map((u) => P([u, X.road(n, u)]));
      S("path", { d: `M${pts.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L")}V320H0Z`, class: "earth" }, g);
      path(g, [[0, O[1]], [660, O[1]]], "axis");
      const c = X.corners(n, x).map(P);
      S("path", { d: `M${c.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L")}Z`, class: "rim" }, g);
      const a = P([x, 0]), b = P([x, X.road(n, x)]);
      path(g, [a, b], "spoke"), S("circle", { cx: a[0], cy: a[1], r: 6, class: "axle" }, g), S("circle", { cx: b[0], cy: b[1], r: 6, class: "touch" }, g);
      const deg = (X.turned(n, x) * 180) / Math.PI;
      says.innerHTML = inline(n === 3 ? "A triangle has a fitting road too, and its corner fits into the dip. But on the way there the corner would have to go through the next hump." : `The wheel has turned by $${deg.toFixed(0)}^\\circ$. It touches the road straight below the axle, at the depth $${X.road(n, x).toFixed(2)}$.`);
    };
    box.append(says, slider("Turn the wheel", 0, 4.8, 0.05, x, (v) => ((x = v), draw())), choice([[3, "3 sides"], [4, "4 sides"], [6, "6 sides"], [0, "a spiral"]], n, (v) => ((n = v), draw())));
    draw();
  },

  duck(box) {
    let p = 0.1, t = 0;
    const svg = picture(box, "0 0 660 400", "The lake, the duck and the fox"), g = group(svg), says = line(), c = [330, 200], R = 165;
    const draw = () => {
      g.replaceChildren();
      const at = (r, a) => [c[0] + R * r * Math.cos(a), c[1] - R * r * Math.sin(a)], e = X.escape(p);
      S("circle", { cx: c[0], cy: c[1], r: R, class: "water" }, g);
      S("circle", { cx: c[0], cy: c[1], r: R * p, class: "ring" }, g);
      // Time 0 to 60 percent: circling until the fox is opposite; after that the dash. If he is never opposite, she circles for three rounds.
      const T1 = e.opposite ? e.t1 : 6 * Math.PI * p, a = Math.min(1, t / 60) * T1, b = e.opposite ? Math.max(0, (t - 60) / 40) * e.duck : 0;
      const turn = a / p, fox = 4 * a, dir = T1 / p;
      const duck = b > 0 ? at(p + b, dir) : at(p, turn), f = fox + 4 * Math.min(b, Math.PI / 4);
      if (b > 0) path(g, [at(p, dir), duck], "trace");
      S("circle", { cx: duck[0], cy: duck[1], r: 10, class: "fish" }, g);
      const [fx, fy] = at(1.06, f);
      S("rect", { x: fx - 10, y: fy - 10, width: 20, height: 20, rx: 4, class: "fox" }, g);
      const head = `Her circle has the radius $${p.toFixed(2)}$. `;
      says.innerHTML = inline(head + (t < 60 ? (t === 0 ? "The fox stands on her side of the lake." : "She swims round, and he runs.") : !e.opposite ? "He keeps up with her. She never has him opposite." : t < 100 ? "He is opposite. Now she swims straight for the shore." : e.safe ? `**She is ashore.** She needed $${e.duck.toFixed(2)}$, and he needs $0.785$.` : `**He is there first.** She needed $${e.duck.toFixed(2)}$, and he needs only $0.785$.`));
    };
    box.append(says, slider("Her circle", 0.06, 0.34, 0.01, p, (v) => ((p = v), draw())), slider("The hunt", 0, 100, 1, t, (v) => ((t = v), draw())));
    draw();
  },
};
