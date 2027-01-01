// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, inline, S, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const say = (node, words) => (node.innerHTML = inline(words));
const seg = (parent, a, b, cls) => S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const sign = (parent, [x, y], s) => (S("text", { x, y, class: "sign", "text-anchor": "middle", "dominant-baseline": "central" }, parent).textContent = s);
/** Points of the plane into the picture, with `k` units of the picture for 1. */
const plane = (k, ox = 0, oy = 0) => Object.assign(([x, y]) => [ox + k * x, oy - k * y], { back: ([x, y]) => [(x - ox) / k, (oy - y) / k], k });
const ring = (parent, at, m, cls) => dot(parent, at(m.c), at.k * m.r, cls);
const half = (at, a, b) => { const p = at([a, 0]), q = at([b, 0]), r = (q[0] - p[0]) / 2; return `M${p[0].toFixed(2)} ${p[1]}A${r.toFixed(2)} ${r.toFixed(2)} 0 0 1 ${q[0].toFixed(2)} ${q[1]}`; };

export const pieces = {
  wedge(box) {
    const svg = picture(box, "-300 -300 600 600", "Two flat mirrors from above, and all raisins"), says = line();
    let a = 100, t = 30, n = 3;
    const g = S("g", {}, svg), R = 190, on = (w, r) => [r * Math.cos(w * X.RAD), -r * Math.sin(w * X.RAD)];
    const hand = grip(svg, { cls: "raisin", step: 8, label: () => `The raisin, at the angle ${Math.round(t)} degrees`, at: () => on(t, R), to: ([x, y]) => { const w = Math.atan2(-y, x) / X.RAD; if (w > 2 && w < a - 2) (t = Math.round(w)), show(); } });
    const show = () => {
      g.replaceChildren();
      const p = on(0, 270), q = on(a, 270);
      S("path", { d: `M0 0L${p}A270 270 0 0 0 ${q}Z`, class: "rm-room" }, g);
      const all = X.between(a, t, n);
      for (const first of [0, 1]) for (let k = 1, w = first * a; k <= Math.min(n, 24); k++) (w += (first ? 1 : -1) * a), seg(g, [0, 0], on(w, 270), "rm-hair");
      seg(g, [0, 0], p, "rm-mirror");
      seg(g, [0, 0], q, "rm-mirror");
      const inside = X.inRoom(all, a);
      all.slice(1).forEach((w) => dot(g, on(w, R), 9, inside.includes(w) ? "rm-found" : "rm-image"));
      hand.draw();
      say(says, X.sayWedge(a, t, n));
    };
    const angle = slider("Angle between the mirrors", 20, 170, 1, a, (v) => ((a = v), (t = Math.min(t, a - 3)), (says2.textContent = `${a} degrees`), show())), says2 = el(`<p class="rm-now">${a} degrees</p>`);
    box.append(says, angle, says2, slider("Reflections at most", 0, 60, 1, n, (v) => ((n = v), show())));
    show();
  },

  two(box) {
    const svg = picture(box, "-330 -230 660 460", "Two round mirrors and the images of a raisin"), says = line();
    let d = 2.6, n = 3, z = [1.2, 1.1];
    const g = S("g", {}, svg), at = () => plane(125, (-125 * d) / 2, 0);
    const hand = grip(svg, { cls: "raisin", step: 6, label: () => `The raisin, at ${z.map((x) => X.say(x, 2)).join(", ")}`, at: () => at()(z), to: (p) => { const v = at().back(p); if (Math.abs(p[0]) < 320 && Math.abs(p[1]) < 220 && X.twoMirrors(d).every((m) => X.far(v, m.c) > 1.02)) (z = v), show(); } });
    const show = () => {
      g.replaceChildren();
      const P = at(), m = X.twoMirrors(d);
      m.forEach((k) => ring(g, P, k, "rm-round"));
      if (d >= 2) for (const f of [0, 1]) { let k = m[f]; const list = []; for (let j = 1; j < Math.min(n, 9); j++) { let c = m[(f + j) % 2]; for (let i = j - 1; i >= 0; i--) c = X.reflectCircle(m[(f + i) % 2], c); list.push(c); } list.forEach((c) => c.r * P.k > 0.6 && ring(g, P, c, "rm-hoop")); }
      for (const f of [0, 1]) X.chain(m, z, n, f).forEach((p, j) => X.finite(p) && dot(g, P(p), Math.max(2.6, 8 - 0.5 * j), "rm-image"));
      hand.draw();
      say(says, X.sayTwo(d, z, n));
    };
    const free = () => { const m = X.twoMirrors(d); if (m.some((k) => X.far(z, k.c) <= 1.02)) z = [d / 2, 1.3]; };
    box.append(says, slider("Distance of the centres", 1, 3.2, 0.01, d, (v) => ((d = v), free(), show())), slider("Reflections", 0, 40, 1, n, (v) => ((n = v), show())), buttons([["Let them touch", () => { d = 2; box.querySelector("input").value = 2; free(); show(); }]]));
    show();
  },

  balls(box) {
    const svg = picture(box, "-330 -170 660 340", "Two metal balls and the charges in them"), says = line();
    let D = 2.5, n = 0;
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const P = plane(Math.min(120, 620 / (D + 2)), 0, 0), at = Object.assign(([x, y]) => P([x - D / 2, y]), { k: P.k });
      ring(g, at, X.circle(0, 0, 1), "rm-ball");
      ring(g, at, X.circle(D, 0, 1), "rm-ball");
      X.charges(D, n).forEach(([x, q], k) => {
        const r = Math.max(1.5, 17 * Math.sqrt(Math.abs(q)));
        for (const p of [x, D - x]) dot(g, at([p, 0]), r, q > 0 ? "rm-plus" : "rm-minus");
      });
      say(says, X.sayBalls(D, n));
    };
    const now = el(`<p class="rm-now">Distance ${X.say(D, 2)}</p>`);
    const dist = slider("Distance of the centres", 2, 5, 0.01, D, (v) => ((D = v), (now.textContent = `Distance ${X.say(D, 2)}`), show()));
    box.append(says, dist, now, buttons([["One more image", () => ((n = Math.min(n + 1, 400)), show())], ["Ten more", () => ((n = Math.min(n + 10, 400)), show())], ["Without images", () => ((n = 0), show())], ["Let them touch", () => { D = 2; dist.querySelector("input").value = 2; now.textContent = "Distance 2.00"; show(); }]]));
    show();
  },

  room(box) {
    const svg = picture(box, "-330 -215 660 250", "The half plane with the rooms between three mirrors"), says = line();
    const START = [[0.311, 0.013], [-0.633, 0.012], [0.654, 0.009], [-1.363, 0.033], [0.674, 0.014]];
    let round = 0, z = START[0], steps = 0, trail = [{ z }];
    const at = plane(165, -82.5, 15), web = S("g", {}, svg);
    S("path", { d: `M${at([0, 1.4])}L${at([0, 0])}A82.5 82.5 0 0 1 ${at([1, 0])}L${at([1, 1.4])}Z`, class: "rm-room" }, web);
    for (const shift of [-2, -1, 0, 1, 2]) for (const [p, q, r, s] of X.walls(0.02)) S("path", { d: half(at, p / q + shift, r / s + shift), class: "rm-hair" }, web);
    for (const x of [-1, 2]) seg(web, at([x, 0]), at([x, 1.4]), "rm-hair");
    for (const x of [0, 1]) seg(web, at([x, 0]), at([x, 1.4]), "rm-mirror");
    S("path", { d: half(at, 0, 1), class: "rm-mirror rm-open" }, web);
    seg(web, at([-1.5, 0]), at([2.5, 0]), "rm-edge");
    const track = S("g", {}, svg);
    const hand = grip(svg, { cls: "raisin", step: 4, label: () => `The point, at ${X.say(z[0])} on the line, its height is ${X.sayHeight(z[1])}`, at: () => at(z), to: (p) => { const v = at.back(p); if (v[1] > 0.006 && v[1] < 1.36 && v[0] > -1.48 && v[0] < 2.48) (z = v), (steps = 0), (trail = [{ z }]), track.replaceChildren(), show("Moved. "); } });
    const show = (last = "") => (hand.draw(), say(says, X.sayRoom(z, steps, last)));
    const go = (k) => {
      if (X.behind(z) < 0) return show("There is nothing more to do. ");
      trail = X.go(trail, k);
      const v = trail.at(-1).z;
      const up = ["It went down. ", "The height stayed. ", "It went up. "][X.rise(k, z) + 1];
      seg(track, at(z), at(v), "rm-way");
      dot(track, at(z), 5, "rm-image");
      (z = v), steps++, show(up + (v[0] < -1.5 || v[0] > 2.5 || v[1] > 1.39 ? "It is outside of the picture now. " : ""));
    };
    box.append(says, buttons([["Left line", () => go(0)], ["Right line", () => go(1)], ["Circle", () => go(2)], ["Another point", () => ((round = (round + 1) % START.length), (z = START[round]), (steps = 0), (trail = [{ z }]), track.replaceChildren(), show())]]));
    show();
  },

  address(box) {
    const svg = picture(box, "-330 -200 660 260", "The room above the number, and the rooms below it"), says = line();
    const LIST = [[Math.SQRT2 - 1, "$\\sqrt2 - 1$"], [Math.PI - 3, "$\\pi - 3$"], [Math.E - 2, "$e - 2$"], [Math.sqrt(3) - 1, "$\\sqrt3 - 1$"], [13 / 31, "$\\frac{13}{31}$"]];
    let x = LIST[0][0], word = "", at = X.TOP, note = "";
    const g = S("g", {}, svg);
    const value = ([p, q]) => p / q, done = () => { const [a, b] = X.corner(at); return Math.abs(x * b - a) < 1e-9; };
    const show = () => {
      g.replaceChildren();
      // the interval fills the picture, computed from its left end, so that small ones stay exact
      const [p, q, r, s] = at, w = 1 / (q * s), P = (t) => [-300 + 600 * t, 30], mid = s / (q + s), own = (x - p / q) / w, A = (a, b) => { const u = P(a)[0], v = P(b)[0], e = (v - u) / 2; return `M${u} 30A${e} ${e} 0 0 1 ${v} 30`; };
      S("path", { d: A(0, 1), class: "rm-mirror rm-open", "clip-path": "inset(0)" }, g);
      S("path", { d: A(0, mid), class: "rm-wall" }, g);
      S("path", { d: A(mid, 1), class: "rm-wall" }, g);
      seg(g, [-330, 30], [330, 30], "rm-edge");
      const u = Math.min(1, Math.max(0, own));
      seg(g, [P(u)[0], -200], P(u), "rm-ray");
      dot(g, P(mid), 6, "rm-corner");
      const [a, b] = X.corner(at);
      ends.forEach((e, i) => (e.style.left = `${(100 * (30 + 600 * [0, mid, 1][i])) / 660}%`));
      ends[0].innerHTML = inline(`$\\frac{${p}}{${q}}$`);
      ends[1].innerHTML = inline(`$\\frac{${a}}{${b}}$`);
      ends[2].innerHTML = inline(`$\\frac{${r}}{${s}}$`);
      say(says, `${note}The new corner is $\\frac{${a}}{${b}}$. ${done() ? "This is the number itself, and the address ends. " : ""}Address: ${X.sayWord(word)}.`);
    };
    const step = (l) => {
      if (done()) return (note = ""), show();
      if (at[1] + at[3] > 3e6) return (note = "Here the accuracy of the calculation ends. "), show();
      const right = X.address(x, word.length + 1).word.at(-1) === l;
      if (!right) return (note = "No, the ray falls on the other side. "), show();
      (note = "Yes. "), (word += l), (at = X.down(at, l)), show();
    };
    const auto = (n) => { for (let k = 0; k < n && !done() && at[1] + at[3] <= 3e6; k++) { const l = X.address(x, word.length + 1).word.at(-1); (word += l), (at = X.down(at, l)); } note = ""; show(); };
    const foot = el('<div class="rm-ends"><span></span><span></span><span></span></div>'), ends = [...foot.children];
    box.append(foot, says, buttons([["$L$", () => step("L")], ["$R$", () => step("R")], ["Ten steps", () => auto(10)], ["A hundred steps", () => auto(100)]]), choice(LIST, x, (v) => ((x = v), (word = ""), (at = X.TOP), (note = ""), show())));
    show();
  },

  dust(box) {
    const svg = picture(box, "-300 -300 600 600", "Three round mirrors and the discs in them"), says = line();
    let d = 2.9, n = 2;
    const g = S("g", {}, svg);
    const show = () => {
      g.replaceChildren();
      const at = plane(280 / (d / Math.sqrt(3) + 1), 0, 35);
      for (let k = 1; k <= n; k++) for (const c of X.discs(d, k)) (k === 1 || c.r * at.k > 0.25) ? ring(g, at, c, k === 1 ? "rm-round" : k === n ? "rm-disc" : "rm-hoop") : dot(g, at(c.c), 0.9, "rm-grain");
      say(says, X.sayDust(d, n));
    };
    const dist = slider("Distance of the centres", 2, 4, 0.01, d, (v) => ((d = v), show()));
    box.append(says, slider("Letters", 1, 9, 1, n, (v) => ((n = v), show())), dist);
    show();
  },

  die(box) {
    const row = el('<div class="rm-pair"><div></div><div></div></div>'), says = line(), m = X.trio(2.4), at = plane(112, 0, 35);
    box.append(row);
    const svgs = ["The newest reflection comes last", "The newest reflection comes first"].map((name, i) => { const s = picture(row.children[i], "-290 -265 580 480", name); row.children[i].append(el(`<p>${name}.</p>`)); return s; });
    const gs = svgs.map((s) => S("g", {}, s)), z = [0.05, 0.02];
    let throws = [];
    const show = () => {
      gs.forEach((g, i) => {
        g.replaceChildren();
        m.forEach((k, j) => (ring(g, at, k, "rm-round"), sign(g, at([k.c[0] * 1.42, k.c[1] * 1.42]), j + 1)));
        const place = (l) => (i ? X.back : X.front)(m, l, z), k0 = Math.max(0, throws.length - 12);
        for (let k = k0; k < throws.length; k++) { const p = place(throws.slice(0, k)), q = place(throws.slice(0, k + 1)); seg(g, at(p), at(q), "rm-way"); dot(g, at(p), 4, "rm-image"); }
        dot(g, at(place(throws)), 9, "rm-now-raisin");
      });
      say(says, X.sayDie(m, throws, z));
    };
    const roll = (n) => { for (let k = 0; k < n && throws.length < 400; k++) throws.push(Math.floor(3 * Math.random())); show(); };
    box.append(says, buttons([["Throw", () => roll(1)], ["Ten throws", () => roll(10)], ["Begin again", () => ((throws = []), show())]]));
    show();
  },

  coins(box) {
    const svg = picture(box, "-300 -300 600 600", "Coins that touch each other, and the four mirrors"), says = line();
    let n = 1, seen = true;
    const g = S("g", {}, svg), at = plane(280, 0, 0);
    const show = () => {
      g.replaceChildren();
      ring(g, at, X.COINS[0], "rm-ball");
      X.coins(n).forEach((l, k) => l.forEach((c) => ring(g, at, c, k ? "rm-disc" : "rm-round")));
      if (seen) for (const m of X.MIRRORS) m.n ? seg(g, [-300, 0], [300, 0], "rm-glass") : ring(g, at, m, "rm-glass");
      say(says, X.sayCoins(n));
    };
    box.append(says, slider("Steps", 0, 6, 1, n, (v) => ((n = v), show())), choice([[true, "With the mirrors"], [false, "Without"]], seen, (v) => ((seen = v), show())));
    show();
  },
};
