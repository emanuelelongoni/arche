// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const path = (points) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
const between = (lo, hi, n) => X.range(n + 1).map((i) => lo + ((hi - lo) * i) / n);
const drawn = (g, f, xs, px, py, cls) => S("path", { d: path(xs.map((x) => [px(x), py(f(x))])), class: cls }, g);
const flat = (g, x1, x2, y) => S("line", { x1, x2, y1: y, y2: y, class: "axis" }, g);
const clip = (v, m) => Math.max(-m, Math.min(m, v));

export const pieces = {
  room(box) {
    const u = [2, 4, 0, 0, 0, 0], k = [2, 0, 1, 0], N = 9;
    const svg = picture(box, "0 0 640 400", "A recording, the answer of a room to one click, and what one hears"), g = group(svg), says = line();
    const cells = [];
    const bars = (row, top, x0, name) => row.forEach((_, i) => {
      const cell = S("g", { class: "cell" }, svg);
      S("rect", { x: x0 + 40 * i, y: top, width: 36, height: 100, class: "cell__back" }, cell);
      press(cell, "", () => ((row[i] = (row[i] + 1) % 5), draw()));
      cells.push(() => cell.setAttribute("aria-label", `${name}, time ${i}: ${row[i]}`));
    });
    bars(u, 34, 20, "Recording");
    bars(k, 34, 440, "Room");
    const front = group(svg);
    const draw = () => {
      cells.forEach((name) => name());
      g.replaceChildren();
      front.replaceChildren();
      text(front, 20, 22, "the recording", "name");
      text(front, 440, 22, "the room", "name");
      u.forEach((v, i) => { S("rect", { x: 22 + 40 * i, y: 134 - 22 * v, width: 32, height: 22 * v, class: `part part--${i}` }, front); if (!v) text(front, 38 + 40 * i, 128, "0", "zero"); });
      k.forEach((v, i) => { S("rect", { x: 442 + 40 * i, y: 134 - 22 * v, width: 32, height: 22 * v, class: "wallbar" }, front); if (!v) text(front, 458 + 40 * i, 128, "0", "zero"); });
      const v = X.times(k, u), h = 190 / Math.max(8, ...v);
      text(front, 20, 172, "what one hears", "name");
      flat(front, 20, 620, 372);
      X.range(N).forEach((n) => {
        let y = 372;
        u.forEach((a, j) => { const w = a * (k[n - j] ?? 0) * h; if (w) { y -= w; S("rect", { x: 30 + 66 * n, y, width: 54, height: w - 1, class: `part part--${j}` }, front); } });
        text(front, 57 + 66 * n, 394, v[n], "tick");
      });
      says.innerHTML = `One hears <b>${v.join(", ")}</b>. ${X.sum(u) * X.sum(k) ? `The sum is ${X.sum(u)} · ${X.sum(k)} = ${X.sum(v)}.` : "It is silent."}`;
    };
    box.append(el('<p class="key">Press a field of the recording or of the room to change its number.</p>'), says, buttons([["Exchange the two", () => { const a = u.slice(0, 4), b = [...k]; if (u[4] || u[5]) { u[4] = u[5] = 0; } b.forEach((v, i) => (u[i] = v)); a.forEach((v, i) => (k[i] = v)); draw(); }], ["Only one click", () => { u.forEach((_, i) => (u[i] = i ? 0 : 1)); draw(); }]]));
    draw();
  },

  undo(box) {
    let c = 0.6, way = "start";
    const svg = picture(box, "0 0 640 300", "A melody, and the melody that is calculated from the recording"), g = group(svg), says = line(), px = (i) => 28 + 25.4 * i, y = (v) => 200 - 26 * Math.max(-3.4, Math.min(7.2, v));
    const draw = () => {
      const v = X.heard(c), u = way === "start" ? X.fromStart(v, c) : X.fromEnd(v, c), off = u.map((a, i) => Math.abs(a - X.melody[i])), most = Math.max(...off);
      g.replaceChildren();
      flat(g, 14, 626, y(0));
      X.melody.forEach((a, i) => S("rect", { x: px(i) - 10, y: y(a), width: 20, height: y(0) - y(a), class: "tune" }, g));
      S("path", { d: path(u.map((a, i) => [px(i), y(a)])), class: "thin" }, g);
      u.forEach((a, i) => S("circle", { cx: px(i), cy: y(a), r: 6, class: "dot" }, g));
      says.innerHTML = `The echo is ${c.toFixed(2)} times as loud as the voice. The calculated melody is wrong by up to <b>${most < 10 ? most.toFixed(2) : Math.round(most).toLocaleString("en-US")}</b>.`;
    };
    box.append(el('<p class="key"><span class="key__tune">the melody</span> <span class="key__hand">calculated from a recording with errors of up to 0.05</span></p>'), says, slider("The echo $c$", 0.2, 1.8, 0.05, c, (v) => ((c = v), draw())), choice([["start", "From the start"], ["end", "From the end"]], way, (v) => ((way = v), draw())));
    draw();
  },

  taps(box) {
    let kind = "wave", m = 4;
    const end = 12, c = 0.15, svg = picture(box, "0 0 640 330", "A push cut into taps, the answers to the taps, and their sum"), g = group(svg), says = line(), px = (t) => 24 + (592 * t) / end, top = 62;
    const draw = () => {
      const G = X.pushes[kind], T = X.tapped(c, G, end, m), ts = between(0, end, 240), y = (v) => 222 - 42 * v;
      g.replaceChildren();
      flat(g, px(0), px(end), top);
      drawn(g, G, ts, px, (v) => top - 38 * v, "pushline");
      T.forEach(([s, a]) => Math.abs(a) > 1e-9 && S("line", { x1: px(s), x2: px(s), y1: top, y2: top - 38 * G(s), class: "tapline" }, g));
      flat(g, px(0), px(end), y(0));
      if (m <= 12) T.forEach(([s, a]) => drawn(g, (t) => a * X.tap(c, t - s), ts.filter((t) => t >= s), px, y, "thin"));
      const exact = ts.map((t) => X.answer(c, G, t)), got = ts.map((t) => X.fromTaps(c, T, t)), off = Math.max(...exact.map((v, i) => Math.abs(v - got[i]))) / Math.max(...exact.map(Math.abs));
      S("path", { d: path(ts.map((t, i) => [px(t), y(exact[i])])), class: "other" }, g);
      S("path", { d: path(ts.map((t, i) => [px(t), y(got[i])])), class: "main" }, g);
      text(g, 20, 14, "the push", "name");
      text(g, 20, 116, "the motion", "name");
      says.innerHTML = `${m} ${m === 1 ? "tap" : "taps"}. The sum of the answers differs from the true motion by up to <b>${(100 * off).toFixed(off < 0.1 ? 1 : 0)}%</b> of its greatest swing.`;
    };
    box.append(el('<p class="key"><span class="key__other">the true motion</span> <span class="key__hand">the sum of the answers to the taps</span></p>'), says, slider("Number of taps", 1, 40, 1, m, (v) => ((m = v), draw())), choice([["wave", "A slow wave"], ["short", "A short push"], ["ramp", "A growing push"]], kind, (v) => ((kind = v), draw())));
    draw();
  },

  tone(box) {
    let v = 0.6, c = 0.15;
    const svg = picture(box, "0 0 640 300", "A pure push and its answer, and the size of the answer for each rhythm"), g = group(svg), says = line();
    const draw = () => {
      const [a, late] = X.tone(c, v), px = (t) => 20 + 14 * t, ts = between(0, 23, 300), H = 18 * Math.min(a, 6.5), qx = (w) => 380 + 120 * w, qy = (s) => 262 - 34 * Math.min(s, 7);
      g.replaceChildren();
      flat(g, 20, 342, 140);
      drawn(g, (t) => Math.cos(v * t), ts, px, (s) => 140 - 18 * s, "pushline");
      drawn(g, (t) => Math.cos(v * t - late), ts, px, (s) => 140 - H * s, "main");
      flat(g, 380, 620, 262);
      drawn(g, (w) => X.tone(c, w)[0], between(0, 2, 240), qx, qy, "curve");
      S("line", { x1: qx(v), x2: qx(v), y1: 262, y2: qy(a), class: "tapline" }, g);
      S("circle", { cx: qx(v), cy: qy(a), r: 8, class: "dot" }, g);
      for (const w of [0, 1, 2]) text(g, qx(w), 288, w, "tick");
      says.innerHTML = `Rhythm ${v.toFixed(2)}, friction ${c.toFixed(2)}. The same tone comes out, <b>${a.toFixed(2)}</b> times as large and late by ${((late * 180) / Math.PI).toFixed(0)} degrees.`;
    };
    box.append(el('<p class="key"><span class="key__push">the push</span> <span class="key__hand">the swing</span></p>'), says, slider("The rhythm $\\nu$", 0.05, 2, 0.01, v, (w) => ((v = w), draw())), slider("The friction $c$", 0.08, 0.7, 0.01, c, (w) => ((c = w), draw())));
    draw();
  },

  promise(box) {
    let kind = "two", n = 6, step = 0;
    const totals = {}, svg = picture(box, "0 0 640 300", "The total paid up to each time, and what the prices say about it"), g = group(svg), says = line(), px = (t) => 30 + 145 * t, Ts = between(0.05, 4.1, 81);
    const draw = () => {
      const f = X.streams[kind], wrong = X.range(n).map((i) => { const F = X.price(f, i + 1); return step ? step * Math.round(F / step) - F : 0; }), known = {};
      const got = Ts.map((T) => { const J = X.least(n, T); return (known[J] ??= X.mixed(f, n, J) + X.sum(wrong.map((e, i) => e * X.factor(n, J, i + 1)))); }), real = (totals[kind] ??= Ts.map((T) => X.paid(f, T))), all = Math.max(...real), y = (v) => 235 - 175 * Math.max(-0.25, Math.min(1.25, v / all)), off = Math.max(...got.map((v, i) => Math.abs(v - real[i]))) / all;
      g.replaceChildren();
      flat(g, 30, 625, y(0));
      drawn(g, (t) => (f(t) * all) / 4.2, between(0, 4.1, 800), px, y, "pushline");
      S("path", { d: path(Ts.map((t, i) => [px(t), y(real[i])])), class: "other" }, g);
      S("path", { d: path(Ts.map((t, i) => [px(t), y(got[i])])), class: "main" }, g);
      for (const t of [0, 1, 2, 3, 4]) text(g, px(t), 294, t, "tick");
      says.innerHTML = `${n} ${n === 1 ? "price" : "prices"}. The calculated totals are wrong by <b>${off < 10 ? `up to ${(100 * off).toFixed(0)}%</b> of` : "more than ten times</b>"} the whole amount.`;
    };
    box.append(el('<p class="key"><span class="key__push">the payments</span> <span class="key__other">paid up to each time</span> <span class="key__hand">what the prices say</span></p>'), says, slider("Number of prices", 1, 40, 1, n, (v) => ((n = v), draw())), choice([["two", "Two payments"], ["early", "Mostly early"], ["late", "Mostly later"]], kind, (v) => ((kind = v), draw())), choice([[0, "Exact prices"], [1e-6, "Six digits"], [1e-3, "Three digits"]], step, (v) => ((step = v), draw())));
    draw();
  },

  worst(box) {
    let c = 0.1, kind = "worst";
    const end = 36, svg = picture(box, "0 0 640 330", "A push that never exceeds 1, and the motion of the swing"), g = group(svg), says = line(), px = (t) => 20 + (600 * t) / end;
    const draw = () => {
      const best = Math.sqrt(1 - 2 * c * c), G = kind === "worst" ? X.worst(c, end) : kind === "tone" ? (t) => Math.sin(best * t) : () => 1, x = X.driven(c, G, end, 1800), ts = between(0, end, 1800), most = Math.max(...x.map(Math.abs)), y = (v) => 205 - 14.5 * clip(v, 8);
      g.replaceChildren();
      flat(g, 20, 620, 46);
      drawn(g, G, ts, px, (v) => 46 - 24 * v, "pushline");
      for (const s of [1, -1]) S("line", { x1: 20, x2: 620, y1: y(s * X.bound(c)), y2: y(s * X.bound(c)), class: "limit" }, g);
      flat(g, 20, 620, y(0));
      S("path", { d: path(ts.map((t, i) => [px(t), y(x[i])])), class: "main" }, g);
      says.innerHTML = `Friction ${c.toFixed(2)}. Up to now the swing gets as far as <b>${most.toFixed(2)}</b>. No push of this kind can bring it further than ${X.bound(c).toFixed(2)} (dashed).`;
    };
    box.append(el('<p class="key"><span class="key__push">the push</span> <span class="key__hand">the swing</span></p>'), says, slider("The friction $c$", 0.08, 0.6, 0.01, c, (v) => ((c = v), draw())), choice([["still", "Steady push"], ["tone", "A pure tone"], ["worst", "The worst push"]], kind, (v) => ((kind = v), draw())));
    draw();
  },

  beads(box) {
    let b = 1, t = 0;
    const svg = picture(box, "0 0 640 270", "A track and three beads on it"), g = group(svg), says = line(), from = [1, 0.55, 0.2];
    const draw = () => {
      const p = X.track(b), w = p.at(-1)[0], px = (x) => 24 + (592 * x) / 3.2 + (592 * (3.2 - w)) / 6.4, y = (v) => 240 - 185 * v, runs = from.map((h) => X.run(b, h)), at = (s) => { const q = (Math.max(0, Math.min(1, s / X.L)) * (p.length - 1)), i = Math.min(p.length - 2, Math.floor(q)), r = q - i; return [px(p[i][0] + r * (p[i + 1][0] - p[i][0])), y(p[i][1] + r * (p[i + 1][1] - p[i][1]))]; };
      g.replaceChildren();
      S("path", { d: `${path(p.map(([x, v]) => [px(x), y(v)]))}L${px(w).toFixed(1)} 252L${px(0).toFixed(1)} 252Z`, class: "hill" }, g);
      S("path", { d: path(p.map(([x, v]) => [px(x), y(v)])), class: "curve" }, g);
      runs.forEach((r, i) => { const [x, v] = at(r[Math.min(r.length - 1, Math.round(t / 0.002))]); S("circle", { cx: x, cy: v - 9, r: 10, class: `bead bead--${i}` }, g); });
      const T = runs.map((r) => (r.length - 1) * 0.002);
      says.innerHTML = `They need <b>${T.map((v) => v.toFixed(2)).join(", ")}</b> to the foot. ${t === 0 ? "Let them go." : `Now ${T.filter((v) => v <= t + 1e-9).length} of 3 have arrived.`}`;
    };
    box.append(says, slider("The time runs", 0, 8, 0.02, t, (v) => ((t = v), draw())), choice([[1, "A straight slope"], [0.5, "A growing slope"], [1 / 3, "Flat at the foot"]], b, (v) => ((b = v), draw())));
    draw();
  },
};
