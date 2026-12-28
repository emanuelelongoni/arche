// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
const path = (points) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
let seed = 20261229;
const fresh = () => X.dice((seed = (seed * 48271) % 2147483647));

export const pieces = {
  scales(box) {
    const names = ["first", "second", "third", "fourth"], alone = () => X.range(4).map((i) => X.range(4).map((j) => +(i === j)));
    let plan = alone();
    const svg = picture(box, "0 0 640 470", "Four weighings of four stones, and how sure one is of each stone"), says = line();
    const x = (j) => 172 + 120 * j, y = (i) => 62 + 62 * i;
    names.forEach((n, j) => text(svg, x(j), 24, `stone ${j + 1}`, "scales__name"));
    const cells = X.range(16).map((k) => {
      const i = k >> 2, j = k % 4, c = group(svg);
      text(svg, 100, y(0) + 62 * i + 6, `weighing ${i + 1}`, `scales__row ${j ? "scales__off" : ""}`);
      S("rect", { x: x(j) - 55, y: y(i) - 27, width: 110, height: 54, rx: 4, class: "scales__cell" }, c);
      S("path", { d: `M${x(j) - 34} ${y(i) + 12}H${x(j) + 34}M${x(j)} ${y(i) + 12}V${y(i) + 21}`, class: "scales__beam" }, c);
      const stone = S("circle", { r: 13, cy: y(i) - 3, class: "scales__stone" }, c);
      press(c, "", () => ((plan[i][j] = { 1: -1, "-1": 0, 0: 1 }[plan[i][j]]), draw()));
      return { c, stone, i, j };
    });
    const bars = group(svg), draw = () => {
      for (const { c, stone, i, j } of cells) {
        const s = plan[i][j];
        stone.setAttribute("cx", x(j) - 28 * s);
        stone.classList.toggle("scales__out", !s);
        c.setAttribute("aria-label", `Weighing ${i + 1}, stone ${j + 1}: ${s > 0 ? "left pan" : s < 0 ? "right pan" : "not on the balance"}`);
      }
      const e = X.errors(X.range(4).map((j) => plan.map((r) => r[j]))), h = (v) => 78 * Math.min(1.55, v);
      bars.replaceChildren();
      for (const [v, n] of [[1, "σ"], [0.5, "½ σ"]]) (S("line", { x1: 112, x2: 592, y1: 440 - h(v), y2: 440 - h(v), class: "scales__level" }, bars), text(bars, 102, 446 - h(v), n, "scales__up"));
      e.forEach((v, j) => (v === Infinity ? text(bars, x(j), 428, "?", "scales__no") : S("rect", { x: x(j) - 22, y: 440 - h(v), width: 44, height: h(v), class: v < 0.5001 ? "scales__bar scales__best" : "scales__bar" }, bars)));
      S("line", { x1: 112, x2: 592, y1: 440, y2: 440, class: "tick__axis" }, bars);
      const known = e.filter((v) => v < Infinity);
      says.innerHTML = e.every((v) => v < 0.5001) ? "All four are known with the typical error <b>½ σ</b>. This cannot be done better." : `Typical errors: ${e.map((v) => (v === Infinity ? "cannot be told" : `<b>${v.toFixed(2)} σ</b>`)).join(", ")}.${known.length < 4 ? " For a stone that cannot be told, other weights would fit the same weighings." : ""}`;
    };
    box.append(says, buttons([["Each stone alone", () => ((plan = alone()), draw())], ["Nothing on the balance", () => ((plan = plan.map((r) => r.map(() => 0))), draw())]]));
    draw();
  },

  weights(box) {
    let t = 0;
    const svg = picture(box, "0 0 640 300", "The line of all lists that are right on average, and the three weights of one of them"), g = group(svg), says = line(), U = 128;
    const draw = () => {
      const w = X.listOf(t), O = [170, 250], k = U * 1.1, on = (s) => [170 + k * Math.sqrt(3) * (s - 1 / 3), 250 - k * Math.sqrt(2 / 3)], P = on(t);
      g.replaceChildren();
      S("path", { d: path([on(-0.3), on(1)]), class: "weights__line" }, g);
      S("path", { d: path([O, P]), class: "weights__arrow" }, g);
      S("circle", { cx: O[0], cy: O[1], r: 5, class: "weights__zero" }, g);
      S("circle", { cx: P[0], cy: P[1], r: 9, class: "weights__point" }, g);
      text(g, O[0], O[1] + 28, "the point 0", "tick__name");
      ["a", "b", "a + b"].forEach((n, i) => {
        const x = 420 + 76 * i, h = 96 * w[i];
        S("rect", { x: x - 20, y: h > 0 ? 150 - h : 150, width: 40, height: Math.abs(h), class: h < 0 ? "weights__bar weights__minus" : "weights__bar" }, g);
        text(g, x, 288, n, "tick__name");
      });
      S("line", { x1: 385, x2: 610, y1: 150, y2: 150, class: "tick__axis" }, g);
      const l = X.lengthOf(w), sign = (v) => v.toFixed(2).replace("-", "−").replace("−0.00", "0.00");
      says.innerHTML = `The weights are ${w.map(sign).join(", ")}. The list has the length <b>${l.toFixed(3)}</b>, so this is the typical error in units of σ.${Math.abs(t - 1 / 3) < 0.006 ? " It is the shortest list." : ""}`;
    };
    const s = slider("Which list?", -0.3, 1, 0.01, 0, (v) => ((t = Math.abs(v - 1 / 3) < 0.006 ? 1 / 3 : v), draw()));
    const jump = (v) => ((s.querySelector("input").value = v), (t = v), draw());
    box.append(says, s, buttons([["Only the first weighing", () => jump(0)], ["The third minus the second", () => jump(1)]]));
    draw();
  },

  places(box) {
    let p = [-0.5, -0.3, -0.1, 0.1, 0.3, 0.5];
    const svg = picture(box, "0 0 640 330", "The band in which the line will probably lie"), g = group(svg), says = line(), x = (v) => 320 + 125 * v, yy = (v) => 140 - 62 * v;
    S("rect", { x: x(-1), y: 270, width: 250, height: 12, class: "places__rail" }, svg);
    for (const v of [-2, -1, 0, 1, 2]) text(svg, x(v), 322, String(v).replace("-", "−"), "tick__name");
    const hands = p.map((_, i) => grip(svg, { cls: "grip--you places__hand", step: 12.5, at: () => [x(p[i]), 276], label: () => `Measurement ${i + 1} at ${p[i].toFixed(1)}`, to: ([px]) => ((p[i] = Math.max(-1, Math.min(1, Math.round((px - 320) / 12.5) / 10))), draw()) }));
    const draw = () => {
      const xs = X.range(101).map((i) => -2.4 + 0.048 * i), cut = (v) => Math.min(2.2, v), e = xs.map((v) => cut(X.band(p, v)));
      g.replaceChildren();
      S("path", { d: `${path([...xs.map((v, i) => [x(v), yy(e[i])]), ...xs.map((v, i) => [x(v), yy(-e[i])]).reverse()])}Z`, class: "places__band" }, g);
      S("line", { x1: x(-2.4), x2: x(2.4), y1: 140, y2: 140, class: "places__mid" }, g);
      for (const v of [-1, 1]) S("line", { x1: x(v), x2: x(v), y1: 8, y2: 270, class: "places__edge" }, g);
      hands.forEach((h) => h.draw());
      const s = X.slopeError(p), say = (v) => (v === Infinity ? "cannot be told" : `<b>${v.toFixed(2)} σ</b>`);
      says.innerHTML = `Typical errors. Slope: ${say(s)}. Height at 0: ${say(X.band(p, 0))}. Height at 2: ${say(X.band(p, 2))}.${s < 0.4083 ? " No other six places between −1 and 1 give a better slope." : ""}`;
    };
    const set = (l) => ((p = l), draw());
    box.append(says, buttons([["Evenly spread", () => set([-1, -0.6, -0.2, 0.2, 0.6, 1])], ["All in the middle", () => set([0, 0, 0, 0, 0, 0])]]));
    draw();
  },

  cloud(box) {
    let law = "normal", a = 0, darts;
    const svg = picture(box, "0 0 420 420", "Darts on a board, and two axes"), g = group(svg), ax = group(svg), side = el("<div></div>"), says = line(), k = 52;
    const begin = () => {
      const u = fresh();
      darts = X.range(12000).map(() => [X.laws[law](u), X.laws[law](u)]);
      g.replaceChildren();
      const at = ([x, y]) => [210 + k * x, 210 - k * y];
      S("path", { d: darts.slice(0, 2500).filter((d) => Math.max(...d.map(Math.abs)) < 3.95).map((d) => ((p) => `M${p[0].toFixed(1)} ${p[1].toFixed(1)}h.01`)(at(d))).join(""), class: "cloud__dots" }, g);
      draw();
    };
    const draw = () => {
      const r = (a * Math.PI) / 180, [near, far] = X.compare(darts.map((d) => X.turn(d, r)));
      ax.replaceChildren();
      const dir = (t, s) => [210 + 200 * s * Math.cos(t), 210 - 200 * s * Math.sin(t)];
      S("path", { d: path([dir(r, -1), dir(r, 1)]), class: "cloud__first" }, ax);
      S("path", { d: path([dir(r + Math.PI / 2, -1), dir(r + Math.PI / 2, 1)]), class: "cloud__second" }, ax);
      const same = Math.abs(near - far) < 0.07;
      says.innerHTML = `How far the darts typically lie from the first axis, the thick one: <b>${near.toFixed(2)}</b> if they are near the middle of it, <b>${far.toFixed(2)}</b> if they are far out along it.<br>${same ? "Up to chance, these agree." : "These do not agree. So the two coordinates know something of each other."}`;
    };
    side.append(says, choice([["normal", "Normal"], ["flat", "Evenly spread"], ["spiked", "Mostly small, sometimes large"]], law, (v) => ((law = v), begin())), slider("Turn the axes", 0, 45, 1, 0, (v) => ((a = v), draw())));
    box.append(side);
    begin();
  },

  fit(box) {
    let r = 1, open = false, y, next, u = X.dice(4);
    const svg = picture(box, "0 0 640 300", "Nine measurements and a curve"), g = group(svg), says = line(), x = (v) => 210 + 178 * v, yy = (v) => 190 - 76 * v;
    const key = el('<p class="fit__key"><span class="fit__k1">distance² from the old points</span> <span class="fit__k2">from new ones, on average</span></p>');
    const begin = () => ((y = X.measure(u)), (next = X.measure(u)), (open = false), draw());
    const draw = () => {
      const h = X.fitted(y, r), old = X.range(9).map((i) => X.distance2(X.fitted(y, i + 1), y)), fut = X.range(9).map((i) => X.newError(X.fitted(y, i + 1)));
      g.replaceChildren();
      S("path", { d: path(X.range(161).map((i) => -1 + i / 80).map((v) => [x(v), Math.max(-20, Math.min(320, yy(X.curve(h, v))))])), class: "fit__curve" }, g);
      if (open) next.forEach((v, i) => S("circle", { cx: x(X.PLACES[i]), cy: yy(v), r: 6, class: "fit__new" }, g));
      y.forEach((v, i) => S("circle", { cx: x(X.PLACES[i]), cy: yy(v), r: 6.5, class: "fit__old" }, g));
      S("rect", { x: 408, y: 0, width: 232, height: 300, fill: "#fff" }, g);
      const b = (v) => 95 * Math.min(2.4, v);
      X.range(9).forEach((i) => {
        const c = 424 + 24 * i;
        if (i + 1 === r) S("rect", { x: c - 11, y: 18, width: 23, height: 260, class: "fit__here" }, g);
        S("rect", { x: c - 9, y: 250 - b(old[i]), width: 9, height: b(old[i]), class: "fit__b1" }, g);
        if (open) S("rect", { x: c + 1, y: 250 - b(fut[i]), width: 9, height: b(fut[i]), class: "fit__b2" }, g);
        text(g, c, 272, i + 1, "tick__name fit__n");
      });
      S("line", { x1: 411, x2: 630, y1: 250, y2: 250, class: "tick__axis" }, g);
      const best = fut.indexOf(Math.min(...fut)) + 1;
      says.innerHTML = `${r} ${r === 1 ? "term" : "terms"}. Squared distance from the old points: <b>${old[r - 1].toFixed(2)}</b>.${open ? ` From new ones, on average: <b>${fut[r - 1].toFixed(2)}</b>. ${best === r ? "No other number of terms does better on new points this time." : `It would be smallest with ${best} ${best === 1 ? "term" : "terms"}.`}` : ""}`;
      row.children[0].disabled = open;
    };
    const s = slider("Number of terms", 1, 9, 1, 1, (v) => ((r = v), draw())), row = buttons([["Bring new measurements", () => ((open = true), draw())], ["Begin again with nine others", begin]]);
    box.append(key, says, s, row);
    begin();
  },

  strangers(box) {
    let d = 3, far = 0;
    const svg = picture(box, "0 0 640 236", "Mean squared errors, for all numbers together and for the first one alone"), g = group(svg), says = line();
    const draw = () => {
      const r = X.strangers(d, far, 2000, fresh()), rows = [["All together,", "as they are", r.raw, 0], ["All together,", "shortened", r.short, 1], ["First one only,", "as it is", r.raw1, 0], ["First one only,", "shortened", r.short1, 1]], top = Math.max(r.raw, r.short), w = (v) => (400 * v) / top;
      g.replaceChildren();
      rows.forEach(([a, b, v, s], i) => {
        const y = 8 + 58 * i;
        text(g, 0, y + 20, a, "strangers__name");
        text(g, 0, y + 42, b, "strangers__name");
        S("rect", { x: 168, y: y + 6, width: Math.max(2, w(v)), height: 34, class: s ? "strangers__short" : "strangers__raw" }, g);
        text(g, 178 + w(v), y + 30, v.toFixed(2), "strangers__v");
      });
      const gain = 1 - r.short / r.raw;
      says.innerHTML = `${d} strangers, the first true number is ${far}, the others are 0. Over two thousand people the total squared error was <b>${r.raw.toFixed(2)}</b> as they are and <b>${r.short.toFixed(2)}</b> shortened${gain > 0.03 ? `, which is ${Math.round(100 * gain)}% less` : ", nearly the same"}.${r.short1 > r.raw1 * 1.1 ? " The first number alone was measured worse." : ""}`;
    };
    box.append(says, choice([[3, "$3$ strangers"], [4, "$4$"], [10, "$10$"], [30, "$30$"]], d, (v) => ((d = v), draw())), slider("The first true number", 0, 10, 1, 0, (v) => ((far = v), draw())), buttons([["Another two thousand people", () => draw()]]));
    draw();
  },

  drift(box) {
    let s = [1, -1, 1, -1, 1, -1, 1, -1];
    const svg = picture(box, "0 0 640 210", "Eight weighings in a row, and the creeping of the balance"), g = group(svg), says = line(), x = (i) => 54 + 76 * i;
    const cells = X.range(8).map((i) => {
      const c = group(svg);
      S("rect", { x: x(i) - 31, y: 104, width: 62, height: 62, rx: 4, class: "drift__cell" }, c);
      const n = S("text", { x: x(i), y: 146, class: "drift__name" }, c);
      press(c, "", () => ((s[i] = -s[i]), draw()));
      text(svg, x(i), 196, i + 1, "tick__name");
      return { c, n };
    });
    const y = (v) => 92 - 1.25 * v;
    S("path", { d: path(X.range(8).map((i) => [x(i), y(4 + 4 * i)])), class: "drift__even" }, g);
    S("path", { d: path(X.range(71).map((i) => i / 10).map((v) => [x(v), y((v + 1) ** 2)])), class: "drift__quick" }, g);
    const draw = () => {
      cells.forEach(({ c, n }, i) => ((n.textContent = s[i] > 0 ? "A" : "B"), c.classList.toggle("drift--b", s[i] < 0), c.setAttribute("aria-label", `Weighing ${i + 1}: stone ${s[i] > 0 ? "A" : "B"}`)));
      const [a, b, q] = [0, 1, 2].map((k) => X.left(s, k)), show = (v) => String(v).replace("-", "−");
      says.innerHTML = a ? `A is weighed ${(8 + a) / 2} times and B ${(8 - a) / 2} times. Weigh each of them four times.` : `The times of A minus the times of B: <b>${show(b)}</b>. The squares of the times: <b>${show(q)}</b>.${!b && !q ? " Both kinds of creeping cancel." : !b ? " An even creeping cancels, the quick one does not." : " Even an even creeping does not cancel."}`;
    };
    box.append(says, buttons([["A and B in turn", () => ((s = X.range(8).map((i) => (i % 2 ? -1 : 1))), draw())], ["First all A, then all B", () => ((s = X.range(8).map((i) => (i < 4 ? 1 : -1))), draw())]]));
    draw();
  },
};
