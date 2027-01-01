// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const spot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
/** n places on a circle, the first one at the top, clockwise. */
const round = (n, [cx, cy], R) => Array.from({ length: n }, (_, i) => [cx + R * Math.sin((2 * Math.PI * i) / n), cy - R * Math.cos((2 * Math.PI * i) / n)]);
/** An arrow from place to place that bends to the middle `mid` of the circle, and a little to one side; `r` is the room that the places take. */
const arrow = (parent, p, q, cls, mid, bend = 0.1, r = 25) => {
  const d = [q[0] - p[0], q[1] - p[1]], h = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2], c = [0.65 * h[0] + 0.35 * mid[0] - bend * d[1], 0.65 * h[1] + 0.35 * mid[1] + bend * d[0]];
  const from = (a, l) => {
    const v = [c[0] - a[0], c[1] - a[1]], k = l / Math.hypot(...v);
    return [a[0] + k * v[0], a[1] + k * v[1]];
  };
  const a = from(p, r), b = from(q, r + 11), t = from(q, r), l = Math.hypot(t[0] - b[0], t[1] - b[1]), u = [(t[0] - b[0]) / l, (t[1] - b[1]) / l];
  S("path", { d: `M${a.map((x) => x.toFixed(1))}Q${c.map((x) => x.toFixed(1))} ${b.map((x) => x.toFixed(1))}`, class: `way ${cls}` }, parent);
  S("path", { d: `M${t.map((x) => x.toFixed(1))}L${(b[0] - 7 * u[1]).toFixed(1)} ${(b[1] + 7 * u[0]).toFixed(1)}L${(b[0] + 7 * u[1]).toFixed(1)} ${(b[1] - 7 * u[0]).toFixed(1)}Z`, class: `tip ${cls}` }, parent);
};
/** Draw again, and give the focus back to the thing with the same place. */
const keep = (svg, redraw) => {
  const at = svg.contains(focused(svg)) && focused(svg).dataset.at;
  redraw();
  if (at) svg.querySelector(`[data-at="${at}"]`)?.focus({ preventScroll: true });
};
const shuffleOf = (svg, p, at, cls, mid) => p.forEach((j, i) => i !== j && arrow(svg, at[i], at[j], cls, mid));

/** The machine with n slots: pass three numbers round, run once on and once back. */
function machine(box, n, starts, first) {
  const svg = picture(box, "0 0 440 440", `${n} slots, with arrows that show where the shuffle carries each card`), says = line(), row = line(), at = round(n, [220, 220], 178), once = [[true, X.still(n)]];
  let x = starts[first](), made = once, uses = 1n, three = [], note = "";
  const draw = () => {
    svg.replaceChildren();
    shuffleOf(svg, x, at, "way--now", [220, 220]);
    const busy = new Set(X.moved(x));
    at.forEach((p, i) => {
      const g = S("g", { "data-at": i }, svg), k = three.indexOf(i);
      spot(g, p, 24, `slot ${k >= 0 ? "slot--on" : busy.has(i) ? "" : "slot--still"}`);
      text(g, [p[0], p[1] + 8], `slot__num ${k >= 0 ? "slot__num--on" : ""}`, i + 1);
      press(g, `Slot ${i + 1}${busy.has(i) ? `, carried to ${x[i] + 1}` : ", left alone"}${k >= 0 ? `, chosen as number ${k + 1}` : ""}`, () => {
        three = k >= 0 ? three.filter((j) => j !== i) : three.length < 3 ? [...three, i] : [i];
        note = "";
        keep(svg, draw);
      });
    });
    run.children[0].disabled = three.length < 3;
    const plan = three.length === 3 ? ` Slots ${three.map((i) => i + 1).join(", ")} get the numbers ${[three[1], three[2], three[0]].map((i) => i + 1).join(", ")}.` : ` Choose ${["three slots", "two more slots", "one more slot"][three.length]}.`;
    row.textContent = X.sayUses(made);
    says.textContent = note || `${uses === 1n ? `The machine moves ${X.moved(x).length === n ? `all ${n} cards` : `${X.moved(x).length} of ${n} cards`}.` : X.sayLeft(x, uses)}${uses > 1n && X.moved(x).length === 3 ? "" : plan}`;
  };
  const begin = (name) => ((first = name), (x = starts[name]()), (made = once), (uses = 1n), (three = []), (note = ""), draw());
  const run = buttons([
    ["Run on, and back with the new numbers", () => {
      const h = X.ring(n, three), w = X.four(x, h);
      if (X.moved(w).length) (x = w), (uses *= 2n), (made = uses > 4n ? uses : X.useAgain(made, h)), (three = []), (note = "");
      else note = "With these new numbers nothing would be left over. The arrows and the uses still show the shuffle from before. Choose three others.";
      draw();
    }],
    ["Start again", () => begin(first)],
  ]);
  row.classList.add("uses");
  box.append(side(says, row, run));
  draw();
  return { begin };
}

export const pieces = {
  beads(box) {
    const svg = picture(box, "0 0 720 380", "Two rings of eight beads that share one bead"), says = line(), row = line(), K = X.crossing(8, 8);
    const at = [];
    K.A.forEach((p, i) => (at[p] = [360 - 150 + 150 * Math.cos((i * Math.PI) / 4), 190 + 150 * Math.sin((i * Math.PI) / 4)]));
    K.B.forEach((p, i) => (at[p] = [360 + 150 - 150 * Math.cos((i * Math.PI) / 4), 190 - 150 * Math.sin((i * Math.PI) / 4)]));
    let p = X.still(K.size), done = [];
    const draw = () => {
      svg.replaceChildren();
      spot(svg, [210, 190], 150, "groove");
      spot(svg, [510, 190], 150, "groove");
      text(svg, [210, 202], "ring__name", "A");
      text(svg, [510, 202], "ring__name", "B");
      p.forEach((j, i) => {
        spot(svg, at[j], 27, i === j ? "bead" : "bead bead--off");
        text(svg, [at[j][0], at[j][1] + 9], i === j ? "bead__num" : "bead__num bead__num--off", i + 1);
      });
      const k = X.moved(p).length;
      says.textContent = !k ? (done.length ? "All beads are at home." : "All beads are at home. Turn a ring.") : k === 3 ? "Only three beads are not at home!" : `${k} beads are not at home.`;
      row.textContent = done.length ? `Your row: ${(done.length > 12 ? ["…", ...done.slice(-12)] : done).join(", ")}` : "Your row is still empty.";
    };
    const go = (s, name) => () => ((p = X.after(s, p)), done.push(name), draw());
    box.append(side(says, row, buttons([["A on", go(K.a, "A on")], ["A back", go(X.back(K.a), "A back")], ["B on", go(K.b, "B on")], ["B back", go(X.back(K.b), "B back")], ["All home", () => ((p = X.still(K.size)), (done = []), draw())]])));
    draw();
  },

  machine(box) {
    const starts = { inner: () => X.inner(12), outer: () => X.outer(12), on: () => X.onward(12), swaps: () => X.pairs(12) };
    const m = machine(box, 12, starts, "inner");
    box.querySelector(".side").append(choice([["inner", "Inner riffle"], ["outer", "Outer riffle"], ["on", "All one on"], ["swaps", "Six swaps"]], "inner", m.begin));
  },

  four(box) {
    machine(box, 4, { swaps: () => X.pairs(4) }, "swaps");
  },

  full(box) {
    const svg = picture(box, "0 0 760 400", "Left the shuffle and your ring, right what both make together"), says = line(), n = 7;
    const left = round(n, [190, 205], 150), right = round(n, [570, 205], 150);
    const good = () => {
      for (;;) {
        const q = X.anyEven(n);
        if (X.moved(q).length > 4 && X.shape(X.after(X.onward(n), q))[0] !== n) return q;
      }
    };
    let p = X.ring(n, [0, 4, 2, 5, 1]), list = [], helped = false;
    const draw = () => {
      svg.replaceChildren();
      shuffleOf(svg, p, left, "way--given", [190, 205]);
      list.forEach((i, k) => k && arrow(svg, left[list[k - 1]], left[i], "way--mine", [190, 205], -0.12));
      const whole = list.length === n, c = whole && X.ring(n, list), both = whole && X.after(c, p);
      if (whole) arrow(svg, left[list[n - 1]], left[list[0]], "way--mine", [190, 205], -0.12), shuffleOf(svg, both, right, "way--now", [570, 205]);
      left.forEach((q, i) => {
        const g = S("g", { "data-at": i }, svg), k = list.indexOf(i);
        spot(g, q, 24, `slot ${k >= 0 ? "slot--on" : ""}`);
        text(g, [q[0], q[1] + 8], `slot__num ${k >= 0 ? "slot__num--on" : ""}`, i + 1);
        press(g, `Place ${i + 1}, carried to ${p[i] + 1}${k >= 0 ? `, number ${k + 1} in your ring` : ""}`, () => {
          if (k >= 0 && k < list.length - 1) return;
          list = k >= 0 ? list.slice(0, -1) : [...list, i];
          helped = false;
          keep(svg, draw);
        });
        spot(svg, right[i], 24, whole ? "slot" : "slot slot--still");
        text(svg, [right[i][0], right[i][1] + 8], "slot__num", i + 1);
      });
      const s = whole && X.shape(both);
      says.textContent = !whole ? (list.length ? `Your ring: ${list.map((i) => i + 1).join(" to ")} … ${n - list.length} still to come.` : "The shuffle is drawn on the left. Press the places in the order of your ring.") : s[0] === n ? `One ring through all seven.${helped ? " This is the ring that the proof builds." : " You have found it."}` : `${s.length ? `Both together have ${s.length > 1 ? `rings of ${s.join(" + ")}` : `one ring of ${s[0]}`}${X.moved(both).length < n ? `, and ${X.word(n - X.moved(both).length)} left alone` : ""}` : "Both together leave all seven alone"}. Try another ring.`;
    };
    box.append(side(says, buttons([["Empty the ring", () => ((list = []), draw())], ["Another shuffle", () => ((p = good()), (list = []), draw())], ["Show one", () => ((list = X.rings(X.fullRing(p))[0]), (helped = true), draw())]])));
    draw();
  },

  random(box) {
    const says = line(), rows = el('<div class="tallies" aria-live="polite"></div>');
    const kinds = [["all", "every arrangement"], ["even", "exactly the even ones"], ["less", "less"]];
    let n = 4, sum = {}, tries = 0, last;
    const pair = line(), show = (p) => (X.moved(p).length ? X.rings(p).map((r) => `(${r.map((i) => i + 1).join(" ")})`).join("") : "nothing");
    const draw = () => {
      rows.innerHTML = kinds.map(([k, t]) => `<div class="tallies__row"><span>${t}</span><i style="--part:${tries ? (sum[k] || 0) / tries : 0}"></i><b>${sum[k] || 0}</b></div>`).join("");
      const all = sum.all || 0, good = all + (sum.even || 0);
      says.textContent = tries ? `Of ${tries} pairs of shuffles of ${n} things, ${good} can make every even shuffle, and ${all} of these can make every shuffle.` : `${n} things. Two shuffles are drawn by lot. What do they make together?`;
      pair.textContent = last ? `The last pair that made less: first ${show(last[0])}, second ${show(last[1])}.` : tries ? "No pair made less." : "";
    };
    const go = () => {
      for (let i = 0; i < 100; i++) {
        const a = X.any(n), b = X.any(n), c = X.count([a, b]), f = X.factorial(n);
        const k = c === f ? "all" : 2n * c === f && !X.odd(a) && !X.odd(b) ? "even" : "less";
        if (k === "less") last = [a, b];
        sum[k] = (sum[k] || 0) + 1;
      }
      tries += 100;
      draw();
    };
    pair.classList.add("pair");
    box.append(side(says, rows, pair, slider("Number of things", 3, 12, 1, n, (v) => ((n = v), (sum = {}), (tries = 0), (last = 0), draw())), buttons([["Draw 100 pairs", go], ["Forget them", () => ((sum = {}), (tries = 0), (last = 0), draw())]])));
    draw();
  },

  riffles(box) {
    const n = 12, svg = picture(box, "0 0 720 330", "Twelve cards in a row, and arcs that join the partners"), says = line(), x = (j) => 41 + j * 58;
    let p = X.still(n), times = 0;
    const draw = () => {
      svg.replaceChildren();
      for (let i = 0; i < n / 2; i++) {
        const [a, b] = [p[i], p[n - 1 - i]].sort((u, v) => u - v), r = (x(b) - x(a)) / 2;
        S("path", { d: `M${x(a)} 226A${r} ${(r * 0.62).toFixed(1)} 0 0 1 ${x(b)} 226`, class: "arc" }, svg);
      }
      p.forEach((j, i) => {
        S("rect", { x: x(j) - 24, y: 228, width: 48, height: 70, rx: 7, class: i < n / 2 ? "card" : "card card--low" }, svg);
        text(svg, [x(j), 273], "card__num", i + 1);
      });
      says.textContent = times ? `After ${X.many(times, "move")}. The top card is now ${p.indexOf(0) + 1}, the bottom card ${p.indexOf(n - 1) + 1}. An arc joins two cards that were partners at the beginning.` : "The pack lies from the top card, on the left, to the bottom card. An arc joins the partners: first and last, second and last but one, and so on.";
    };
    const go = (s) => () => ((p = X.after(s, p)), times++, draw());
    box.append(side(says, buttons([["Outer riffle", go(X.outer(n))], ["Inner riffle", go(X.inner(n))], ["Swap the top two", () => ((p = X.after(X.ring(n, [0, 1]), p)), times++, draw())], ["Start again", () => ((p = X.still(n)), (times = 0), draw())]])));
    draw();
  },

  ball(box) {
    const svg = picture(box, "-200 -200 400 400", "A ball with the axes of the two turns, and the axes of what is left if it is more than a millionth of a degree"), says = line(), rows = el('<div class="tallies" aria-live="polite"></div>');
    const v = { a: 25, b: 25, c: 90 }, R = 165;
    const eye = ([x, y, z]) => [R * (0.94 * x - 0.34 * y), -R * (0.94 * z + 0.12 * x + 0.32 * y)];
    const seg = (d, cls) => {
      const [x, y] = eye(d);
      S("line", { x1: -x * 1.08, y1: -y * 1.08, x2: x * 1.08, y2: y * 1.08, class: cls }, svg);
      return [x * 1.08, y * 1.08];
    };
    const sliders = {};
    const draw = () => {
      const list = X.shrink(v.a, v.b, v.c, 5), top = Math.max(...list.map((r) => r.angle), 1);
      svg.replaceChildren();
      spot(svg, [0, 0], R, "ball");
      list.slice(1).forEach((r, k) => X.drawn(r) && seg(r.axis, `axis axis--left axis--${k}`));
      seg([0, 0, 1], "axis axis--first");
      const t = (v.c * Math.PI) / 180;
      seg([Math.sin(t), 0, Math.cos(t)], "axis axis--second");
      rows.innerHTML = list.map((r, k) => `<div class="tallies__row"><span>${k ? `after ${k} time${k > 1 ? "s" : ""}` : "second turn"}</span><i style="--part:${r.angle / top}"></i><b>${X.showAngle(r.angle, r.nothing, X.places(list)).replace("<", "&lt;")}</b></div>`).join("");
      says.textContent = `First turn ${v.a}°, second turn ${v.b}°, angle between the axes ${X.showInput(v.c)}. ${X.sayBall(list)}${X.sayMissing(list)}`;
    };
    for (const [k, label, lo, hi, st] of [["a", "First turn", 5, 180, 1], ["b", "Second turn", 5, 180, 1], ["c", "Angle between the axes", 0, 90, "any"]]) sliders[k] = slider(label, lo, hi, st, v[k], (x) => ((v[k] = x), draw()));
    const set = (a, b, c) => () => {
      Object.assign(v, { a, b, c });
      for (const k in sliders) sliders[k].querySelector("input").value = v[k];
      draw();
    };
    box.append(side(says, rows, sliders.a, sliders.b, sliders.c, buttons([["Small turns", set(25, 25, 90)], ["Two axes of the icosahedron", set(72, 72, (Math.atan(2) * 180) / Math.PI)], ["Two half turns", set(180, 180, 45)]])));
    draw();
  },
};
