// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, el, line, buttons, choice, slider, press, num, focused } from "../draw.js";
import * as X from "./math.js";

const { range } = X;
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const list = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a.at(-1)}`);
/** Draw again, and give the focus back to the thing in the same place. */
const keep = (box, redraw) => {
  const all = () => [...box.querySelectorAll("button,[role=button],input")], at = all().indexOf(focused(box));
  redraw();
  if (at >= 0) all()[at]?.focus({ preventScroll: true });
};
const write = (g, x, y, text, cls = "") => (S("text", { x, y, dy: ".35em", "text-anchor": "middle", class: cls }, g).textContent = text);
const ring = (n, r) => range(n).map((i) => [r * Math.sin((2 * Math.PI * i) / n), -r * Math.cos((2 * Math.PI * i) / n)]);
/** Two ways round a square: across and then down, or down and then across. */
const square = (cells, across, down) => {
  const [a, b, c, d] = cells, node = el('<div class="se-square"></div>');
  const cell = (t, cls = "") => el(`<div class="se-cell ${cls}">${t}</div>`), arrow = (t, cls) => el(`<div class="se-arrow ${cls}"><span>${t}</span></div>`);
  node.append(cell(a), arrow(across, "se-across"), cell(b), arrow(down, "se-down"), el("<div></div>"), arrow(down, "se-down"), cell(c), arrow(across, "se-across"), cell(d, "se-end"));
  return node;
};

export const pieces = {
  network(box) {
    const says = line(), place = el("<div></div>");
    let n = 4, gates = [], from = null;
    const hit = (i) => {
      if (from == null) from = i;
      else if (from === i) from = null;
      else if (gates.length < 12) gates.push([Math.min(from, i), Math.max(from, i)]), (from = null);
      keep(box, show);
    };
    const show = () => {
      const bad = X.wrong(n, gates), l = bad[0] ?? range(n).map((i) => +(i < n / 2)), steps = X.run(gates, l), top = 28, gap = 192 / (n - 1), x = (k) => 92 + ((k + 0.5) * 452) / Math.max(gates.length + 1, 5), end = 580;
      const svg = S("svg", { viewBox: `0 0 620 ${2 * top + gap * (n - 1)}`, class: "se-svg", role: "group", "aria-label": `A network with ${n} wires` });
      range(n).forEach((i) => {
        const y = top + gap * i, stops = [62, ...gates.map((_, k) => x(k)), end - 14];
        range(stops.length - 1).forEach((k) => S("line", { x1: stops[k], x2: stops[k + 1], y1: y, y2: y, class: `se-wire se-is${steps[k][i]}` }, svg));
      });
      gates.forEach(([i, j], k) => {
        S("line", { x1: x(k), x2: x(k), y1: top + gap * i, y2: top + gap * j, class: "se-gate" }, svg);
        for (const w of [i, j]) S("circle", { cx: x(k), cy: top + gap * w, r: 6, class: "se-gate" }, svg);
      });
      range(n).forEach((i) => {
        const y = top + gap * i, g = S("g", { class: `se-start${from === i ? " se-held" : ""}` }, svg), last = steps.at(-1);
        S("rect", { x: 2, y: y - 21, width: 60, height: 42, rx: 21 }, g);
        write(g, 32, y, l[i], "se-num");
        press(g, `Wire ${i + 1}`, () => hit(i));
        write(svg, end, y, last[i], `se-num se-out${(i && last[i - 1] > last[i]) || (i < n - 1 && last[i] > last[i + 1]) ? " se-bad" : ""}`);
      });
      place.replaceChildren(svg);
      says.textContent = bad.length ? `${gates.length ? many(gates.length, "gate", "gates") : "No gates yet"}. Of the ${2 ** n} lists of zeros and ones ${many(bad.length, "comes out wrong", "come out wrong")}. This is one of them.` : `${many(gates.length, "gate", "gates")}. All ${2 ** n} lists of zeros and ones come out in order. So this network sorts everything.`;
    };
    const start = (k) => ((n = +k), (gates = []), (from = null), show());
    box.append(says, place, buttons([["Take the last gate away", () => (gates.pop(), (from = null), show())], ["Empty", () => start(n)]]), choice([["4", "Four wires"], ["5", "Five wires"]], "4", start));
    show();
  },

  blind(box) {
    const says = line(), place = el("<div></div>"), tell = (l) => (l.length ? l.map((x) => `<i class="se-letter se-l${x}">${x}</i>`).join("") : '<em class="se-none">empty</em>');
    let key = "one", to = "b", l = ["a", "c"];
    const show = () => {
      const f = (x) => (x === "a" ? to : x), box1 = X.boxes[key], out = box1.f(l), way = [out.map(f), box1.f(l.map(f))], same = String(way[0]) === String(way[1]);
      place.replaceChildren(square([tell(l), tell(out), tell(l.map(f)), `<div><small>replaced after the box</small>${tell(way[0])}</div><div><small>replaced before the box</small>${tell(way[1])}</div>`], box1.name, `$a$ becomes $${to}$`.replaceAll("$", "")));
      says.textContent = !l.length ? "The list is empty. Press a letter." : same ? "For this list both ways give the same." : "Here the two ways differ. This box looks at the entries.";
    };
    const add = (x) => () => (l.length < 5 && l.push(x), show());
    box.append(says, place, buttons([..."abcd"].map((x) => [x, add(x)]).concat([["Take the last one away", () => (l.pop(), show())]])), choice(Object.entries(X.boxes).map(([k, b]) => [k, b.name]), key, (k) => ((key = k), show())), choice([["b", "$a$ becomes $b$"], ["d", "$a$ becomes $d$"]], to, (k) => ((to = k), show())));
    show();
  },

  middle(box) {
    const T = [[-78, 56], [92, 56], [22, -74]], says = line(), place = el('<div class="se-plane"></div>');
    let key = "lines", push = 0, tall = 1, turn = 0;
    const foot = ([p, q, r]) => { const u = [r[0] - q[0], r[1] - q[1]], t = ((p[0] - q[0]) * u[0] + (p[1] - q[1]) * u[1]) / (u[0] ** 2 + u[1] ** 2); return [q[0] + t * u[0], q[1] + t * u[1]]; };
    const turns = (t) => [t, [t[1], t[2], t[0]], [t[2], t[0], t[1]]];
    /** The construction of the chosen middle in the triangle t, drawn into g. */
    const build = (g, t, cls) => {
      const c = X.middles[key].f(t), dist = (p) => Math.hypot(p[0] - c[0], p[1] - c[1]), go = (p, q) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, g);
      if (key === "lines") for (const [p, q, r] of turns(t)) go(p, [(q[0] + r[0]) / 2, (q[1] + r[1]) / 2]);
      else if (key === "heights") for (const s of turns(t)) go(s[0], foot(s)), go(s[0], c);
      else S("circle", { cx: c[0], cy: c[1], r: key === "around" ? dist(t[0]) : dist(foot([c, t[0], t[1]])), class: cls }, g);
      return c;
    };
    const show = () => {
      const c = Math.cos((turn * Math.PI) / 180), s = Math.sin((turn * Math.PI) / 180), A = [c, c * push - s * tall, s, s * push + c * tall], t = T.map((p) => X.slant(A, p));
      const svg = S("svg", { viewBox: "-200 -150 400 300", class: "se-svg", role: "img", "aria-label": "The triangle after pushing, with the old middle and the new one" });
      S("polygon", { points: t.join(" "), class: "se-tri" }, svg);
      build(S("g", { transform: `matrix(${A[0]} ${A[2]} ${A[1]} ${A[3]} 0 0)` }, svg), T, "se-old");
      const now = build(svg, t, "se-new"), old = X.slant(A, X.middles[key].f(T)), far = Math.hypot(now[0] - old[0], now[1] - old[1]);
      S("circle", { cx: old[0], cy: old[1], r: 10, class: "se-ring" }, svg);
      S("circle", { cx: now[0], cy: now[1], r: 5, class: "se-dot" }, svg);
      place.replaceChildren(svg);
      says.textContent = push === 0 && tall === 1 ? (turn ? "Only turned. The point lies in the ring." : "The triangle as it was. Push it.") : far < 1e-6 ? "The point lies in the ring." : "The point has left the ring.";
    };
    box.append(says, place, slider("Push aslant", -1, 1, 0.05, 0, (v) => ((push = v), show())), slider("Stretch", 0.6, 1.5, 0.05, 1, (v) => ((tall = v), show())), slider("Turn", 0, 90, 5, 0, (v) => ((turn = v), show())), choice(Object.entries(X.middles).map(([k, m]) => [k, m.name]), key, (k) => ((key = k), show())));
    show();
  },

  means(box) {
    const says = line(), place = el("<div></div>"), near = (v) => Math.abs(v - Math.round(v * 100) / 100) < 1e-9, tell = (v) => (near(v) ? num(v, Number.isInteger(Math.round(v * 1e6) / 1e6) ? 0 : 2) : `about ${num(v, 2)}`), whole = (a, b) => `${num(a, 0)} and ${num(b, 0)}`;
    let x = 1, y = 9, rule = "half", scale = "double";
    const show = () => {
      const M = X.means[rule].f, s = X.scales[scale].f, one = s(M(x, y)), two = M(s(x), s(y)), same = Math.abs(one - two) < 1e-9;
      place.replaceChildren(square([whole(x, y), tell(M(x, y)), whole(s(x), s(y)), `<div><small>changed after the rule</small>${tell(one)}</div><div><small>changed before the rule</small>${tell(two)}</div>`], X.means[rule].name, X.scales[scale].name.replaceAll("$", "")));
      says.textContent = x === y ? "Two equal numbers do not say much. Move one of them." : same ? "For these two numbers both ways give the same." : "The two ways differ.";
    };
    box.append(says, place, slider("First number", 0, 10, 1, x, (v) => ((x = v), show())), slider("Second number", 0, 10, 1, y, (v) => ((y = v), show())), choice(Object.entries(X.means).map(([k, m]) => [k, m.name]), rule, (k) => ((rule = k), show())), choice(Object.entries(X.scales).map(([k, m]) => [k, m.name]), scale, (k) => ((scale = k), show())));
    show();
  },

  orders(box) {
    const P = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]], says = line(), place = el('<div class="se-two"></div>');
    const line3 = (o) => `<b>${o.map((x) => x + 1).join(" ")}</b>`, moves = (p) => `<b>${p.map((y, i) => `<span>${i + 1} → ${y + 1}</span>`).join("")}</b>`;
    const G = { none: ["Old names", [0, 1, 2]], a: ["$1$ and $2$ exchanged", [1, 0, 2]], b: ["$2$ and $3$ exchanged", [0, 2, 1]], c: ["$1$ to $2$ to $3$ to $1$", [1, 2, 0]] };
    let key = "none";
    const show = () => {
      const g = G[key][1], half = (title, act, tell) => {
        const node = el(`<div><h4>${title}</h4><div class="se-six"></div></div>`), kept = P.filter((p) => String(act(g, p)) === String(p)).length;
        node.lastChild.append(...P.map((p) => { const q = act(g, p), same = String(q) === String(p); return el(`<div class="se-card${key !== "none" && same ? " se-kept" : ""}">${tell(p)}<small>${key === "none" ? "" : same ? "stays" : "becomes"}</small>${tell(q).replace("<b>", `<b class="se-then${key === "none" || same ? " se-hide" : ""}">`)}</div>`); }));
        return [node, kept];
      };
      const [a, m] = half("Orders", X.rename, line3), [b, k] = half("Rearrangements", X.conjugate, moves);
      place.replaceChildren(a, b);
      says.textContent = key === "none" ? "Six and six. Change the names." : `With these new names ${m ? m : "none"} of the six orders ${m > 1 ? "have" : "has"} stayed, and ${k} of the six rearrangements ${k === 1 ? "has" : "have"}.`;
    };
    box.append(says, place, choice(Object.entries(G).map(([k, v]) => [k, v[0]]), key, (k) => ((key = k), show())));
    show();
  },

  joyal(box) {
    const says = line(), place = el('<div class="se-two"></div>'), at = ring(6, 92);
    let f = [1, 2, 0, 0, 3, 5], from = null;
    const point = (svg, [x, y], i, cls, act) => {
      const g = S("g", { class: `se-point ${cls}`, transform: `translate(${x} ${y})` }, svg);
      if (act) S("circle", { r: 26, class: "se-far" }, g);
      S("circle", { r: 16 }, g);
      write(g, 0, 0, i + 1);
      if (act) press(g, `Point ${i + 1}`, act);
    };
    const hit = (i) => (from == null ? (from = i) : ((f[from] = i), (from = null)), keep(box, show));
    const show = () => {
      const on = X.recurrent(f), t = X.toTree(f);
      const left = S("svg", { viewBox: "-150 -150 300 300", class: "se-svg", role: "group", "aria-label": "A map from six points to themselves" });
      f.forEach((j, i) => {
        const [x, y] = at[i], cls = `se-go${on.includes(i) ? " se-round" : ""}`;
        const tip = (px, py, a) => S("path", { d: "M0 0L-11 -5.5L-11 5.5Z", class: `${cls} se-tip`, transform: `translate(${px} ${py}) rotate(${(a * 180) / Math.PI})` }, left);
        if (i === j) {
          const u = [x / 92, y / 92];
          S("circle", { cx: x + u[0] * 24, cy: y + u[1] * 24, r: 15, class: cls }, left);
          return;
        }
        const [X2, Y2] = at[j], d = Math.hypot(X2 - x, Y2 - y), u = [(X2 - x) / d, (Y2 - y) / d], back = f[j] === i, bend = back ? 22 : 0, m = [(x + X2) / 2 - u[1] * bend, (y + Y2) / 2 + u[0] * bend];
        const a = Math.atan2(Y2 - m[1], X2 - m[0]), end = [X2 - 18 * Math.cos(a), Y2 - 18 * Math.sin(a)];
        S("path", { d: `M${x} ${y}Q${m[0]} ${m[1]} ${end[0] - 6 * Math.cos(a)} ${end[1] - 6 * Math.sin(a)}`, class: cls }, left);
        tip(end[0], end[1], a);
      });
      at.forEach((p, i) => point(left, p, i, `${on.includes(i) ? "se-core" : ""}${from === i ? " se-held" : ""}`, () => hit(i)));

      const right = S("svg", { viewBox: "-150 -150 300 300", class: "se-svg", role: "img", "aria-label": "The tree that belongs to the map" }), kids = range(6).map((i) => range(6).filter((j) => !on.includes(j) && f[j] === i)), pos = [];
      let slot = 0;
      const lay = (i, depth) => { const k = kids[i].map((j) => lay(j, depth + 1)), x = k.length ? (k[0] + k.at(-1)) / 2 : slot++; pos[i] = [x, depth]; return x; };
      t.way.forEach((i) => lay(i, 0));
      const deep = Math.max(...pos.map((p) => p[1])), w = Math.min(54, 250 / Math.max(1, slot - 1)), h = Math.min(62, 210 / Math.max(1, deep));
      const q = pos.map(([x, y]) => [(x - (slot - 1) / 2) * w, (y - deep / 2) * h]);
      t.lines.forEach(([a, b], k) => S("line", { x1: q[a][0], y1: q[a][1], x2: q[b][0], y2: q[b][1], class: `se-go${k < t.way.length - 1 ? " se-round" : ""}` }, right));
      q.forEach((p, i) => point(right, p, i, on.includes(i) ? "se-core" : ""));
      const h0 = q[t.way[0]], h1 = q[t.way.at(-1)], one = t.way.length === 1;
      write(right, h0[0], h0[1] - 30, one ? "head and tail" : "head", "se-tag");
      if (!one) write(right, h1[0], h1[1] - 30, "tail", "se-tag");
      place.replaceChildren(left, right);
      says.textContent = from != null ? `Where shall the arrow of ${from + 1} go? Press a point, or ${from + 1} itself.` : one ? `Only ${on[0] + 1} lies on a circle, and it goes to itself. So the way consists of this one point.` : `On circles lie ${list(on.map((x) => x + 1))}. They go to ${list(t.way.map((x) => x + 1))}, in this order. So this is the way from the head to the tail.`;
    };
    box.append(says, place, buttons([["Another map", () => ((f = range(6).map(() => Math.floor(Math.random() * 6))), (from = null), show())]]));
    show();
  },

  leader(box) {
    const says = line(), place = el('<div class="se-plane"></div>');
    let n = 5, on, coins, count, told;
    const half = () => Math.random() < 0.5, left = () => on.filter(Boolean).length;
    const begin = (k = n) => ((n = +k), (on = Array(n).fill(true)), (coins = Array(n).fill(null)), (count = 0), (told = ""), show());
    const toss = () => {
      if (left() === 1) return begin();
      const was = left();
      ({ on, coins } = X.toss(on, half));
      count++;
      told = left() === 1 ? `Computer ${on.indexOf(true) + 1} is the leader, after ${many(count, "round", "rounds")}.` : left() === was ? `Round ${count}. ${coins.includes(1) ? "Everybody has a one" : "Nobody has a one"}, so nothing has changed.` : `Round ${count}. ${left()} are left.`;
      show();
    };
    const long = () => {
      let all = 0;
      for (let k = 0; k < 1000; k++) for (let o = Array(n).fill(true); o.filter(Boolean).length > 1; all++) o = X.toss(o, half).on;
      begin();
      says.textContent = `In 1000 races with ${n} computers it took ${num(all / 1000, 2)} rounds on average.`;
    };
    const show = () => {
      const p = ring(n, 100), svg = S("svg", { viewBox: "-150 -140 300 280", class: "se-svg", role: "img", "aria-label": `A ring of ${n} computers` });
      p.forEach((a, i) => { const b = p[(i + 1) % n]; S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "se-go" }, svg); });
      p.forEach(([x, y], i) => {
        const g = S("g", { class: `se-node${on[i] ? "" : " se-off"}${left() === 1 && on[i] ? " se-win" : ""}`, transform: `translate(${x} ${y})` }, svg);
        S("rect", { x: -23, y: -19, width: 46, height: 38, rx: 5 }, g);
        write(g, 0, 0, coins[i] ?? "");
      });
      place.replaceChildren(svg);
      says.textContent = told || `${n} equal computers, and all of them are in the race.`;
    };
    box.append(says, place, buttons([["Toss", toss], ["Begin again", () => begin()], ["A thousand races", long]]), choice([2, 3, 5, 8].map((k) => [String(k), `${k} computers`]), "5", begin));
    begin();
  },
};
