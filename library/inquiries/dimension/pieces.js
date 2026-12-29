// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, grip, inline, el, group, focused } from "../draw.js";
import * as X from "./math.js";

const show = (x, d = 2) => x.toFixed(d).replace("-", "−");
/** Draws again and gives the focus back to the thing with the same number. */
const keep = (box, draw) => {
  const all = () => [...box.querySelectorAll('[role="button"]')], i = all().indexOf(focused(box));
  draw();
  if (i >= 0) all()[i]?.focus({ preventScroll: true });
};
const words = (n) => ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"][n] ?? String(n);

export const pieces = {
  game(box) {
    let role = "cut", state, trees, colours = false, said;
    const svg = picture(box, "0 0 700 400", "Ten wires between two lamps"), says = line();
    const again = () => {
      state = Array(10).fill(0);
      trees = X.twoTrees(state);
      said = role === "cut" ? "Cut a wire." : "";
      if (role === "glue") cut();
      draw();
    };
    const cut = () => {
      const w = X.cut(state);
      state[w] = 1;
      said = X.over(state) === "apart" ? "The machine has cut the last path. The lamps are apart." : "The machine has cut a wire. Glue one.";
    };
    const end = () => X.over(state) !== null;
    const move = (w) => {
      if (state[w] || end()) return;
      state[w] = role === "cut" ? 1 : 2;
      if (role === "cut") {
        if (X.over(state) === "apart") said = "The lamps are apart. You have won.";
        else {
          state[X.glue(state)] = 2;
          said = X.over(state) === "joined" ? "A path of glued wires joins the lamps. You have lost." : "One wire is glued now. Cut another one.";
        }
      } else if (X.over(state) === "joined") said = "Your glued wires join the lamps. You have won.";
      else cut();
      if (role === "cut" || end()) trees = X.twoTrees(state);
      keep(box, draw);
    };
    const draw = () => {
      // with the glue in hand the colours show the two trees before the last cut
      if (role === "glue" && !end()) { const last = X.twoTrees(state); if (last) trees = last; else if (trees) trees = trees.map((t) => t.filter((w) => state[w] !== 1)); }
      svg.replaceChildren();
      X.wires.forEach((name, w) => {
        const [p, q] = [...name].map((n) => X.spots[n]), at = { x1: p[0], y1: p[1], x2: q[0], y2: q[1] };
        const tone = colours && state[w] === 0 && trees ? (trees[0].includes(w) ? " di-blue" : trees[1].includes(w) ? " di-gold" : "") : "";
        const g = group(svg, { class: `di-wire di-s${state[w]}${tone}` });
        S("line", { ...at, class: "di-hit" }, g);
        S("line", { ...at, class: "di-line" }, g);
        const what = ["", ", cut", ", glued"][state[w]];
        if (!state[w] && !end()) press(g, `Wire from ${name[0]} to ${name[1]}${what}`, () => move(w));
      });
      const lit = X.over(state) === "joined";
      for (const [n, [x, y]] of Object.entries(X.spots)) {
        const lamp = n === "A" || n === "B";
        S("circle", { cx: x, cy: y, r: lamp ? 25 : 9, class: lamp ? `di-lamp${lit ? " di-lit" : ""}` : "di-spot" }, svg);
        if (lamp) S("text", { x, y: y + 8, class: "di-name" }, svg).textContent = n;
      }
      says.textContent = said;
    };
    const row = buttons([["Show two colours", () => ((colours = !colours), row.children[0].setAttribute("aria-pressed", colours), draw())], ["Begin again", () => again()]]);
    row.children[0].setAttribute("aria-pressed", false);
    box.append(says, choice([["cut", "You cut"], ["glue", "You glue"]], role, (v) => ((role = v), again())), row);
    again();
  },

  cheap(box) {
    let built = [];
    const svg = picture(box, "0 0 700 440", "Seven villages and twelve possible roads"), says = line(), least = X.net(X.greedy()).price;
    const draw = () => {
      svg.replaceChildren();
      X.roads.forEach(([name, price], r) => {
        const [p, q] = [...name].map((n) => X.villages[n]), on = built.includes(r), g = group(svg, { class: `di-road${on ? " di-on" : ""}` }), at = { x1: p[0], y1: p[1], x2: q[0], y2: q[1] };
        const s = { ef: 0.68, dg: 0.68, de: 0.42 }[name] ?? 0.5, m = [p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1])];
        S("line", { ...at, class: "di-hit" }, g);
        S("line", { ...at, class: "di-line" }, g);
        S("circle", { cx: m[0], cy: m[1], r: 20, class: "di-tag" }, g);
        S("text", { x: m[0], y: m[1] + 7, class: "di-price" }, g).textContent = price;
        press(g, `Road for ${price}${on ? ", built" : ""}`, () => ((built = on ? built.filter((x) => x !== r) : [...built, r]), keep(box, draw)));
        g.setAttribute("aria-pressed", on);
      });
      for (const [x, y] of Object.values(X.villages)) S("circle", { cx: x, cy: y, r: 13, class: "di-town" }, svg);
      const { price, pieces, loops } = X.net(built), text = [`Price ${price}.`];
      if (pieces > 1) text.push(`The villages are still in ${words(pieces)} separate pieces.`);
      else text.push(price === least ? "All villages are joined, and it cannot be done for less." : "All villages are joined. It can be done for less.");
      if (loops) text.push("There is a loop in the net, so at least one road is superfluous.");
      says.textContent = text.join(" ");
    };
    box.append(says, buttons([["Begin again", () => ((built = []), draw())]]));
    draw();
  },

  lines(box) {
    let h = 1, turn = 25;
    const svg = picture(box, "0 0 700 460", "Six lines through the middle of a box"), says = line(), k = 165;
    const see = ([x, y, z]) => {
      const t = (turn * Math.PI) / 180, u = x * Math.cos(t) - y * Math.sin(t), v = x * Math.sin(t) + y * Math.cos(t), s = 0.42;
      return [350 + k * u, 230 - k * (z * Math.cos(s) + v * Math.sin(s)), v * Math.cos(s) - z * Math.sin(s)];
    };
    const draw = () => {
      svg.replaceChildren();
      const c = 0.78, corner = (i) => [i & 1 ? c : -c, i & 2 ? c : -c, i & 4 ? c : -c];
      for (let i = 0; i < 8; i++) for (const b of [1, 2, 4]) if (!(i & b)) { const p = see(corner(i)), q = see(corner(i | b)); S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "di-box" }, svg); }
      X.sixLines(h)
        .flatMap((v, i) => [1, -1].map((s) => ({ i, p: see(v.map((x) => 1.25 * s * x)) })))
        .sort((a, b) => b.p[2] - a.p[2])
        .forEach(({ i, p }) => { S("line", { x1: 350, y1: 230, x2: p[0], y2: p[1], class: `di-ray di-r${i >> 1}`, "stroke-width": 8 - 3 * p[2] }, svg); });
      const [a, b] = X.angles(h), same = Math.abs(a - b) < 0.4;
      says.textContent = `Three of the angles have ${show(a, 1)}°, the other twelve ${show(b, 1)}°.${same ? " So all fifteen agree, as nearly as one can see it here." : ""}`;
    };
    box.append(says, slider("Open and close, $h$", 0.1, 2.4, 0.002, h, (v) => ((h = v), draw())), slider("Turn", 0, 360, 1, turn, (v) => ((turn = v), draw())));
    draw();
  },

  nine(box) {
    let chosen = [0, 4], seed = 11, mix;
    const svg = picture(box, "0 0 720 480", "Three lines across three lines, and a cubic curve"), says = line(), on = ([x, y]) => [360 + 240 * x, 240 - 240 * y];
    const clip = `di-clip-${Math.random().toString(36).slice(2)}`;
    S("rect", { x: 0, y: 0, width: 720, height: 480 }, S("clipPath", { id: clip }, S("defs", {}, svg)));
    for (const l of [...X.A3, ...X.B3]) { const [p, q] = l.map(on); S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "di-thin" }, svg); }
    const curve = S("path", { class: "di-curve", "clip-path": `url(#${clip})` }, svg), dots = group(svg);
    const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647 - 0.5;
    const other = () => ((mix = Array.from({ length: 10 }, rnd)), draw());
    const draw = () => {
      const basis = X.cubics(chosen.map((i) => X.nine[i])), c = Array(10).fill(0);
      basis.forEach((b, i) => b.forEach((x, j) => (c[j] += mix[i] * x)));
      curve.setAttribute("d", X.contour(c).map((s) => { const [p, q] = s.map(on); return `M${p[0].toFixed(1)} ${p[1].toFixed(1)}L${q[0].toFixed(1)} ${q[1].toFixed(1)}`; }).join(""));
      dots.replaceChildren();
      X.nine.forEach((p, i) => {
        const [x, y] = on(p), sel = chosen.includes(i), g = group(dots, { class: `di-cross${sel ? " di-sel" : ""}` });
        S("circle", { cx: x, cy: y, r: 36, class: "di-none" }, g);
        S("circle", { cx: x, cy: y, r: 12, class: "di-dot" }, g);
        press(g, `Crossing ${i + 1}`, () => ((chosen = sel ? chosen.filter((k) => k !== i) : [...chosen, i]), keep(box, draw)));
        g.setAttribute("aria-pressed", sel);
      });
      const n = chosen.length;
      says.textContent = `${n === 0 ? "No point is chosen" : n === 1 ? "One point is chosen" : `${words(n)[0].toUpperCase()}${words(n).slice(1)} points are chosen`}. The cubic polynomials that are zero there form a space with ${words(basis.length)} dimensions.${n === 9 ? " The last point has cost nothing." : ""}`;
    };
    box.append(says, buttons([["Another curve", other], ["No points", () => ((chosen = []), other())]]));
    other();
  },

  hexagon(box) {
    let ts = [...X.startHexagon];
    const svg = picture(box, "0 0 700 460", "Six points on an ellipse, and the meeting points of opposite sides"), says = line();
    S("ellipse", { cx: X.E.x, cy: X.E.y, rx: X.E.a, ry: X.E.b, class: "di-ell" }, svg);
    const back = group(svg), front = group(svg);
    const gap = (i, t) => Math.min(...ts.map((u, j) => (i === j ? 9 : Math.abs(Math.atan2(Math.sin(t - u), Math.cos(t - u))))));
    const grips = ts.map((_, i) => grip(svg, { label: () => `Point ${i + 1}`, cls: "di-six", step: 14, at: () => X.onEllipse(ts[i]), to: (p) => { const t = X.angleOf(p); if (gap(i, t) > 0.12) (ts[i] = t), draw(); } }));
    const names = ts.map((_, i) => Object.assign(S("text", { class: "di-num" }, svg), { textContent: i + 1 }));
    const draw = () => {
      const p = ts.map(X.onEllipse), m = X.meetings(ts);
      back.replaceChildren(), front.replaceChildren();
      X.opposite.forEach((pair, k) => pair.forEach((s) => {
        const [a, b] = s.map((i) => p[i]), u = [b[0] - a[0], b[1] - a[1]], n = 1500 / Math.hypot(...u);
        S("line", { x1: a[0] - n * u[0], y1: a[1] - n * u[1], x2: b[0] + n * u[0], y2: b[1] + n * u[1], class: `di-long di-h${k}` }, back);
        S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: `di-side di-h${k}` }, back);
      }));
      const seen = m.filter((q) => q && q[0] > 5 && q[0] < 695 && q[1] > 5 && q[1] < 455);
      if (m.every(Boolean)) {
        const far = [[0, 1], [1, 2], [0, 2]].reduce((best, [i, j]) => { const d = Math.hypot(m[i][0] - m[j][0], m[i][1] - m[j][1]); return d > best[0] ? [d, m[i], m[j]] : best; }, [0]);
        if (far[0] > 1) { const [d, a, b] = far, u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d]; S("line", { x1: a[0] - 1500 * u[0], y1: a[1] - 1500 * u[1], x2: b[0] + 1500 * u[0], y2: b[1] + 1500 * u[1], class: "di-pascal" }, front); }
      }
      m.forEach((q, k) => q && S("circle", { cx: q[0], cy: q[1], r: 10, class: `di-meet di-m${k}` }, front));
      grips.forEach((g) => g.draw());
      names.forEach((t, i) => { const [x, y] = p[i], d = Math.hypot(x - X.E.x, y - X.E.y); t.setAttribute("x", x + (30 * (x - X.E.x)) / d), t.setAttribute("y", y + 7 + (30 * (y - X.E.y)) / d); });
      says.textContent = m.some((q) => !q) ? "Two opposite sides are parallel now, and do not meet." : seen.length < 3 ? `${seen.length === 2 ? "One meeting point is" : `${seen.length === 1 ? "Two" : "Three"} meeting points are`} outside the picture.` : `Three meeting points. The distance of one of them from the line through the two others is ${show(X.off(m), 1)}, where the ellipse is 580 wide.`;
    };
    box.append(says, buttons([["Begin again", () => ((ts = [...X.startHexagon]), draw())]]));
    draw();
  },

  steps(box) {
    let s = [0, 0, 0];
    const says = line(), rows = el('<div class="di-steps"></div>'), names = ["$x$", "$x^2$", "$x^3$"];
    const poly = (c, over) => {
      const parts = [];
      for (let k = 3; k >= 0; k--) {
        const n = c[k] ?? 0;
        if (!n) continue;
        const g = ((a, b) => { while (b) [a, b] = [b, a % b]; return a; })(Math.abs(n), over), a = Math.abs(n) / g, b = over / g;
        parts.push(`${n < 0 ? "-" : parts.length ? "+" : ""}${b > 1 ? `\\frac{${a}}{${b}}` : a === 1 && k ? "" : a}${k > 1 ? `x^${k}` : k ? "x" : ""}`);
      }
      return parts.join(" ") || "0";
    };
    const cells = names.map((n, i) => {
      const less = el('<button type="button">−</button>'), more = el('<button type="button">+</button>'), out = el("<span></span>");
      less.setAttribute("aria-label", `One sixth less of ${["x", "x squared", "x cubed"][i]}`), more.setAttribute("aria-label", `One sixth more of ${["x", "x squared", "x cubed"][i]}`);
      const act = (d) => () => ((s[i] = Math.max(-6, Math.min(6, s[i] + d))), draw());
      less.addEventListener("click", act(-1)), more.addEventListener("click", act(1));
      rows.append(less, more, out);
      return out;
    });
    const table = el('<div class="di-sums"></div>');
    const draw = () => {
      cells.forEach((c, i) => (c.innerHTML = inline(`$${s[i] < 0 ? "-" : ""}\\frac{${Math.abs(s[i])}}6$ times ${names[i]}`)));
      const g = X.growth(s), done = g.every((v, i) => v === X.squares[i]);
      says.innerHTML = inline(`$S(x) = ${poly([0, ...s], 6)}$. From $x$ to $x + 1$ it grows by $${poly(g, 6)}$. ${done ? "That is $(x+1)^2$. You have the formula." : "It should be $x^2 + 2x + 1$."}`);
      table.replaceChildren(...["n", "S(n)", "should be"].map((t) => el(`<span class="di-head">${t}</span>`)));
      for (const n of [1, 2, 3, 4]) {
        const v = X.valueOf(s, n), want = (n * (n + 1) * (2 * n + 1)) / 6;
        table.append(...[n, Number.isInteger(v) ? show(v, 0) : show(v), want].map((t, i) => el(`<span class="${i === 1 && Math.abs(v - want) < 1e-9 ? "di-ok" : ""}">${t}</span>`)));
      }
    };
    box.append(says, rows, table, buttons([["Begin again", () => ((s = [0, 0, 0]), draw())]]));
    draw();
  },

  cards(box) {
    let set = [];
    const svg = picture(box, "0 0 700 270", "Three trays with nine places each"), says = line(), at = (k) => { const [t, r, c] = X.digits(k); return [25 + t * 230 + c * 64, 30 + r * 72]; };
    const draw = () => {
      svg.replaceChildren();
      const bad = X.linesIn(set), hot = new Set(bad[0] ?? []);
      for (const t of [0, 1, 2]) S("rect", { x: 12 + t * 230, y: 16, width: 216, height: 236, rx: 10, class: "di-tray" }, svg);
      for (let k = 0; k < 27; k++) {
        const [x, y] = at(k), on = set.includes(k), g = group(svg, { class: `di-card${on ? " di-in" : ""}${hot.has(k) ? " di-hot" : ""}` }), [t, r, c] = X.digits(k);
        S("rect", { x, y, width: 60, height: 66, rx: 7 }, g);
        if (on) S("circle", { cx: x + 30, cy: y + 33, r: 14 }, g);
        press(g, `Tray ${t + 1}, row ${r + 1}, column ${c + 1}${on ? ", a card" : ""}`, () => ((set = on ? set.filter((i) => i !== k) : [...set, k]), keep(box, draw)));
        g.setAttribute("aria-pressed", on);
      }
      const n = set.length;
      says.textContent = bad.length ? `${n} cards. There ${bad.length === 1 ? "is one line" : `are ${bad.length} lines`} among them, and one is marked.` : `${n === 0 ? "No cards" : n === 1 ? "One card" : `${n} cards`}${n < 3 ? "" : " and no line"}.${n === 9 ? " There is no larger number without a line." : ""}`;
    };
    box.append(says, buttons([["Take all away", () => ((set = []), draw())]]));
    draw();
  },
};
