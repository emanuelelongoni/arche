// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip, num } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, [x1, y1], [x2, y2], cls) => S("line", { x1, y1, x2, y2, class: cls }, parent);
const word = (parent, x, y, text, cls = "small") => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const path = (list, close = true) => `M${list.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L")}${close ? "Z" : ""}`;

export const pieces = {
  lamps(box) {
    const lamps = X.SCREEN.map((p) => [...p]), NAMES = ["R", "G", "B"];
    let n = 540;
    const svg = picture(box, "0 0 760 560", "The map of the colours, with three lamps"), says = line();
    svg.setAttribute("role", "group");
    const px = ([x, y]) => [150 + 590 * x, 540 - 590 * y], back = ([x, y]) => [(x - 150) / 590, (540 - y) / 590];
    S("path", { d: path(X.PURE.map((p) => px(p.slice(1)))), class: "lamps__map" }, svg);
    const clip = S("clipPath", { id: "lamps-screen" }, svg);
    S("path", { d: path(X.SCREEN.map(px)) }, clip);
    const cells = S("g", { "clip-path": "url(#lamps-screen)" }, svg), d = 0.02;
    for (let x = 0.15; x < 0.66; x += d) for (let y = 0.05; y < 0.62; y += d) if (X.shares(X.SCREEN, [x, y]).every((v) => v > -0.1)) {
      const [u, v] = px([x, y]);
      S("rect", { x: u - 6.6, y: v - 6.6, width: 13.2, height: 13.2, fill: X.colour([x, y]) }, cells);
    }
    S("path", { d: path(X.PURE.map((p) => px(p.slice(1)))), class: "lamps__border" }, svg);
    for (const m of [460, 480, 500, 520, 540, 560, 580, 600, 700]) { const [x, y] = px(X.pure(m)), left = m <= 500; dot(svg, [x, y], 4, "lamps__tick"); word(svg, x + (left ? -12 : m === 520 ? 0 : 12), y + (m === 520 ? -12 : left ? 6 : 2), m, `lamps__num ${left ? "lamps__num--end" : m === 520 ? "" : "lamps__num--start"}`); }
    const tri = S("path", { class: "lamps__tri" }, svg), target = S("circle", { r: 11, class: "lamps__target" }, svg);
    const hands = lamps.map((_, i) => {
      const g = grip(svg, { label: () => `Lamp ${NAMES[i]}`, cls: "lamps__lamp", step: 12, at: () => px(lamps[i]), to: (p) => {
        const was = lamps[i];
        lamps[i] = X.onMap(back(p));
        if (X.area(lamps) < 0.002) lamps[i] = was;
        draw();
      } });
      word(g, 0, 7, NAMES[i], "lamps__name");
      return g;
    });
    const draw = () => {
      hands.forEach((h) => h.draw());
      tri.setAttribute("d", path(lamps.map(px)));
      const [cx, cy] = px(X.pure(n)), w = X.shares(lamps, X.pure(n));
      target.setAttribute("cx", cx), target.setAttribute("cy", cy);
      says.textContent = `The light ${n} is ${w.map((v, i) => `${num(v, 2)} ${NAMES[i]}`).join(" + ").replaceAll("+ -", "− ").replaceAll("+ −", "− ")}. ${w.some((v) => v < -0.005) ? "No lamp can shine with a negative strength." : "These lamps can mix it."} The triangle covers ${Math.round((100 * X.area(lamps)) / X.area(X.PURE.map((p) => p.slice(1))))} per cent of the map.`;
    };
    box.append(says, slider("Pure light", 460, 620, 10, n, (v) => ((n = v), draw())), buttons([["The lamps of a usual screen", () => (X.SCREEN.forEach((p, i) => (lamps[i] = [...p])), draw())]]));
    draw();
  },

  pins(box) {
    const w = [1, 1, 1];
    const svg = picture(box, "0 0 760 400", "A curve that is bent upwards, with three weights on it"), says = line();
    const P = ([x, y]) => [80 + 75 * x, 370 - 62 * y], NAMES = ["A", "B", "C"];
    const draw = () => {
      svg.replaceChildren();
      S("path", { d: path(X.range(111, -10).map((i) => P([i / 10, X.bent(i / 10)])), false), class: "pins__curve" }, svg);
      const pts = X.PINS.map((x) => [x, X.bent(x)]), c = X.centre(w), low = [c[0], X.bent(c[0])], gap = c[1] - low[1];
      S("path", { d: path(pts.map(P)), class: "pins__tri" }, svg);
      pts.forEach((p, i) => { const [x, y] = P(p); if (Math.abs(w[i]) > 0.01) dot(svg, [x, y], 8 + 9 * Math.sqrt(Math.abs(w[i])), w[i] > 0 ? "pins__load" : "pins__load pins__load--neg"); dot(svg, [x, y], 5, "pins__pin"); word(svg, x + (i === 1 ? 6 : 34), y + (i === 1 ? 50 : 32), NAMES[i], "pins__name"); });
      seg(svg, P(c), P(low), "pins__gap");
      dot(svg, P(c), 9, "pins__centre");
      says.textContent = `The centre of gravity is ${Math.abs(gap) < 0.005 ? "on the curve" : gap > 0 ? "above the curve" : "below the curve"}${Math.abs(gap) < 0.005 ? "" : `, by ${num(Math.abs(gap), 2)}`}.`;
    };
    box.append(says, side(slider("A", 1, 4, 0.1, 1, (v) => ((w[0] = v), draw())), slider("B", 0, 4, 0.1, 1, (v) => ((w[1] = v), draw()))), slider("C", -0.15, 4, 0.05, 1, (v) => ((w[2] = Math.round(v * 100) / 100), draw())));
    draw();
  },

  corners(box) {
    const START = [[60, 330], [150, 70], [290, 300], [420, 60], [560, 340], [700, 110]];
    let pts = START.map((p) => [...p]), times = 0, rule = "saw", high = 200, tilt = 0;
    const svg = picture(box, "0 0 760 400", "A polygon, and the curve that is made from it"), says = line();
    svg.setAttribute("role", "group");
    const under = S("g", {}, svg);
    const hands = pts.map((_, i) => grip(svg, { label: () => `Point ${i + 1}`, cls: "corners__point", step: 15, at: () => pts[i], to: ([x, y]) => ((pts[i] = [Math.max(20, Math.min(740, x)), Math.max(20, Math.min(380, y))]), draw()) }));
    const draw = () => {
      under.replaceChildren();
      hands.forEach((h) => h.draw());
      let now = pts;
      for (let k = 0; k < times; k++) now = X[rule](now);
      const at = (x) => high + tilt * (x - 380), count = (list) => X.changes(list.map(([x, y]) => y - at(x) + 1e-6));
      S("path", { d: path(pts, false), class: "corners__old" }, under);
      if (times) S("path", { d: path(now, false), class: "corners__new" }, under);
      if (times && times < 3) now.forEach((p) => dot(under, p, 5, "corners__dot"));
      seg(under, [-10, at(-10)], [770, at(770)], "corners__line");
      says.textContent = `The line crosses the polygon ${X.range(20)[count(pts)]} times${times ? `, and the new one ${count(now)} times` : ""}.`.replaceAll("1 times", "once").replaceAll("2 times", "twice");
    };
    box.append(
      choice([["saw", "Saw the corners off"], ["through", "Go through the points"]], rule, (v) => ((rule = v), draw())),
      says,
      buttons([["Once more", () => ((times = Math.min(6, times + 1)), draw())], ["One step back", () => ((times = Math.max(0, times - 1)), draw())], ["The first points", () => ((pts = START.map((p) => [...p])), (times = 0), draw())]]),
      side(slider("Line up", 20, 380, 5, 200, (v) => ((high = 400 - v), draw())), slider("Tilt", -0.8, 0.8, 0.05, 0, (v) => ((tilt = -v), draw()))),
    );
    draw();
  },

  net(box) {
    const NETS = [[262, 6], [48, 34]].map(([s, e]) => ({ ...X.net(s), e })), r = X.dice(5);
    let k = 0, pos, steps = 0, force = 1;
    const svg = picture(box, "0 0 760 480", "A net of threads in a frame with eight nails"), says = line(), P = ([x, y]) => [380 + 236 * x, 240 - 236 * y];
    const tangle = () => { const n = NETS[k]; pos = [...n.P.slice(0, X.OUTER), ...X.tangle(r, n.P.length - X.OUTER)]; steps = 0; };
    const draw = () => {
      svg.replaceChildren();
      const n = NETS[k], { n: c, bad } = X.crossings(n, pos);
      n.E.forEach(([a, b], i) => seg(svg, P(pos[a]), P(pos[b]), `net__thread ${bad.has(i) ? "net__thread--bad" : ""} ${i === n.e ? "net__thread--one" : ""}`));
      pos.forEach((p, v) => dot(svg, P(p), v < X.OUTER ? 10 : 8, v < X.OUTER ? "net__nail" : "net__knot"));
      says.textContent = `${c === 0 ? "No crossings." : c === 1 ? "One crossing." : `${c} crossings.`}${steps ? ` Steps: ${steps}.` : ""}`;
    };
    const strong = slider("The thick thread", -1.1, 1, 0.1, 1, (v) => { force = v; const n = NETS[k]; pos = X.rest(n, n.E.map((_, i) => (i === n.e ? (Math.abs(v) < 0.01 ? 0 : v) : 1))); steps = 0; draw(); });
    const reset = () => { strong.querySelector("input").value = 1; force = 1; };
    box.append(
      choice([[0, "First net"], [1, "Second net"]], 0, (v) => ((k = v), reset(), tangle(), draw())), says,
      buttons([["One step", () => (reset(), (pos = X.step(NETS[k], pos)), steps++, draw())], ["Let go until it rests", () => (reset(), (pos = X.rest(NETS[k])), (steps = 0), draw())], ["Tangle again", () => (reset(), tangle(), draw())]]),
      strong,
    );
    tangle();
    draw();
  },

  many(box) {
    let n = 1, set = "three";
    const svg = picture(box, "0 0 760 460", "The choices of one family, and the averages of several"), says = line(), P = ([x, y]) => [200 + 92 * x, 415 - 92 * y];
    const draw = () => {
      svg.replaceChildren();
      const A = X.SETS[set], pts = X.sums(A, n);
      S("path", { d: path(A.map(P)), class: "many__hull" }, svg);
      const size = Math.max(3.2, 11 - n * 0.9);
      for (const p of pts) dot(svg, P([p[0] / n, p[1] / n]), size, "many__mean");
      for (const p of A) dot(svg, P(p), 13, "many__choice");
      says.textContent = n === 1 ? `One family has ${A.length} choices.` : `${n} families have ${pts.length} different averages.`;
    };
    box.append(choice([["three", "Three points"], ["two", "Two pairs"], ["ring", "Five points"]], set, (v) => ((set = v), draw())), says, slider("Families", 1, 12, 1, 1, (v) => ((n = v), draw())));
    draw();
  },

  teams(box) {
    let team = X.range(25).map((i) => (i % 5) + Math.floor(i / 5) < 4);
    const svg = picture(box, "0 0 760 460", "Twenty-five people on a square, in two teams"), says = line(), at = (i) => [212 + 84 * (i % 5), 62 + 84 * Math.floor(i / 5)];
    svg.setAttribute("role", "group");
    const draw = (keep) => {
      svg.replaceChildren();
      const bad = X.GROUPS.filter((g) => X.gap(team, g) > 1);
      team.forEach((t, i) => {
        const [x, y] = at(i), g = S("g", { class: `teams__one ${t ? "teams__one--a" : ""}` }, svg);
        S("rect", { x: x - 34, y: y - 34, width: 68, height: 68, rx: 12 }, g);
        press(g, `Row ${Math.floor(i / 5) + 1}, column ${(i % 5) + 1}, team ${t ? 1 : 2}`, () => ((team[i] = !team[i]), draw(i)));
        g.dataset.i = i;
      });
      for (const g of bad) for (let j = 0; j < 5; j++) {
        const a = at(g[j]), b = at(g[(j + 1) % 5]);
        if (Math.abs(a[0] - b[0]) < 90 && Math.abs(a[1] - b[1]) < 90) seg(svg, a, b, "teams__bad");
      }
      if (keep !== undefined) svg.querySelector(`[data-i="${keep}"]`).focus();
      says.textContent = `${20 - bad.length} of the 20 groups are fair. The greatest difference is ${Math.max(...X.GROUPS.map((g) => X.gap(team, g)))}.`;
    };
    box.append(says, buttons([["From the beginning", () => ((team = X.range(25).map((i) => (i % 5) + Math.floor(i / 5) < 4)), draw())]]));
    draw();
  },
};
