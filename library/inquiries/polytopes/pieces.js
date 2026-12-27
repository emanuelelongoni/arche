// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, [p, q], cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, parent);
const poly = (parent, list, cls) => S("polygon", { points: list.map((p) => p.map((v) => v.toFixed(1)).join()).join(" "), class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
/** An arrow head on the way from p to q; `f` says how far. */
const head = (parent, p, q, cls, f = 0.5, size = 9) => {
  const l = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1, d = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], m = [p[0] + f * (q[0] - p[0]), p[1] + f * (q[1] - p[1])];
  const at = (a, b) => `${m[0] + a * d[0] - b * d[1]} ${m[1] + a * d[1] + b * d[0]}`;
  S("path", { d: `M${at(size, 0)}L${at(-size * 0.7, size * 0.8)}L${at(-size * 0.7, -size * 0.8)}Z`, class: cls }, parent);
};
/** A strip about a segment, so that a thin line can be pressed. */
const wide = (svg, [[a, b], [c, d]], w, name) => {
  const l = Math.hypot(c - a, d - b) || 1, x = ((b - d) / l) * (w / 2), y = ((c - a) / l) * (w / 2);
  return poly(svg, [[a + x, b + y], [c + x, d + y], [c - x, d - y], [a - x, b - y]], name);
};
/** Draw again, and give the focus back to the thing with the same name. */
const keep = (svg, redraw) => {
  const name = svg.contains(focused(svg)) && focused(svg).getAttribute("aria-label");
  redraw();
  if (name) [...svg.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const boxes = (list, under) => list.map((n, i) => `<span><b>${n}</b>${under(i)}</span>`).join("");

/** A solid seen from the side: back edges dashed, walls in front filled. `eyes` are corners turned to [right, away, up]. */
function show(svg, { walls, edges }, eyes, K, lit = () => "") {
  const at = eyes.map(([x, , z]) => [x * K, -z * K]);
  // the mean of the corners lies inside, so a wall is in front if it lies before that point
  const mid = eyes.reduce((s, e) => s.map((x, i) => x + e[i] / eyes.length), [0, 0, 0]);
  const seen = walls.map((ring) => {
    const [a, b, c] = ring.map((i) => eyes[i]), u = b.map((x, i) => x - a[i]), v = c.map((x, i) => x - b[i]), n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]], out = X.dot(n, a.map((x, i) => x - mid[i]));
    return n[1] * out < -1e-9;
  });
  for (const e of edges) if (!e.walls.some((w) => seen[w])) seg(svg, e.ends.map((i) => at[i]), `solid__edge solid__edge--back ${lit(e)}`);
  walls.forEach((ring, w) => seen[w] && poly(svg, ring.map((i) => at[i]), "solid__wall"));
  for (const e of edges) if (e.walls.some((w) => seen[w])) seg(svg, e.ends.map((i) => at[i]), `solid__edge ${lit(e)}`);
  return at;
}

/** A solid that sinks corner by corner; `hang` gives the turn. */
function sinking(box, first, kinds, controls) {
  const svg = picture(box, "-210 -215 420 430", "A solid that sinks into the water"), says = line(), sums = el('<p class="tally" aria-live="polite"></p>');
  let solid = X.solids[first](), a = 4.4, b = 0.42, k = 0, before = "";
  const turn = () => {
    let eyes = X.turned(solid.corners, a, b);
    for (let i = 0; i < 40 && !X.apart(eyes.map((e) => e[2])); i++) (a += 0.013), (b += 0.007), (eyes = X.turned(solid.corners, a, b));
    return eyes;
  };
  const top = () => Math.max(...solid.corners.map((_, i) => solid.edges.filter((e) => e.ends.includes(i)).length));
  const draw = () => {
    const eyes = turn(), h = eyes.map((e) => e[2]), n = X.arrivals(h, solid.edges), order = h.map((_, i) => i).sort((i, j) => h[i] - h[j]), now = order[k - 1], under = order.slice(0, k), all = k === order.length;
    svg.replaceChildren();
    const lit = (e) => (now !== undefined && e.ends.includes(now) && e.ends.every((i) => under.includes(i)) ? "solid__edge--lit" : "");
    const at = show(svg, solid, eyes, 118, lit), y = k ? at[now][1] : 205;
    S("rect", { x: -210, y, width: 420, height: 215 - y, class: "water__sea" }, svg);
    seg(svg, [[-210, y], [210, y]], "water__line");
    at.forEach((p, i) => {
      if (!under.includes(i)) return dot(svg, p, 5, "solid__corner");
      dot(svg, p, 15, i === now ? "water__tag water__tag--now" : "water__tag");
      text(svg, [p[0], p[1] + 7], "water__num", n[i]);
    });
    const t = X.tally(under.map((i) => n[i]), top()), words = t.join(", ");
    sums.innerHTML = boxes(t, (i) => `${i} arrive${i === 1 ? "s" : ""}`);
    says.textContent = all ? `All corners are under water. The numbers are ${words}.${before ? ` Last time they were ${before}.` : ""}` : k ? `${X.many(k, "corner")} of ${order.length} under water. Here ${n[now] === 1 ? "one edge arrives" : `${["no", "", "two", "three", "four"][n[now]]} edges arrive`}.` : `The solid has ${solid.walls.length} walls and ${order.length} corners. It hangs above the water.`;
    if (all) draw.last = words;
    next.children[0].disabled = next.children[1].disabled = all;
  };
  const again = () => ((before = draw.last ?? before), (draw.last = undefined), (k = 0), draw());
  const next = buttons([["Next corner", () => (k++, draw())], ["To the top", () => ((k = solid.corners.length), draw())]]);
  const ways = { hang: (x, y) => ((a = x), (b = y), again()), solid: (name) => ((solid = X.solids[name]()), (draw.last = undefined), (before = ""), again()) };
  box.append(side(sums, says, next, ...controls(ways)));
  if (kinds) box.querySelector(".side").append(choice(kinds, first, ways.solid));
  return { ways, draw };
}

export const pieces = {
  cheese(box) {
    const svg = picture(box, "-210 -200 420 400", "A piece of cheese"), says = line(), sums = el('<p class="tally" aria-live="polite"></p>');
    let past = [], solid, now, deep = 0.12, a = 0.5, note = "";
    const plan = () => X.knife(solid, now, deep);
    const draw = () => {
      const eyes = X.turned(solid.corners, a, 0.45), off = X.goes(solid, plan());
      svg.replaceChildren();
      const at = show(svg, solid, eyes, 112);
      // the cut itself
      const after = X.cut(solid, plan()), [u, l] = plan(), w = after.demands.findIndex(([v, m]) => Math.abs(m - l) < 1e-9 && X.dot(u, v) > 1 - 1e-9);
      if (w >= 0) poly(svg, after.walls[w].map((i) => X.turned([after.corners[i]], a, 0.45)[0]).map(([x, , z]) => [x * 112, -z * 112]), "cheese__cut");
      at.forEach((p, i) => {
        dot(svg, p, off.includes(i) ? 8 : 5, off.includes(i) ? "cheese__off" : "solid__corner");
        press(dot(svg, p, 14, "cheese__far"), `Corner ${i + 1}`, () => ((now = i), (note = ""), keep(svg, draw)));
      });
      sums.innerHTML = `<span><b>${solid.walls.length}</b>walls</span><span><b>${solid.corners.length}</b>corners</span>`;
      const fine = X.sound(after);
      says.textContent = `${note ? `${note} ` : ""}${fine ? (note ? "" : `The knife would take off ${X.many(off.length, "corner")}.`) : "The next cut would leave a piece too small to be counted exactly here. Choose another corner or another depth, or take a cut back."}`;
      act.children[0].disabled = solid.walls.length >= 24 || !fine;
      act.children[1].disabled = !past.length;
    };
    const cut = () => {
      const next = X.cut(solid, plan());
      past.push(solid);
      note = X.cutWords(solid, next);
      solid = next;
      now = 0;
      draw();
    };
    const act = buttons([["Cut", cut], ["Take back", () => ((solid = past.pop()), (now = 0), (note = ""), draw())], ["A new cube", () => fresh()]]);
    const fresh = () => ((past = []), (solid = X.cube()), (now = solid.corners.findIndex((c) => c[0] > 0 && c[1] < 0 && c[2] > 0)), (note = ""), draw());
    box.append(side(sums, says, slider("How deep", 0.04, 0.8, 0.01, deep, (v) => ((deep = v), (note = ""), draw())), slider("Turn", 0, 6.28, 0.01, a, (v) => ((a = v), draw())), act));
    fresh();
  },

  water(box) {
    let x = 4.4, y = 0.42;
    const { draw } = sinking(box, "cut", [["cut", "Cut cube"], ["prism", "Prism"], ["odd", "Four cuts"]], ({ hang }) => [slider("Turn", 0, 6.28, 0.01, x, (v) => hang((x = v), y)), slider("Tilt", -1.5, 3.1, 0.01, y, (v) => hang(x, (y = v)))]);
    draw();
  },

  tip(box) {
    const { ways, draw } = sinking(box, "pyramid", null, ({ hang }) => [choice([[0.12, "Tip up"], [Math.PI - 0.12, "Tip down"]], 0.12, (v) => hang(0.4, v))]);
    ways.hang(0.4, 0.12);
    draw();
  },

  yards(box) {
    const svg = picture(box, "0 0 640 330", "Two yards, Ada in one and Ben in the other"), says = line(), sums = el('<p class="tally tally--five" aria-live="polite"></p>');
    let a = 3, b = 3, k = 0, Y;
    const names = ["No edge arrives", "One edge arrives", "Two edges arrive", "Three edges arrive", "All four edges arrive"];
    const draw = () => {
      svg.replaceChildren();
      const now = Y.pairs[k - 1], yard = (P, x, who, at, down) => {
        const on = P.map(([u, v]) => [x + u * 125, 150 - v * 125]);
        poly(svg, on, "yards__yard");
        if (now) for (const j of down) seg(svg, [on[at], on[j]], "yards__lit");
        on.forEach((p) => dot(svg, p, 5, "solid__corner"));
        if (now) dot(svg, on[at], 13, "yards__who");
        text(svg, [x, 318], "yards__name", who);
      };
      yard(Y.A, 160, "Ada", now?.i, now?.ada), yard(Y.B, 480, "Ben", now?.j, now?.ben);
      sums.innerHTML = boxes(X.tally(Y.pairs.slice(0, k).map((p) => p.n), 4), (i) => `${i} arrive${i === 1 ? "s" : ""}`);
      const all = k === Y.pairs.length;
      says.textContent = `${a} + ${b} = ${a + b} walls and ${a} · ${b} = ${a * b} corners. ${all ? "All are under water." : now ? `${names[now.n]} at this one: ${now.ada.length} from Ada, ${now.ben.length} from Ben.` : "Let them sink."}`;
      next.children[0].disabled = next.children[1].disabled = all;
    };
    const load = () => ((Y = X.yards(a, b)), (k = 0), draw());
    const next = buttons([["Next corner", () => (k++, draw())], ["To the top", () => ((k = Y.pairs.length), draw())], ["Begin again", load]]);
    box.append(side(sums, says, next, slider("Ada's walls", 3, 7, 1, a, (v) => ((a = v), load())), slider("Ben's walls", 3, 7, 1, b, (v) => ((b = v), load()))));
    load();
  },

  curve(box) {
    const n = 7, svg = picture(box, "0 0 720 330", "A curve with zeros at chosen points"), says = line(), list = el('<p class="curve__list" aria-live="polite"></p>');
    let on = [], got = new Set();
    const x = (t) => 40 + (t - 0.4) * 97, Y = 165;
    const draw = () => {
      svg.replaceChildren();
      S("rect", { x: 0, y: Y, width: 720, height: Y, class: "curve__under" }, svg);
      seg(svg, [[0, Y], [720, Y]], "curve__axis");
      const full = on.length === 4, sign = full ? X.side(on, n) : 0, s = sign || 1;
      if (full) {
        const top = Math.max(...Array.from({ length: n }, (_, i) => Math.abs(X.product(on, i + 1)))), f = (t) => (s * X.product(on, t)) / top;
        // a root keeps small values visible and the sign and the zeros as they are
        const h = (t) => Y - Math.sign(f(t)) * Math.min(2, Math.sqrt(Math.abs(f(t)))) * 125, pts = Array.from({ length: 721 }, (_, i) => 0.4 + (7.2 * i) / 720).map((t) => [x(t), h(t)]);
        S("path", { d: `M${pts.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L")}`, class: "curve__line" }, svg);
        for (let t = 1; t <= n; t++) if (!on.includes(t)) seg(svg, [[x(t), Y], [x(t), h(t)]], "curve__value"), dot(svg, [x(t), h(t)], 7, f(t) < 0 ? "curve__bad" : "curve__good");
      }
      for (let t = 1; t <= n; t++) {
        const g = S("g", {}, svg);
        dot(g, [x(t), Y], 32, "curve__far"), dot(g, [x(t), Y], 15, on.includes(t) ? "curve__spot curve__spot--on" : "curve__spot");
        text(g, [x(t), Y + 6], on.includes(t) ? "curve__num curve__num--on" : "curve__num", t);
        press(g, `Point ${t}`, () => {
          on = on.includes(t) ? on.filter((u) => u !== t) : on.length < 4 ? [...on, t].sort() : on;
          keep(svg, draw);
        });
      }
      const name = on.join(" ");
      if (sign) got.add(name);
      says.textContent = !full ? `${X.many(4 - on.length, "more zero")} to choose.` : sign ? "At the other three points the curve is above the axis. This is a corner." : "The curve is above the axis at some points and below it at others. This is no corner.";
      list.textContent = got.size ? `${got.size} found: ${[...got].sort().map((g) => g.replaceAll(" ", "\u202f")).join(", ")}` : "None found yet.";
    };
    box.append(side(says, buttons([["Clear the points", () => ((on = []), draw())]]), list, el('<p class="quiet">The zeros and the signs are right. The heights are not: they are drawn as square roots, so that small ones can be seen, and every curve is stretched to fill the picture.</p>')));
    draw();
  },

  shops(box) {
    const W = 640, H = 400, svg = picture(box, `0 0 ${W} ${H}`, "Bakeries and the borders between them"), says = line();
    const all = [[150, 110], [500, 90], [520, 300], [170, 310], [330, 205], [60, 210]], map = S("g", {}, svg), grips = S("g", {}, svg);
    let n = 5, shops;
    const draw = () => {
      map.replaceChildren();
      const list = X.borders(shops), parts = list.map((b) => X.inBox(b, W, H));
      for (const p of parts) if (p) seg(map, p, "shops__border");
      grips.childNodes.forEach((g) => g.draw());
      says.textContent = X.borderWords(list, shops.length, parts.filter((p) => !p).length);
    };
    const load = (k) => {
      n = k;
      shops = all.slice(0, n).map((p) => [...p]);
      grips.replaceChildren();
      shops.forEach((_, i) => grips.append(grip(svg, { label: () => `Bakery ${i + 1}`, cls: "shops__shop", step: 12, at: () => shops[i], to: ([x, y]) => {
        const p = [Math.min(W - 14, Math.max(14, x)), Math.min(H - 14, Math.max(14, y))];
        if (shops.every((q, k) => k === i || Math.hypot(p[0] - q[0], p[1] - q[1]) > 10)) (shops[i] = p), draw();
      } })));
      draw();
    };
    box.append(side(says, choice([[4, "Four bakeries"], [5, "Five"], [6, "Six"]], n, load), el('<p class="quiet">Two bakeries cannot stand on one spot. A border is counted if it is longer than a hundredth of a unit, where the picture is 640 units wide. A shorter one could not be seen.</p>')));
    load(n);
  },

  ball(box) {
    const ts = [-0.9, -0.54, -0.18, 0.18, 0.54, 0.9], pts = ts.map(X.point), svg = picture(box, "-300 -210 600 420", "Six points on a curve in space, and a ball through two of them"), says = line();
    let two = [1, 3], a = 0.3;
    const draw = () => {
      svg.replaceChildren();
      const { c, r } = X.smallBall(pts, ...two), mid = [0, 0.3, 0], K = 125, see = (p) => { const [x, , z] = X.turned([p.map((v, i) => v - mid[i])], a, 0.35)[0]; return [x * K, -z * K]; };
      dot(svg, see(c), r * K, "ball__ball");
      S("path", { d: `M${Array.from({ length: 101 }, (_, i) => see(X.point(-1.05 + 0.021 * i)).map((v) => v.toFixed(1)).join(" ")).join("L")}`, class: "ball__curve" }, svg);
      for (const i of two) seg(svg, [see(c), see(pts[i])], "ball__ray");
      dot(svg, see(c), 5, "ball__mid");
      pts.forEach((p, i) => {
        const g = S("g", {}, svg), q = see(p);
        dot(g, q, 19, "ball__far"), dot(g, q, 13, two.includes(i) ? "ball__dot ball__dot--on" : "ball__dot");
        text(g, [q[0], q[1] + 5], two.includes(i) ? "ball__num ball__num--on" : "ball__num", i + 1);
        press(g, `Point ${i + 1}`, () => { if (!two.includes(i)) two = [two[1], i]; keep(svg, draw); });
      });
      const d = pts.map((p) => Math.hypot(...p.map((v, i) => v - c[i]))), rest = d.map((v, i) => [v, i]).filter(([, i]) => !two.includes(i)).sort((p, q) => p[0] - q[0])[0], [i, j] = [...two].sort();
      says.textContent = `The points ${i + 1} and ${j + 1} are ${r.toFixed(3)} away from the centre. The nearest of the others is point ${rest[1] + 1}, and it is ${rest[0].toFixed(3)} away.`;
    };
    box.append(side(says, slider("Turn", -0.2, 0.7, 0.01, a, (v) => ((a = v), draw()))));
    draw();
  },

  climb(box) {
    const svg = picture(box, "-245 -215 490 400", "A squeezed cube"), says = line();
    const K = 330, at = ([x, y, z]) => [(x - 0.5) * 300 + (y - 0.5) * 130, 170 - z * K], corners = Array.from({ length: 8 }, (_, m) => [m & 1, (m >> 1) & 1, (m >> 2) & 1]), place = corners.map((b) => at(X.squeezed(b))), high = corners.map((b) => X.squeezed(b)[2]);
    const pairs = X.net;
    let way;
    const draw = () => {
      svg.replaceChildren();
      const now = way.at(-1), up = (i) => high[i] > high[now] && pairs.some(([a, b]) => (a === now && b === i) || (b === now && a === i));
      for (const [a, b] of pairs) seg(svg, [place[a], place[b]], "climb__edge");
      way.forEach((v, i) => i && (seg(svg, [place[way[i - 1]], place[v]], "climb__way"), head(svg, place[way[i - 1]], place[v], "climb__tip", 0.55, 13)));
      place.forEach((p, i) => {
        const g = S("g", {}, svg);
        dot(g, p, 24, "climb__far"), dot(g, p, i === now ? 14 : 9, i === now ? "climb__dot climb__dot--now" : way.includes(i) ? "climb__dot climb__dot--been" : up(i) ? "climb__dot climb__dot--up" : "climb__dot");
        press(g, `Corner ${i + 1}`, () => (up(i) ? (way.push(i), (note = "")) : i !== now && (note = high[i] < high[now] ? "That corner is lower. " : "No edge leads there from here. "), keep(svg, draw)));
      });
      const end = high[now] === Math.max(...high);
      says.textContent = `${note}${X.many(way.length, "corner")} visited in ${X.many(way.length - 1, "step")}. ${end ? (way.length === 8 ? "You are at the top, and have been everywhere." : "You are at the top.") : "Rings show where an edge goes up."}`;
      note = "";
    };
    let note = "";
    const start = () => ((way = [0]), draw());
    box.append(side(says, buttons([["One step back", () => (way.length > 1 && way.pop(), draw())], ["Begin again", start]])));
    start();
  },

  net(box) {
    const svg = picture(box, "-220 -220 440 440", "The net of a cube with an arrow on each edge"), says = line();
    const place = Array.from({ length: 8 }, (_, m) => { const r = m & 4 ? 190 : 82; return [(m & 1 ? 1 : -1) * r, (m & 2 ? 1 : -1) * r]; });
    let up;
    const draw = () => {
      svg.replaceChildren();
      const n = X.arrive(up);
      X.net.forEach(([a, b], i) => {
        const [p, q] = up[i] ? [place[a], place[b]] : [place[b], place[a]], g = S("g", { class: "net__edge" }, svg);
        wide(g, [p, q], 34, "net__wide"), seg(g, [p, q], "net__line"), head(g, p, q, "net__tip", 0.55, 15);
        press(g, `Edge ${i + 1}`, () => ((up[i] = !up[i]), keep(svg, draw)));
      });
      place.forEach((p, i) => (dot(svg, p, 23, "net__dot"), text(svg, [p[0], p[1] + 8], "net__num", 2 ** n[i])));
      says.textContent = X.netWords(up);
    };
    const start = () => ((up = [...X.firstArrows]), draw());
    box.append(side(says, el('<p class="quiet">At each corner stands 1 if no arrow arrives, 2 if one does, 4 for two, and 8 for three.</p>'), buttons([["Begin again", start]])));
    start();
  },
};
