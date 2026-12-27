// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const GOLD = "#ffb000", INK = "#0f1720", YOU = "#00699e", RED = "#b32d17", GREEN = "#2d7a3e";
const KIND = [YOU, RED, GREEN, INK];
const canvas = (w, h, label) => {
  const cv = el(`<canvas width="${w}" height="${h}" role="img" aria-label="${label}"></canvas>`);
  return [cv, cv.getContext("2d")];
};
const pick = (label, list, first, act) => {
  const p = el(`<label class="pick"><span>${label}</span><select>${list.map(([v, t]) => `<option value="${v}"${v === first ? " selected" : ""}>${t}</option>`).join("")}</select></label>`);
  p.querySelector("select").addEventListener("change", (e) => act(e.target.value));
  return p;
};
const row = (...nodes) => {
  const r = el('<div class="set"></div>');
  r.append(...nodes);
  return r;
};
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const deg = (x) => (x * Math.PI) / 180;
const parts = [2, 3, 4, 5, 6, 7, 8].map((n) => [n, ["a half", "a third", "a quarter", "a fifth", "a sixth", "a seventh", "an eighth"][n - 2]]);
const dots = (poly) => poly.map((p) => p.join()).join(" ");
/** Lets one drag a ball: `act(dx, dy)` in parts of its radius. */
const drag = (node, act) => {
  let from = null;
  node.style.touchAction = "pan-y";
  node.addEventListener("pointerdown", (e) => ((from = [e.clientX, e.clientY]), node.setPointerCapture?.(e.pointerId)));
  node.addEventListener("pointermove", (e) => {
    if (!from) return;
    const r = node.getBoundingClientRect().width / 2;
    act((e.clientX - from[0]) / r, (e.clientY - from[1]) / r);
    from = [e.clientX, e.clientY];
  });
  for (const t of ["pointerup", "pointercancel"]) node.addEventListener(t, () => (from = null));
};
/** A view of the ball: x to the right, y up, z towards the reader. */
const spin = (view, dx, dy) => {
  let v = view;
  if (dx) v = X.follow(v, X.name([0, 1, 0], dx / 2));
  if (dy) v = X.follow(v, X.name([1, 0, 0], dy / 2));
  return v;
};

export const pieces = {
  pins(box) {
    let m = 3, n = 3, run, now, round;
    const [cv, c] = canvas(1200, 800, "The places of a dot on the board"), says = line();
    const scale = 88, at = ([x, y]) => [600 + (x - 0.5) * scale, 400 - y * scale];
    const draw = () => {
      c.fillStyle = "#fff";
      c.fillRect(0, 0, 1200, 800);
      const places = now.all.map((g) => X.move(g, now.N, [0.31, 0.17])), seen = places.map(at).filter(([x, y]) => x > -9 && x < 1209 && y > -9 && y < 809);
      c.fillStyle = YOU;
      for (const [x, y] of seen) c.beginPath(), c.arc(x, y, seen.length > 1500 ? 3.2 : 6.5, 0, 7), c.fill();
      for (const p of [[0, 0], [1, 0]]) {
        const [x, y] = at(p);
        c.beginPath(), c.arc(x, y, 13, 0, 7), (c.fillStyle = "#fff"), c.fill(), (c.lineWidth = 6), (c.strokeStyle = INK), c.stroke();
      }
      const near = places.length > 1 ? X.closest(places) : 1;
      says.textContent = round === 0 ? "The dot has not moved yet." : now.end && !now.dust ? `After ${round} rounds there is no new place in the picture.` : `${many(round, "round", "rounds")}: ${many(now.all.length, "place", "places")}${near < 0.3 ? `, the nearest two at ${near.toFixed(3)} of the distance of the pins` : ""}.${now.dust ? " It does not end." : ""}`;
      more.children[0].disabled = more.children[1].disabled = now.end;
    };
    const go = (k) => {
      while (k-- && !now.end) (now = run.next().value), round++;
      draw();
    };
    const more = buttons([["One round", () => go(1)], ["Go on", () => go(99)], ["Begin again", () => load()]]);
    const load = () => ((run = X.pins(m, n)), (now = run.next().value), (round = 0), draw());
    box.append(row(pick("Left pin", parts, m, (v) => ((m = +v), load())), pick("Right pin", parts, n, (v) => ((n = +v), load()))), cv, says, more);
    load();
    go(1);
  },

  mirrors(box) {
    let a = 20, t = 40;
    const svg = picture(box, "-300 -215 600 430", "A flag, reflected in one mirror and then in another"), says = line();
    const flag = [[120, 0], [120, -52], [156, -40], [125, -27], [125, 0]].map(([x, y]) => X.reflect([x, y], 0, [0, 0])).map(([x, y]) => [x * Math.cos(-0.5) - y * Math.sin(-0.5), x * Math.sin(-0.5) + y * Math.cos(-0.5)]);
    const show = (p) => dots(p.map(([x, y]) => [x.toFixed(1), (-y).toFixed(1)]));
    const draw = () => {
      svg.replaceChildren();
      const one = flag.map((p) => X.reflect(p, deg(a))), two = one.map((p) => X.reflect(p, deg(a + t)));
      [a, a + t].forEach((d, i) => {
        const x = 290 * Math.cos(deg(d)), y = 290 * Math.sin(deg(d));
        S("line", { x1: -x, y1: y, x2: x, y2: -y, class: `glass glass--${i}` }, svg);
        // the names stand at opposite ends, outside the circle in which the flags move
        const s = (Math.sin(deg(d)) < 0 ? -1 : 1) * (i ? -1 : 1), l = s * Math.min(215 / Math.abs(Math.cos(deg(d)) || 1e-9), 190 / Math.abs(Math.sin(deg(d)) || 1e-9));
        S("text", { x: l * Math.cos(deg(d)) + 12, y: -l * Math.sin(deg(d)) - 8, class: "small" }, svg).textContent = i ? "second" : "first";
      });
      S("polygon", { points: show(flag), class: "flag" }, svg);
      S("polygon", { points: show(one), class: "flag flag--mid" }, svg);
      S("polygon", { points: show(two), class: "flag flag--end" }, svg);
      S("circle", { r: 7, class: "ink" }, svg);
      says.textContent = `The angle between the mirrors is ${t}°. From the black flag to the blue one it is ${2 * t}°.`;
    };
    box.append(says, slider("Turn both", 0, 180, 1, a, (v) => ((a = v), draw())), slider("Angle between", 0, 90, 1, t, (v) => ((t = v), draw())));
    draw();
  },

  star(box) {
    let m = 5, v, k;
    const svg = picture(box, "-250 -215 500 430", "Equal arrows from one point"), says = line();
    const arrow = ([x, y], cls, [p, q] = [0, 0]) => {
      const l = Math.hypot(x, y), u = [x / l, y / l], w = Math.min(16, l * 0.35), e = [p + x, q + y];
      S("line", { x1: p, y1: -q, x2: e[0] - u[0] * w * 0.8, y2: -(e[1] - u[1] * w * 0.8), class: cls }, svg);
      S("polygon", { points: dots([e, [e[0] - w * u[0] - 0.45 * w * u[1], e[1] - w * u[1] + 0.45 * w * u[0]], [e[0] - w * u[0] + 0.45 * w * u[1], e[1] - w * u[1] - 0.45 * w * u[0]]].map(([a, b]) => [a, -b])), class: `${cls} tip` }, svg);
    };
    const spun = (j) => [v[0] * Math.cos((2 * Math.PI * j) / m) - v[1] * Math.sin((2 * Math.PI * j) / m), v[0] * Math.sin((2 * Math.PI * j) / m) + v[1] * Math.cos((2 * Math.PI * j) / m)];
    const draw = () => {
      svg.replaceChildren();
      const s = X.shorter(v, m);
      for (let j = 0; j < m; j++) arrow(spun(j), "arrow");
      if (s) {
        if (m === 5) arrow(spun(2), "arrow arrow--thin", v);
        arrow(s, "arrow arrow--new", m > 6 ? v : [0, 0]);
      }
      S("circle", { r: 5, class: "ink" }, svg);
      const now = Math.hypot(...v) / 200;
      says.innerHTML = s
        ? inline(`${m === 5 ? "The sum of an arrow and the one after the next" : "The way from one tip to the next"} is a shift too, and it has $${(Math.hypot(...s) / Math.hypot(...v)).toFixed(3)}$ of the length.${k ? ` After ${many(k, "step", "steps")} the arrows have $${now.toFixed(3)}$ of their first length.` : ""}`)
        : m === 6 ? "The way from one tip to the next is exactly as long as the arrows. Nothing is shorter." : "Add them and subtract them as you like. No sum is shorter, except zero.";
      again.children[0].disabled = !s || now < 0.02;
    };
    const again = buttons([["Take the new arrow", () => ((v = X.shorter(v, m)), k++, draw())], ["Begin again", () => load()]]);
    const load = () => ((v = [200, 0]), (k = 0), draw());
    box.append(says, choice([3, 4, 5, 6, 7, 8].map((x) => [x, `${x}`]), m, (x) => ((m = x), load())), again);
    load();
  },

  poles(box) {
    let id = "cube", view, kinds, all, on;
    const names = { cube: "Cube", brick: "Brick", pyramid: "Pyramid", prism: "Prism", tetrahedron: "Tetrahedron" };
    const svg = picture(box, "-115 -115 230 230", "A solid in a ball, with the poles of its turns"), says = line();
    svg.removeAttribute("role");
    const see = (p) => X.turn(view, p);
    const flat = ([x, y]) => [x * 100, -y * 100];
    const draw = () => {
      svg.replaceChildren();
      S("circle", { r: 100, class: "ball" }, svg);
      const { at, faces } = X.solids[id], P = at.map(see);
      const back = group(svg), body = group(svg), front = group(svg);
      for (const f of faces) {
        const [a, b, c] = f.map((i) => P[i]), n = X.cross(b.map((x, i) => x - a[i]), c.map((x, i) => x - a[i]));
        if (n[2] <= 0) continue;
        S("polygon", { points: dots(f.map((i) => flat(P[i]))), class: "face", style: `fill:color-mix(in srgb,${YOU} ${Math.round(38 - 26 * X.unit(n)[2])}%,#fff)` }, body);
      }
      kinds.forEach(({ order, points }, i) =>
        points.forEach((p, j) => {
          const q = see(p), [x, y] = flat(q), g = group(q[2] > 0 ? front : back, { class: `pole${q[2] > 0 ? "" : " pole--far"}` });
          if (on === i && q[2] > 0) S("circle", { cx: x, cy: y, r: 10.5, class: "halo" }, g);
          S("circle", { cx: x, cy: y, r: q[2] > 0 ? 7 : 3.5, fill: KIND[i] }, g);
          if (q[2] > 0) press(g, `A pole of order ${order}`, () => ((on = i), draw()));
        }),
      );
      const k = kinds[on];
      says.textContent = k ? `This pole is left alone by ${k.order} of the ${all.length} motions, with “nothing” counted. Its order is ${k.order}.` : `${all.length} motions, with “nothing” counted. Turn the ball, and press a pole.`;
    };
    const load = (x) => ((id = x), (all = X.closure(X.groups[x]).all), (kinds = X.poles(all)), (view = X.follow(X.name([1, 0, 0], -0.62), X.name([0, 1, 0], 0.24))), (on = -1), draw());
    drag(svg, (dx, dy) => ((view = spin(view, dx, dy)), draw()));
    const side = el("<div></div>");
    side.append(choice(Object.entries(names), id, load), says, slider("Turn", -180, 180, 2, 0, (() => {
      let was = 0;
      return (v) => ((view = spin(view, deg(v - was), 0)), (was = v), draw());
    })()), slider("Tilt", -180, 180, 2, 0, (() => {
      let was = 0;
      return (v) => ((view = spin(view, 0, deg(v - was))), (was = v), draw());
    })()));
    box.append(side);
    load(id);
  },

  hunt(box) {
    let p = 3, q = 3, d = 60;
    const [cv, c] = canvas(800, 800, "The places of a dot on a ball with two pins"), says = line();
    const list = [[3, 3], [4, 4], [5, 5], [2, 3], [2, 5], [3, 5]], word = { 2: "half", 3: "third", 4: "quarter", 5: "fifth" };
    const spot = X.unit([0.35, 0.5, 0.79]);
    const draw = () => {
      const hit = X.quiet(p, q).find((x) => Math.abs(x - d) < 0.75), at = hit ?? d, pins = X.twoPins(p, q, deg(at)), { all, tidy } = X.closure(pins, 1800);
      const r = 385, xy = ([x, y]) => [400 + r * x, 400 - r * y];
      c.fillStyle = "#fff";
      c.fillRect(0, 0, 800, 800);
      c.beginPath(), c.arc(400, 400, r, 0, 7), (c.fillStyle = "#e9f1f5"), c.fill();
      const places = all.map((g) => X.turn(g, spot)).sort((a, b) => a[2] - b[2]);
      for (const v of places) {
        const [x, y] = xy(v);
        c.beginPath(), c.arc(x, y, (tidy ? 13 : 4.4) * (v[2] > 0 ? 1 : 0.6), 0, 7), (c.fillStyle = v[2] > 0 ? (tidy ? "#c78500" : YOU) : "#b9cdd7"), c.fill();
      }
      pins.forEach((g) => {
        const [x, y] = xy(X.unit(g.slice(1)));
        c.beginPath(), c.arc(x, y, 15, 0, 7), (c.fillStyle = "#fff"), c.fill(), (c.lineWidth = 7), (c.strokeStyle = INK), c.stroke();
      });
      says.textContent = tidy ? `${at.toFixed(1)}°. Quiet. The two pins make ${all.length} motions, and no more.` : `${at.toFixed(1)}°. After ${all.length} motions there is still no end.`;
    };
    const far = slider("Distance", 5, 175, 0.5, d, (v) => ((d = v), draw()));
    const pull = far.querySelector("input");
    const step = (s) => () => ((d = Math.min(175, Math.max(5, d + s))), (pull.value = d), draw());
    const side = el("<div></div>");
    side.append(choice(list.map((x) => [x, `${word[x[0]]}, ${word[x[1]]}`]), list[0], (x) => (([p, q] = x), draw())), far, buttons([["1° nearer", step(-1)], ["1° farther", step(1)]]), says);
    box.append(cv, side);
    draw();
  },

  rings(box) {
    let h = 0.75, view = X.follow(X.name([1, 0, 0], -Math.PI / 4 + 0.16), X.name([0, 1, 0], 0));
    const svg = picture(box, "-115 -115 230 230", "Twelve points on a ball"), says = line();
    // the points are given with the top at (0, 0, 1); the first turn stands it upright
    const angle = (x) => (Math.acos(Math.max(-1, Math.min(1, x))) * 180) / Math.PI;
    const magic = 1 / Math.sqrt(5);
    const draw = () => {
      const at = Math.abs(h - magic) < 0.011 ? magic : h, P = X.twelve(at), Q = P.map((p) => X.turn(view, p));
      svg.replaceChildren();
      S("circle", { r: 100, class: "ball" }, svg);
      const lines = [];
      const tie = (i, j, kind) => lines.push([i, j, kind]);
      for (let k = 0; k < 5; k++) {
        const a = 1 + k, b = 1 + ((k + 1) % 5);
        tie(0, a, 0), tie(6, a + 6, 0), tie(a, b, 1), tie(a + 6, b + 6, 1);
        for (let j = 0; j < 5; j++) if (Math.abs(X.dot(P[a], P[7 + j]) - Math.max(...[0, 1, 2, 3, 4].map((t) => X.dot(P[a], P[7 + t])))) < 1e-9) tie(a, 7 + j, 2);
      }
      const mid = (l) => Q[l[0]][2] + Q[l[1]][2];
      lines.sort((a, b) => mid(a) - mid(b)).forEach((l) => {
        const [a, b] = [Q[l[0]], Q[l[1]]];
        S("line", { x1: 100 * a[0], y1: -100 * a[1], x2: 100 * b[0], y2: -100 * b[1], class: `rod rod--${at === magic ? "all" : l[2]}${mid(l) < -0.02 ? " rod--far" : ""}` }, svg);
      });
      Q.map((v, i) => [v, i]).sort((a, b) => a[0][2] - b[0][2]).forEach(([v, i]) => S("circle", { cx: 100 * v[0], cy: -100 * v[1], r: v[2] > 0 ? 6 : 3.6, class: i % 6 ? "bead" : "bead bead--top" }, svg));
      const s = (1 - at * at), one = angle(at), two = angle(at * at + s * Math.cos(deg(72))), three = angle(Math.max(...[0, 1, 2, 3, 4].map((t) => X.dot(P[1], P[7 + t]))));
      says.innerHTML = at === magic ? `Height ${at.toFixed(3)}. Every one of the twelve sees five others at the distance ${one.toFixed(1)}°. All see the same.` : `Height ${at.toFixed(3)}. The top sees the five of its ring at <b class="r0">${one.toFixed(1)}°</b>. A point of the ring sees its neighbours in the ring at <b class="r1">${two.toFixed(1)}°</b>, and two of the lower ring at <b class="r2">${three.toFixed(1)}°</b>.`;
    };
    drag(svg, (dx, dy) => ((view = spin(view, dx, dy)), draw()));
    const side = el("<div></div>");
    side.append(el("<figcaption>Move the upper ring. The lower one follows. All twelve should see the same.</figcaption>"), slider("Height", 0.02, 0.96, 0.01, h, (v) => ((h = v), draw())), says);
    box.append(side);
    draw();
  },

  bag(box) {
    let id = "4, 4, 2", fold = 0;
    const left = picture(box, "-250 -250 500 500", "A pattern with one piece of paper marked"), right = picture(box, "-250 -250 500 500", "The same piece, being folded");
    const says = line();
    const flagIn = (at) => {
      const m = at.reduce((s, p) => [s[0] + p[0] / at.length, s[1] + p[1] / at.length], [0, 0]), k = 0.09;
      return [[-1, -1.2], [-1, 1.6], [1.5, 1], [-0.4, 0.3], [-0.4, -1.2]].map(([x, y]) => [m[0] + k * x, m[1] + k * y]);
    };
    const draw = () => {
      const b = X.bags[id], n = b.at.length, big = n === 4 ? 105 : 125, flip = b.at.map(([x, y]) => [x, -y]), flag = flagIn(b.at);
      const xy = ([x, y]) => [((x - 0.5) * big).toFixed(1), (-y * big).toFixed(1)];
      left.replaceChildren();
      const paper = group(left), marks = group(left), spots = group(left), all = X.tiles(b, 4.2);
      for (const g of all) {
        const own = Math.hypot(g[0] - 1, g[1], g[4], g[5]) < 1e-6 ? " own" : "", P = (l) => dots(l.map((p) => xy(X.put(g, p))));
        S("polygon", { points: P(b.at), class: `sheet${own}` }, paper);
        S("polygon", { points: P(flip), class: `sheet sheet--b${own}` }, paper);
        S("polygon", { points: P(flag), class: "ink" }, marks);
        b.at.forEach((p, i) => {
          const [x, y] = xy(X.put(g, p));
          S("circle", { cx: x, cy: y, r: 7, fill: KIND[i] }, spots);
        });
      }
      // the piece, seen a little from the side, folded along the line PQ
      right.replaceChildren();
      const f = (fold / 100) * Math.PI, u = 250, low = { "4, 4, 2": 0, "2, 2, 2, 2": 20 }[id] ?? 40, see = ([x, y, z]) => { const X0 = x - 0.5, Y0 = y, c = Math.cos(0.5), s = Math.sin(0.5); return [u * (X0 + 0.18 * z), -u * (Y0 * c + z * s) + low, z * c - Y0 * s]; };
      const front = b.at.map(([x, y]) => [x, y, 0]), other = b.at.map(([x, y]) => [x, -y * Math.cos(f), y * Math.sin(f)]);
      const P = (l) => dots(l.map((p) => see(p).slice(0, 2).map((t) => t.toFixed(1))));
      const under = [front, "sheet own", true], over = [other, "sheet sheet--b own", false];
      for (const [l, cls, mark] of fold > 99 ? [over, under] : fold > 50 ? [under, over] : [under, over]) {
        S("polygon", { points: P(l), class: cls }, right);
        if (mark) S("polygon", { points: P(flag.map(([x, y]) => [x, y, 0])), class: "ink" }, right);
      }
      for (const l of [front, other]) l.forEach((p, i) => {
        const [x, y] = see(p);
        S("circle", { cx: x, cy: y, r: 13, fill: KIND[i] }, right);
        S("text", { x, y: y + 6, class: "order" }, right).textContent = b.order[i];
      });
      const sum = b.order.map((m) => `\\frac{${m - 1}}{${m}}`).join("+");
      says.innerHTML = inline(fold > 99 ? `Closed. ${n === 4 ? "Four" : "Three"} corners, and $${sum} = 2$.` : "Corners of one colour are places of one kind. Fold the piece until they lie on one another.");
    };
    const f = slider("Fold", 0, 100, 1, 0, (v) => ((fold = v), draw()));
    const top = choice(Object.keys(X.bags).map((k) => [k, k]), id, (k) => ((id = k), draw()));
    box.prepend(top);
    box.append(f, says);
    draw();
  },

  shop(box) {
    const none = () => ({ c: [], b: [], o: 0, x: 0, h: 0 });
    let has = none(), found = new Set(), last = null;
    const goods = [["Centre", "c", [2, 3, 4, 5, 6]], ["Corner", "b", [2, 3, 4, 5, 6]]];
    const svg = picture(box, "-200 -200 400 400", "A pattern with this bill"), side = el("<div></div>"), stock = el('<div class="stock"></div>'), basket = el('<div class="basket"></div>'), says = line(), shelf = el('<div class="shelf"></div>');
    const comma = [[0.08, 0.05], [0.2, 0.09], [0.36, 0.05], [0.3, 0.15], [0.19, 0.17], [0.12, 0.27]];
    const paint = (to, p, k, reach) => {
      to.replaceChildren();
      const tiny = X.cosets(p).length, s = tiny > 6 ? 0.62 : tiny > 3 ? 0.85 : 1.1;
      // the motif is put where no mirror and no centre comes near it
      const off = spot(p, s), half = 210 / k;
      const shape = comma.map(([x, y]) => [x * s + off[0], y * s + off[1]]);
      for (const g of X.around(p, reach)) {
        const [x, y] = X.put(g, off);
        if (Math.abs(x) > half + 0.5 || Math.abs(y) > half + 0.5) continue;
        const over = g[0] * g[3] - g[1] * g[2] < 0;
        S("polygon", { points: dots(shape.map((q) => X.put(g, q)).map(([x, y]) => [(x * k).toFixed(1), (-y * k).toFixed(1)])), class: over ? "comma comma--b" : "comma" }, to);
      }
    };
    const spots = new Map();
    /** Look for a place in the cell where the motif is far from its nearest copy. */
    const spot = (p, s) => {
      if (spots.has(p)) return spots.get(p);
      const all = X.around(p, 4.5), mid = [0.2 * s, 0.13 * s];
      let best = -1, at = [0, 0];
      for (let i = 0; i < 14; i++) for (let j = 0; j < 14; j++) {
        const q = [(i / 14) * p.net[0][0] + (j / 14) * p.net[1][0], (i / 14) * p.net[0][1] + (j / 14) * p.net[1][1]], m = [q[0] + mid[0], q[1] + mid[1]];
        let d = 9;
        for (const g of all) if (Math.abs(g[0] - 1) + Math.abs(g[3] - 1) + Math.abs(g[4]) + Math.abs(g[5]) > 1e-6) for (const c of [comma[0], comma[2], comma[5]]) {
          const a = X.put(g, [c[0] * s + q[0], c[1] * s + q[1]]);
          for (const e of comma) d = Math.min(d, Math.hypot(a[0] - e[0] * s - q[0], a[1] - e[1] * s - q[1]));
          d = Math.min(d, Math.hypot(X.put(g, m)[0] - m[0], X.put(g, m)[1] - m[1]) * 0.8);
        }
        if (d > best + 1e-9) (best = d), (at = q);
      }
      spots.set(p, at);
      return at;
    };
    const text = (x) => {
      const f = (n, d) => (n % d ? `${n < d ? "" : `${Math.floor(n / d)}\\,`}\\tfrac{${(n % d) / gcd(n % d, d)}}{${d / gcd(n % d, d)}}` : `${n / d}`);
      return `$${f(Math.round(x), 120)}$`;
    };
    const gcd = (a, b) => (b ? gcd(b, a % b) : a);
    const words = (o) => [...o.c.map((m) => `centre ${m}`), ...Array(o.o).fill("border"), ...o.b.map((m) => `corner ${m}`), ...Array(o.x).fill("twist"), ...Array(o.h).fill("handle")];
    const add = (o, k, m) => ({ ...o, [k]: m ? [...o[k], m].sort() : o[k] + 1 });
    const draw = () => {
      const paid = X.cost(has);
      stock.replaceChildren();
      const offer = (label, k, m) => {
        const next = add(has, k, m), price = X.cost(next) - paid, b = el(`<button type="button">${inline(`${label} · ${text(price)}`)}</button>`);
        b.disabled = X.cost(next) > 240.001 || (k === "b" && !has.o);
        b.addEventListener("click", () => ((has = next), draw()));
        return b;
      };
      for (const [name, k, list] of goods) {
        const r = el(`<div class="set"><span>${name}</span></div>`);
        r.append(...list.map((m) => offer(`${m}`, k, m)));
        stock.append(r);
      }
      const r = el('<div class="set"><span>Shape</span></div>');
      r.append(offer("Border", "o"), offer("Twist", "x"), offer("Handle", "h"));
      stock.append(r);
      basket.replaceChildren(...words(has).map((t) => {
        const [k, m] = t.split(" "), b = el(`<button type="button" class="chip" aria-label="Give back: ${t}">${t} ×</button>`);
        b.addEventListener("click", () => {
          const key = { centre: "c", corner: "b", border: "o", twist: "x", handle: "h" }[k];
          has = m ? { ...has, [key]: has[key].filter((_, i) => i !== has[key].indexOf(+m)) } : { ...has, [key]: has[key] - 1 };
          if (!has.o) has.b = [];
          draw();
        });
        return b;
      }));
      const hit = X.seventeen.find((p) => X.bill(p.bill) === X.bill(has)), full = Math.abs(paid - 240) < 1e-6;
      if (full && hit) {
        last = hit;
        found.add(hit);
      }
      svg.classList.toggle("pale", !full);
      if (last) paint(svg, last, 100, 5);
      const open = !words(has).length ? "Your basket is empty." : full ? "Exactly 2. This is a pattern that uses it all." : `Spent: ${text(paid)}. Left: ${text(240 - paid)}.`;
      says.innerHTML = inline(`${open} You have found ${found.size} so far.`);
      shelf.replaceChildren(...[...found].map((p) => {
        const b = el(`<button type="button" aria-label="${words(p.bill).join(", ")}"${p === hit ? ' aria-pressed="true"' : ""}></button>`);
        paint(S("svg", { viewBox: "-150 -150 300 300", "aria-hidden": "true" }, b), p, 82, 5);
        b.addEventListener("click", () => ((has = { ...p.bill }), draw()));
        return b;
      }));
    };
    side.append(stock, basket, says, buttons([["Empty the basket", () => ((has = none()), draw())]]));
    box.append(side, shelf);
    has = { ...none(), c: [2, 4, 4] };
    draw();
  },

  worlds(box) {
    let v = [2, 3, 5];
    const N = 640, [cv, c] = canvas(N, N, "Triangles between three families of mirrors"), says = line();
    const draw = () => {
      const w = X.world(...v), img = c.createImageData(N, N), d = img.data, sum = 180 * (1 / v[0] + 1 / v[1] + 1 / v[2]);
      for (let j = 0; j < N; j++)
        for (let i = 0; i < N; i++) {
          const x = ((i + 0.5) / N) * 2 - 1, y = 1 - ((j + 0.5) / N) * 2, h = w.heights(x * 1.01, y * 1.01), at = 4 * (j * N + i);
          let col = [255, 255, 255];
          if (h) {
            const k = w.crossings(h), light = w.kind === 1 ? 0.55 + 0.45 * Math.sqrt(Math.max(0, 1 - x * x - y * y)) : 1;
            col = k === 0 ? [255, 176, 0] : k < 0 ? [120, 160, 180] : k % 2 ? [0, 105, 158] : [226, 238, 244];
            col = col.map((t) => t * light);
          }
          d[at] = col[0], d[at + 1] = col[1], d[at + 2] = col[2], d[at + 3] = 255;
        }
      c.putImageData(img, 0, 0);
      const s = v.map((m) => `\\frac1{${m}}`).join("+");
      says.innerHTML = inline(`$${s}$ is ${w.kind === 1 ? "more than" : w.kind ? "less than" : "exactly"} $1$. The angles of the triangle add up to ${sum.toFixed(1).replace(".0", "")}°. ${w.kind === 1 ? `They close to a ball with ${Math.round(4 / (sum / 180 - 1))} triangles.` : w.kind ? "There are infinitely many triangles, and the disc shows a world without an end." : "They fill the plane."}`);
    };
    const set = row(...[0, 1, 2].map((i) => pick("", [2, 3, 4, 5, 6, 7, 8].map((n) => [n, n]), v[i], (x) => ((v[i] = +x), draw()))));
    set.querySelectorAll("select").forEach((s, i) => s.setAttribute("aria-label", ["First", "Second", "Third"][i] + " order"));
    const side = el("<div></div>");
    side.append(set, says, buttons([[2, 3, 5], [2, 3, 6], [2, 3, 7], [3, 3, 4]].map((t) => [t.join(", "), () => ((v = [...t]), set.querySelectorAll("select").forEach((s, i) => (s.value = v[i])), draw())])));
    box.append(cv, side);
    draw();
  },

  tenth(box) {
    const R = 17, all = X.sieve(R), keys = new Set(all.map((n) => n.join())), at = all.map(X.place);
    const shifts = all.filter((n) => { const l = Math.hypot(...X.place(n)); return l > 0.5 && l < 9; }).sort((a, b) => Math.hypot(...X.twin(a)) - Math.hypot(...X.twin(b)));
    // one arrow for each quality, the long and good ones last
    const some = [];
    for (const n of [...shifts].sort((a, b) => Math.hypot(...X.place(a)) - Math.hypot(...X.place(b)))) if (!some.length || Math.hypot(...X.twin(n)) < 0.72 * Math.hypot(...X.twin(some.at(-1)))) some.push(n);
    let mode = "plain", k = -1;
    const [cv, c] = canvas(1200, 800, "Places that a walk along ten arrows can reach, sieved"), says = line();
    const xy = ([x, y]) => [600 + 76 * x, 400 - 76 * y], inside = ([x, y]) => Math.abs(x) < 7.9 && Math.abs(y) < 5.3;
    const spotAt = (p, r, col) => {
      const [x, y] = xy(p);
      c.beginPath(), c.arc(x, y, r, 0, 7), (c.fillStyle = col), c.fill();
    };
    const draw = () => {
      c.fillStyle = "#fff";
      c.fillRect(0, 0, 1200, 800);
      if (mode === "plain") at.filter(inside).forEach((p) => spotAt(p, 8, YOU));
      else {
        const f = mode === "turn" ? (n) => n : (n) => n.map((x, i) => x - some[k][i]);
        let good = 0, total = 0;
        const moved = mode === "turn" ? all.map(X.tenth) : all.map((n) => n.map((x, i) => x + some[k][i]));
        moved.forEach((n) => { const p = X.place(n); if (inside(p) && !keys.has(n.join())) spotAt(p, 7, "#e79b8c"); });
        all.forEach((n, i) => {
          if (!inside(at[i])) return;
          const has = mode === "turn" || X.kept(f(n));
          total++, (good += has);
          spotAt(at[i], 8, has ? "#c78500" : YOU);
        });
        says.textContent = mode === "turn" ? "Turned by a tenth. Every place falls on a place." : `Shifted by ${Math.hypot(...X.place(some[k])).toFixed(2)} steps. ${Math.round((100 * good) / total)} of 100 places fall on a place.`;
      }
      if (mode === "plain") says.textContent = "The centre is in the middle, with a ring round it.";
      const [x, y] = xy([0, 0]);
      c.beginPath(), c.arc(x, y, 17, 0, 7), (c.lineWidth = 5), (c.strokeStyle = INK), c.stroke();
    };
    box.append(cv, says, buttons([["Turn by a tenth", () => ((mode = "turn"), draw())], ["Shift", () => ((mode = "shift"), (k = (k + 1) % some.length), draw())], ["The pattern alone", () => ((mode = "plain"), draw())]]));
    draw();
  },
};
