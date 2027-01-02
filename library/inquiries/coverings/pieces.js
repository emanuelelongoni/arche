// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const f1 = (x) => x.toFixed(1);
const range = (n) => [...Array(n).keys()];
const seg = (parent, p, q, cls) => S("line", { x1: f1(p[0]), y1: f1(p[1]), x2: f1(q[0]), y2: f1(q[1]), class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: f1(x), cy: f1(y), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);
const button = (words, act, cls = "") => {
  const b = el(`<button type="button" class="key ${cls}">${words}</button>`);
  b.addEventListener("click", act);
  return b;
};
const keys = (...list) => {
  const row = el('<div class="keys"></div>');
  row.append(...list);
  return row;
};
/** A corridor: straight, bent, or back into its own room. */
const road = (parent, net, [u, v, bend], cls, at = (p) => p) => {
  const p = at(net.rooms[u]), q = at(net.rooms[v]);
  if (u === v) return S("path", { d: `M${f1(p[0])} ${f1(p[1])}c26 -52 76 -26 0 0`, class: cls, transform: `rotate(20 ${f1(p[0])} ${f1(p[1])})` }, parent);
  const m = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2 + (bend ?? 0) * 1.6];
  return S("path", { d: `M${f1(p[0])} ${f1(p[1])}Q${f1(m[0])} ${f1(m[1])} ${f1(q[0])} ${f1(q[1])}`, class: cls }, parent);
};
const room = (parent, p, r, k, words) => {
  const g = S("g", { class: "room" }, parent);
  dot(g, p, r, `room__spot tint${k}`);
  if (words !== undefined) text(g, [p[0], p[1] + r * 0.36], "room__name", String(words));
  return g;
};

export const pieces = {
  /** The hall with its pictures. The walker stays in the strong frame. */
  hall(box) {
    const svg = picture(box, "-272 -196 544 392", "The hall with four doors, and its pictures on all sides"), says = line(), k = 32;
    const at = (x, y) => [k * x, -k * y], lamp = { x: 0.9, y: 0.9, hand: 1 };
    let rule = "same", me = { x: -0.5, y: -0.75, hand: 1 };
    const g = S("g", {}, svg);
    const draw = () => {
      g.replaceChildren();
      const tiles = range(7).flatMap((a) => range(5).map((b) => [a - 3, b - 2]));
      // First all tiles, then all lamps, then the strong frame, then all people, so that nothing covers a raised hand.
      for (const [a, b] of tiles) {
        const [x, y] = at(X.hall.w * (a - 0.5), X.hall.l * (b + 0.5));
        S("rect", { x: f1(x), y: f1(y), width: k * X.hall.w, height: k * X.hall.l, class: "hall__frame" }, g);
      }
      for (const [a, b] of tiles) {
        const l = X.image(rule, lamp, a, b);
        dot(g, at(l.x, l.y), 6, "hall__lamp");
      }
      const [x, y] = at(-X.hall.w / 2, X.hall.l / 2);
      S("rect", { x, y, width: k * X.hall.w, height: k * X.hall.l, class: "hall__own" }, g);
      for (const [a, b] of tiles) {
        const own = !a && !b, p = X.image(rule, me, a, b), [cx, cy] = at(p.x, p.y), who = S("g", { transform: `translate(${f1(cx)} ${f1(cy)}) scale(${p.hand} 1)`, class: own ? "hall__me" : "hall__copy" }, g);
        S("path", { d: "M-9 0L-14 -15", class: "hall__arm" }, who);
        dot(who, [-14.5, -17], 4, "hall__hand");
        S("ellipse", { cx: 0, cy: 0, rx: 11, ry: 6, class: "hall__body" }, who);
        dot(who, [0, 0], 5, "hall__head");
        S("path", { d: "M-3 -4L0 -10L3 -4Z", class: "hall__head" }, who);
      }
      says.textContent = me.hand > 0 ? "You raise your left hand." : "You have been mirrored. To somebody who stayed in the hall, you now raise your right hand.";
    };
    const go = (dx, dy) => () => ((me = X.step(rule, me, dx * me.hand, dy)), draw());
    box.append(side(choice([["same", "As it was"], ["mirror", "Mirrored in front"]], rule, (r) => ((rule = r), (me = { x: -0.5, y: -0.75, hand: 1 }), draw())), keys(button("Left", go(-0.5, 0)), button("Ahead", go(0, 0.5)), button("Back", go(0, -0.5)), button("Right", go(0.5, 0))), says));
    draw();
  },

  /** A walk among four rooms, and the walk above it on a cube. */
  walk(box) {
    const svg = picture(box, "-125 -125 250 420", "Above a cube with eight rooms, below four rooms that are joined to each other"), says = line(), low = X.nets.four;
    const above = (p) => [0.98 * p[0], 0.98 * p[1] - 5], under = (p) => [p[0] * 0.95, p[1] * 0.95 + 215];
    // The last rooms of the walk below and above, for the drawing, and the number of all steps.
    let way = [0], up = [0], n = 0;
    const step = (r) => {
      way.push(r);
      up.push(X.follow(up.at(-1), r));
      n++;
      if (way.length > 40) way.shift(), up.shift();
    };
    const draw = (focus) => {
      const typed = svg.contains(focused(svg)) && focused(svg).matches(":focus-visible");
      svg.replaceChildren();
      X.cube.roads.forEach((r) => road(svg, X.cube, r, "road", above));
      low.roads.forEach((r) => road(svg, low, r, "road", under));
      way.slice(1).forEach((r, i) => {
        seg(svg, above(X.cube.rooms[up[i]]), above(X.cube.rooms[up[i + 1]]), "road--gone");
        seg(svg, under(low.rooms[way[i]]), under(low.rooms[r]), "road--gone");
      });
      X.cube.rooms.forEach((p, v) => room(svg, above(p), 13, X.below(v)));
      const spots = low.rooms.map((p, r) => {
        const g = room(svg, under(p), 15, r);
        if (r !== way.at(-1)) press(g, `Go to the room ${r + 1}`, () => (step(r), draw(r)));
        return g;
      });
      dot(svg, above(X.cube.rooms[up.at(-1)]), 6, "walker");
      dot(svg, under(low.rooms[way.at(-1)]), 7, "walker");
      if (typed && focus !== undefined) spots[(focus + 1) % 4].focus?.({ preventScroll: true });
      const back = way.at(-1) === 0;
      says.textContent = !n ? "Both walkers are at the beginning." : `${n} ${n === 1 ? "step" : "steps"}. ${back ? (up.at(-1) === 0 ? "Both walkers are back at the beginning." : "Below the walk is closed. Above it is not.") : "Below the walk is not closed."}`;
    };
    box.append(side(says, keys(button("From the start", () => ((way = [0]), (up = [0]), (n = 0), draw())))));
    draw();
  },

  /** A solid with a number for each pair of opposite corners. */
  solid(box) {
    const svg = picture(box, "-150 -150 300 300", "A solid with numbered corners, opposite ones with the same number"), says = line();
    const start = { twelve: [0.56, 0.03], twenty: [0.04, 0.76] };
    let name = "twelve", [a, b] = start.twelve, chosen = 1, grab = null;
    const draw = () => {
      svg.replaceChildren();
      const s = X.solids[name], P = s.pts.map((p) => X.spin(p, a, b)), at = (p) => [128 * p[0], -128 * p[1]], mine = (i) => s.number[i] === chosen;
      const depth = (r) => P[r[0]][2] + P[r[1]][2];
      [...s.roads].sort((r, q) => depth(r) - depth(q)).forEach((r) => seg(svg, at(P[r[0]]), at(P[r[1]]), `solid__edge${depth(r) < 0 ? " solid__edge--far" : ""}${r.some(mine) ? " solid__edge--on" : ""}`));
      P.map((p, i) => [p, i]).sort((p, q) => p[0][2] - q[0][2]).forEach(([p, i]) => {
        const next = s.roads.some((r) => r.includes(i) && r.some(mine));
        const g = S("g", { class: p[2] < -0.05 ? "solid__far" : "" }, svg);
        dot(g, at(p), 13, `solid__corner${mine(i) ? " solid__corner--on" : next ? " solid__corner--next" : ""}`);
        text(g, [at(p)[0], at(p)[1] + 5], `solid__name${mine(i) ? " solid__name--on" : ""}`, String(s.number[i]));
      });
      const near = [...new Set(s.roads.flatMap((r) => (mine(r[0]) ? [s.number[r[1]]] : mine(r[1]) ? [s.number[r[0]]] : [])))].sort((p, q) => p - q);
      says.textContent = `Next to the number ${chosen}, on both sides of the solid: ${near.join(", ")}.`;
    };
    svg.classList.add("grab");
    svg.addEventListener("pointerdown", (e) => (svg.setPointerCapture(e.pointerId), (grab = [e.clientX, e.clientY, a, b])));
    svg.addEventListener("pointermove", (e) => grab && ((a = grab[2] + (e.clientX - grab[0]) / 120), (b = Math.max(-1.5, Math.min(1.5, grab[3] + (e.clientY - grab[1]) / 120))), draw()));
    ["pointerup", "pointercancel"].forEach((k) => svg.addEventListener(k, () => (grab = null)));
    const turn = slider("Turn", 0, 100, 1, 0, (v) => ((a = start[name][0] + 0.0628 * v), draw()));
    const pick = keys(button("Number before", () => ((chosen = ((chosen + X.solids[name].pairs - 2) % X.solids[name].pairs) + 1), draw())), button("Next number", () => ((chosen = (chosen % X.solids[name].pairs) + 1), draw())));
    box.append(side(choice(Object.entries(X.solids).map(([k, s]) => [k, s.name]), name, (k) => ((name = k), (chosen = 1), ([a, b] = start[k]), draw())), turn, pick, says));
    draw();
  },

  /** A net, and the walks in it that never turn back, as a tree that grows. */
  unfold(box) {
    const svg = picture(box, "-290 -170 580 340", "On the left a net, on the right its unfolded net"), says = line();
    let name = "tail", r = 0;
    const draw = () => {
      svg.replaceChildren();
      const net = X.nets[name], small = (p) => [0.85 * p[0] - 200, 0.85 * p[1]], C = [112, 0], start = name === "tail" ? 2 : 0;
      net.roads.forEach((c) => road(svg, net, c, "road", small));
      net.rooms.forEach((p, i) => room(svg, small(p), 11, i));
      dot(svg, small(net.rooms[start]), 4.5, "walker");
      const list = X.unfold(net, start, r), kids = list.map(() => []);
      list.forEach((w, i) => w.up >= 0 && kids[w.up].push(i));
      const place = [], fan = (i, from, to) => {
        const w = list[i], a = (from + to) / 2, R = w.depth * 38;
        place[i] = [C[0] + R * Math.cos(a), C[1] + R * Math.sin(a)];
        const share = (to - from) / Math.max(1, kids[i].length);
        kids[i].forEach((k, j) => fan(k, from + j * share, from + (j + 1) * share));
      };
      fan(0, -Math.PI / 2, 1.5 * Math.PI);
      list.forEach((w, i) => w.up >= 0 && seg(svg, place[w.up], place[i], "road"));
      list.forEach((w, i) => room(svg, place[i], w.depth > 3 ? 5.5 : 8.5, w.room));
      dot(svg, place[0], 4, "walker");
      says.textContent = `Walks with at most ${r} ${r === 1 ? "corridor" : "corridors"} that never turn back on the spot: ${list.length}.`;
    };
    const steps = slider("Corridors", 0, 4, 1, 0, (v) => ((r = v), draw()));
    box.append(side(choice(["tail", "two", "four"].map((k) => [k, X.nets[k].name]), name, (k) => ((name = k), draw())), steps, says));
    draw();
  },

  /** The kinds of rooms, one step further each time. */
  kinds(box) {
    const svg = picture(box, "-230 -125 460 250", "Rooms and corridors, with one colour and one number for each kind"), says = line();
    let name = "row", r = 0;
    const draw = () => {
      svg.replaceChildren();
      const net = X.towns[name], K = X.kinds(net, r);
      net.roads.forEach((c) => road(svg, net, c, "road"));
      net.rooms.forEach((p, i) => room(svg, p, 14, K[i], K[i] + 1));
      const n = new Set(K).size;
      says.textContent = `After ${r} ${r === 1 ? "step" : "steps"}: ${n} ${n === 1 ? "kind" : "kinds"}.`;
    };
    const steps = slider("Steps", 0, 8, 1, 0, (v) => ((r = v), draw()));
    box.append(side(choice(Object.entries(X.towns).map(([k, t]) => [k, t.name]), name, (k) => ((name = k), draw())), steps, says));
    draw();
  },

  /** Two walkers who always go through doors of the same colour. */
  both(box) {
    const svg = picture(box, "-255 -125 510 250", "Two nets with corridors in three colours, and a walker in each"), says = line(), names = ["Orange", "Violet", "Yellow"];
    let at = [0, 0], met = new Set(["0,0"]);
    const left = (p) => [p[0] - 130, p[1]], right = (p) => [p[0] + 135, p[1]];
    const draw = () => {
      svg.replaceChildren();
      X.cube.roads.forEach(([u, v]) => seg(svg, left(X.cube.rooms[u]), left(X.cube.rooms[v]), `paint paint${Math.log2(u ^ v)}`));
      X.groups.roads.forEach(([u, v, c]) => seg(svg, right(X.groups.rooms[u]), right(X.groups.rooms[v]), `paint paint${c}`));
      X.cube.rooms.forEach((p, v) => dot(svg, left(p), 12, X.day(v) ? "time time--day" : "time time--night"));
      X.groups.rooms.forEach((p, u) => dot(svg, right(p), 12, u < 3 ? "time time--day" : "time time--night"));
      dot(svg, left(X.cube.rooms[at[0]]), 7, "walker--both");
      dot(svg, right(X.groups.rooms[at[1]]), 7, "walker--both");
      says.textContent = `Different pairs of rooms so far: ${met.size}.${met.size === 24 ? " From now on no new pair will come." : ""}`;
    };
    const go = (c) => () => ((at = X.go(at, c)), met.add(at.join()), draw());
    box.append(side(keys(...names.map((n, c) => button(n, go(c), `key--paint${c}`))), says, keys(button("From the start", () => ((at = [0, 0]), (met = new Set(["0,0"])), draw())))));
    draw();
  },

  /** A ring that is turned about a skewer. */
  skewer(box) {
    const svg = picture(box, "-215 -160 430 320", "A ring on a skewer that goes through its hole"), says = line();
    let a = 0;
    const marks = [[0.9, 0.6], [2.0, 2.4], [2.6, -0.9]], fixed = [[0, 0], [0, Math.PI], [Math.PI, 0], [Math.PI, Math.PI]];
    const draw = () => {
      svg.replaceChildren();
      const see = (p) => X.spin(X.halfTurn(p, a), 0.32, 0.62), at = (p) => [106 * p[0], -106 * p[1]];
      const curves = [...range(30).map((i) => range(25).map((j) => X.ringAt((i * Math.PI) / 15, (j * Math.PI) / 12))), ...range(8).map((j) => range(61).map((i) => X.ringAt((i * Math.PI) / 30, (j * Math.PI) / 4)))];
      const bits = curves.flatMap((c) => c.slice(1).map((q, i) => [see(c[i]), see(q)])).sort((p, q) => p[0][2] - q[0][2]);
      seg(svg, at(X.spin([-1.75, 0, 0], 0.32, 0.62)), at(X.spin([1.75, 0, 0], 0.32, 0.62)), "skewer__pin");
      bits.forEach(([p, q]) => { const l = seg(svg, at(p), at(q), "skewer__wire"); l.setAttribute("stroke-opacity", (0.16 + 0.32 * (p[2] + 1.4)).toFixed(2)); });
      fixed.forEach(([u, v]) => dot(svg, at(see(X.ringAt(u, v))), 7, "skewer__still"));
      marks.forEach(([u, v], i) => [[u, v], [-u, -v]].forEach(([s, t], j) => {
        const p = at(see(X.ringAt(s, t))), g = S("g", {}, svg);
        dot(g, p, 11, `skewer__mark tint${i + 1}`);
        if (j) dot(g, p, 14, "skewer__second");
        text(g, [p[0], p[1] + 5], "room__name", String(i + 1));
      }));
      says.textContent = a === 0 ? "Each number stands twice on the ring, once with a circle round it." : a > 3.14 ? "The half turn is complete. Points with the same number have changed places, and four points are where they were." : "The black points turn on the spot.";
    };
    box.append(side(slider("Half turn, in percent", 0, 100, 1, 0, (v) => ((a = (Math.PI * v) / 100), draw())), says));
    draw();
  },
};
