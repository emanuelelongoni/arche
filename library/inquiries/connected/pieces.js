// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const f1 = (x) => x.toFixed(1);
const seg = (parent, [p, q], cls) => S("line", { x1: f1(p[0]), y1: f1(p[1]), x2: f1(q[0]), y2: f1(q[1]), class: cls }, parent);
const path = (parent, list, cls, close = "") => S("path", { d: `M${list.map((p) => p.map(f1).join(" ")).join("L")}${close}`, class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: f1(x), cy: f1(y), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);
const names = ["A", "B", "C", "D"];
/** The name of a thing on its grip. */
const tag = (g, name) => ((S("text", { y: 7, class: "tag" }, g).textContent = name), g);
/** From places with y upwards to the picture and back. */
const flip = ([x, y]) => [x, -y];

/** The two wagons on their roads, with or without the square of all pairs of places. */
function drive(box, square) {
  const K = 2.7, svg = picture(box, "-22 0 652 340", "Two roads from A to B, with a wagon on each"), says = line();
  const at = (p) => p.map((x) => x * K), [one, two] = X.roads;
  let place = [0, X.last], free = true, trace = [[0, X.last]];
  path(svg, one.map(at), "wagons__road wagons__road--one");
  path(svg, two.map(at), "wagons__road wagons__road--two");
  [[one[0], "A", -1], [one.at(-1), "B", 1]].forEach(([p, n, d]) => (dot(svg, at(p), 9, "wagons__town"), text(svg, [at(p)[0] + 4 * d, at(p)[1] + 58], "wagons__name", n)));
  const loads = ["one", "two"].map((n) => S("circle", { r: X.load * K, class: `wagons__load wagons__load--${n}` }, svg)), mids = ["one", "two"].map((n) => dot(svg, [0, 0], 6, `wagons__mid wagons__mid--${n}`));
  const spot = ([i, j]) => [200 * X.behind[0][i], 200 - 200 * X.behind[1][j]];
  let route, now;
  const go = (who) => (v) => {
    const r = X.drive(place, who, who ? X.last - v : v);
    place = r.place;
    free = r.free;
    trace.push(place);
    draw();
  };
  const bars = [slider("First wagon, from A", 0, X.last, 1, 0, go(0)), slider("Second wagon, from B", 0, X.last, 1, 0, go(1))];
  const draw = () => {
    place.forEach((n, w) => {
      const p = at(X.roads[w][n]);
      for (const c of [loads[w], mids[w]]) (c.setAttribute("cx", f1(p[0])), c.setAttribute("cy", f1(p[1])));
      bars[w].querySelector("input").value = w ? X.last - n : n;
    });
    if (square) {
      route.setAttribute("d", `M${trace.map((q) => spot(q).map(f1).join(" ")).join("L")}`);
      const q = spot(place);
      now.setAttribute("cx", f1(q[0]));
      now.setAttribute("cy", f1(q[1]));
    }
    says.textContent = X.wagonWords(place, free);
  };
  const again = () => ((place = [0, X.last]), (free = true), (trace = [[0, X.last]]), draw());
  const low = el(`<div class="wagons__low${square ? " wagons__low--two" : ""}"></div>`);
  low.append(side(...bars, says, buttons([["From the beginning", again]])));
  if (square) {
    const pairs = picture(low, "-30 -30 260 262", "The square of all pairs of places. Grey shows roughly which pairs are forbidden for the wagons, and the way of the friends runs through the grey from corner to corner"), M = 50, cell = 200 / M;
    for (let i = 0; i < M; i++) for (let j = 0; j < M; j++) if (X.gap(X.at(0, (i + 0.5) / M), X.at(1, (j + 0.5) / M)) < 2 * X.load) S("rect", { x: i * cell, y: 200 - (j + 1) * cell, width: cell + 0.3, height: cell + 0.3, class: "wagons__bad" }, pairs);
    S("rect", { x: 0, y: 0, width: 200, height: 200, class: "wagons__square" }, pairs);
    text(pairs, [100, 226], "wagons__side", "first road");
    S("text", { transform: "translate(-12 100) rotate(-90)", class: "wagons__side" }, pairs).textContent = "second road";
    path(pairs, X.friends.map(spot), "wagons__friends");
    dot(pairs, [200, 200], 8, "wagons__goal");
    route = S("path", { class: "wagons__route" }, pairs);
    now = dot(pairs, [0, 0], 7, "wagons__pair");
  }
  box.append(low);
  draw();
}

export const pieces = {
  three(box) {
    const svg = picture(box, "-200 -150 400 300", "Three points on a table, and the places where they should go"), says = line();
    let p, free = true;
    const { start, goal } = X.three;
    path(svg, goal, "three__goal", "Z");
    goal.forEach((q, i) => (dot(svg, q, 17, "three__place"), text(svg, [q[0], q[1] + 7], "three__name", names[i])));
    const now = S("path", { class: "three__now" }, svg);
    const grips = start.map((_, i) => tag(grip(svg, {
      label: () => `Point ${names[i]}`, cls: "point", step: 12, at: () => p[i],
      to: ([x, y]) => {
        const r = X.pull(p, i, [Math.max(-185, Math.min(185, x)), Math.max(-135, Math.min(135, y))]);
        p[i] = r.to;
        free = r.free;
        draw();
      },
    }), names[i]));
    const draw = () => {
      now.setAttribute("d", `M${p.map((q) => q.map(f1).join(" ")).join("L")}Z`);
      grips.forEach((g) => g.draw());
      says.textContent = X.threeWords(p, goal, free);
    };
    const again = () => ((p = start.map((q) => [...q])), (free = true), draw());
    box.append(side(says, buttons([["From the beginning", again]])));
    again();
  },

  sixteen(box) {
    const svg = picture(box, "-200 -170 400 340", "Four points and the six lines through them"), says = line();
    const p = [[-90, 70], [80, 95], [35, -60], [10, 40]], seen = new Set();
    const lines = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]].map(([i, j]) => [i, j, S("line", { class: "sixteen__line" }, svg)]);
    const grips = p.map((_, i) => tag(grip(svg, {
      label: () => `Point ${names[i]}`, cls: "point", step: 12, at: () => p[i],
      to: ([x, y]) => ((p[i] = [Math.max(-185, Math.min(185, x)), Math.max(-155, Math.min(155, y))]), draw()),
    }), names[i]));
    const board = el(`<div class="rows"><p class="rows__head">In each row the signs of ${inline("$[ABC]$, $[ABD]$, $[ACD]$, $[BCD]$")}</p><ul>${X.rows.map((r) => `<li>${[...r].map((c) => `<span>${c}</span>`).join("")}</li>`).join("")}</ul></div>`);
    const cells = [...board.querySelectorAll("li")];
    const draw = () => {
      const now = X.row(p.map(flip), 250);
      if (!now.includes("0")) seen.add(now);
      for (const [i, j, l] of lines) {
        const d = [p[j][0] - p[i][0], p[j][1] - p[i][1]], n = 700 / (Math.hypot(...d) || 1);
        for (const [k, v] of Object.entries({ x1: p[i][0] - n * d[0], y1: p[i][1] - n * d[1], x2: p[i][0] + n * d[0], y2: p[i][1] + n * d[1] })) l.setAttribute(k, f1(v));
      }
      grips.forEach((g) => g.draw());
      cells.forEach((c, k) => (c.classList.toggle("lit", seen.has(X.rows[k])), c.classList.toggle("now", now === X.rows[k])));
      says.textContent = X.rowWords(now, seen.size);
    };
    box.append(side(board, says));
    draw();
  },

  sticks(box) {
    let K = 34, off = [0, 0];
    const svg = picture(box, "0 0 620 480", "A frame of four sticks with hinges, and its mirror image in pale"), says = line();
    const at = ([x, y]) => [off[0] + x * K, off[1] - y * K], back = ([x, y]) => [(x - off[0]) / K, (off[1] - y) / K];
    let f, ring, i, goal, a, b, been;
    const ghost = S("path", { class: "sticks__ghost" }, svg), frame = S("path", { class: "sticks__frame" }, svg), nail = S("path", { class: "sticks__nail" }, svg);
    const nums = [0, 1, 2, 3].map(() => S("text", { class: "sticks__num" }, svg));
    const ends = [0, 1].map((k) => tag(S("g", { class: "sticks__end" }, svg), ""));
    ends.forEach((g, k) => (g.prepend(S("circle", { r: 13 })), (g.querySelector("text").textContent = names[k])));
    const grips = ["C", "D"].map((h) => tag(grip(svg, {
      label: () => `Hinge ${h}`, cls: "point", step: 14, at: () => at(ring[i][h]),
      to: (q) => {
        const [x, y] = back(q);
        i = X.descend(ring, i, (s) => Math.hypot(s[h][0] - x, s[h][1] - y));
        draw();
      },
    }), h));
    const draw = () => {
      const s = ring[i], corners = [a, b, s.C, s.D].map(at), near = X.apart(s, goal) < 0.25;
      been ||= near;
      frame.setAttribute("d", `M${[corners[1], corners[2], corners[3], corners[0]].map((p) => p.map(f1).join(" ")).join("L")}`);
      nums.forEach((n, k) => {
        const p = corners[k], q = corners[(k + 1) % 4], l = Math.hypot(q[0] - p[0], q[1] - p[1]);
        n.setAttribute("x", f1((p[0] + q[0]) / 2 - (18 * (q[1] - p[1])) / l));
        n.setAttribute("y", f1((p[1] + q[1]) / 2 + (18 * (q[0] - p[0])) / l + 7));
        n.textContent = f[k];
      });
      grips.forEach((g) => g.draw());
      frame.classList.toggle("there", near);
      says.textContent = near ? "The frame lies almost exactly on its mirror image." : been ? "You have been close to the mirror image. Take other sticks." : "Pull C and D. If one of them is stuck, pull the other.";
    };
    const take = (k) => {
      f = X.frames[k];
      ring = X.circuit(f, [1, 1]);
      i = X.open(ring, f[0]);
      goal = X.mirror(ring[i]);
      [a, b, been] = [[0, 0], [f[0], 0], false];
      // as large as all shapes and their mirror images allow
      const xs = ring.flatMap((s) => [s.C[0], s.D[0]]).concat(0, f[0]), lo = Math.min(...xs), hi = Math.max(...xs), top = Math.max(...ring.flatMap((s) => [Math.abs(s.C[1]), Math.abs(s.D[1])]));
      K = Math.min(560 / (hi - lo), 210 / top);
      off = [310 - (K * (lo + hi)) / 2, 240];
      const pts = [b, goal.C, goal.D, a].map(at);
      ghost.setAttribute("d", `M${pts.map((p) => p.map(f1).join(" ")).join("L")}`);
      nail.setAttribute("d", `M${at(a).join(" ")}L${at(b).join(" ")}`);
      ends.forEach((g, n) => g.setAttribute("transform", `translate(${at([a, b][n]).join(" ")})`));
      draw();
    };
    box.append(side(says, choice(X.frames.map((q, k) => [k, `Sticks ${q.join(", ")}`]), 0, take)));
    take(0);
  },

  doors(box) {
    const svg = picture(box, "0 0 620 330", "The four copies of the interval with their doors, and the frame that belongs to the marked point"), says = line();
    const rows = [[1, 1], [-1, 1], [-1, -1], [1, -1]], y = (r) => 60 + 70 * r, L = 345, R = 575;
    let f, ring, i = 0, half = 0, mark, frame, K, off;
    const ground = S("g", {}, svg);
    const across = (x) => {
      const [lo, hi] = X.reach(f);
      return L + ((R - L) * (x - lo)) / (hi - lo);
    };
    const sheet = () => {
      const [low, high] = X.doors(f);
      ground.replaceChildren();
      // a door for B joins the lines 1 and 2, and 3 and 4; a door for D joins 2 and 3, and 1 and 4
      for (const [x, d, door] of [[L, -1, low], [R, 1, high]]) for (const [p, q] of door ? [[1, 2], [0, 3]] : [[0, 1], [2, 3]]) {
        const w = q - p > 1 ? 34 : 18;
        S("path", { d: `M${x} ${y(p)}C${x + d * w * 1.4} ${y(p)} ${x + d * w * 1.4} ${y(q)} ${x} ${y(q)}`, class: "doors__door" }, ground);
      }
      rows.forEach((s, r) => {
        seg(ground, [[L, y(r)], [R, y(r)]], "doors__line");
      });
      text(ground, [(L + R) / 2, 26], "doors__name", "length of the diagonal AC");
      mark = dot(ground, [0, 0], 11, "doors__mark");
      const xs = ring.flatMap((s) => [s.C[0], s.D[0]]).concat(0, f[0]), lo = Math.min(...xs), hi = Math.max(...xs), top = Math.max(...ring.flatMap((s) => [Math.abs(s.C[1]), Math.abs(s.D[1])]));
      K = Math.min(270 / (hi - lo), 145 / top);
      off = [150 - (K * (lo + hi)) / 2, 165];
      S("path", { class: "doors__diagonal" }, ground);
      frame = S("path", { class: "doors__frame" }, ground);
      names.forEach((n) => S("text", { class: "doors__corner" }, ground).textContent = n);
    };
    const draw = () => {
      const s = ring[i], at = ([x, h]) => [off[0] + x * K, off[1] - h * K], c = [[0, 0], [f[0], 0], s.C, s.D].map(at), here = X.standing(s, f[0]), [lo, hi] = X.reach(f), r = rows.findIndex((q) => q[0] === here[1] && q[1] === here[2]);
      frame.setAttribute("d", `M${c.map((p) => p.map(f1).join(" ")).join("L")}Z`);
      ground.querySelector(".doors__diagonal").setAttribute("d", `M${c[0].map(f1).join(" ")}L${c[2].map(f1).join(" ")}`);
      const mid = c.reduce((m, p) => m.map((v, k) => v + p[k] / 4), [0, 0]);
      ground.querySelectorAll(".doors__corner").forEach((t, k) => {
        const d = [c[k][0] - mid[0], c[k][1] - mid[1]], l = Math.hypot(...d) || 1;
        t.setAttribute("x", f1(c[k][0] + (17 * d[0]) / l));
        t.setAttribute("y", f1(c[k][1] + (17 * d[1]) / l + 7));
      });
      mark.setAttribute("cx", f1(across(here[0])));
      mark.setAttribute("cy", y(r));
      const e = (hi - lo) * 0.02, door = here[0] < lo + e ? 0 : here[0] > hi - e ? 1 : -1;
      says.textContent = X.doorWords(here, door < 0 ? "" : ["B", "D"][X.doors(f)[door]], Math.min(here[0] - lo, hi - here[0]) < 1e-6);
    };
    const bar = slider("Along the circuit", 0, 1, 0.002, 0, (v) => ((i = Math.min(ring.length - 1, Math.round(v * ring.length))), draw()));
    const start = () => ((ring = X.circuit(f, half ? [-1, -1] : [1, 1])), (i = Math.round(ring.length * 0.1)), (bar.querySelector("input").value = 0.1), sheet(), draw());
    const take = (k) => ((f = X.frames[k]), (half = 0), (other.children[0].disabled = X.pieces(f) === 1), start());
    const other = buttons([["The other circuit", () => ((half = 1 - half), start())]]);
    box.append(side(bar, says, choice([[0, "Sticks 5, 2, 4, 6"], [1, "Sticks 4, 3, 5, 7"]], 0, take), other));
    take(0);
  },

  roots(box) {
    const K = 88, view = "-215 -120 430 240", svg = picture(box, view, "The four roots in the plane of complex numbers"), graph = picture(box, "-215 -110 430 220", "The graph of the polynomial"), says = line();
    let s = X.rootsStart();
    seg(svg, [[-215, 0], [215, 0]], "roots__axis");
    text(svg, [-208, -100], "roots__label", "roots");
    seg(graph, [[-215, 0], [215, 0]], "roots__axis");
    text(graph, [-208, 98], "roots__label", "graph");
    const curve = S("path", { class: "roots__curve" }, graph), marks = s.z.map(() => dot(graph, [0, 0], 7, "roots__mark"));
    const grips = s.z.map((_, i) => grip(svg, {
      label: () => `Root at ${s.z[i][0].toFixed(1)}${s.z[i][1] ? `, height ${s.z[i][1].toFixed(1)}` : " on the line"}`.replace(/-/g, "−"),
      cls: "root", step: 14, at: () => [s.z[i][0] * K, -s.z[i][1] * K],
      to: ([x, y]) => ((s = X.pullRoot(s, i, [x / K, -y / K])), draw()),
    }));
    const draw = () => {
      grips.forEach((g) => g.draw());
      const list = [];
      for (let x = -215; x <= 215; x += 2) list.push([x, Math.max(-400, Math.min(400, -26 * X.value(s, x / K)))]);
      curve.setAttribute("d", `M${list.map((p) => p.map(f1).join(" ")).join("L")}`);
      marks.forEach((m, i) => (m.setAttribute("cx", f1(s.z[i][0] * K)), m.classList.toggle("off", s.z[i][1] !== 0)));
      says.textContent = X.rootWords(s);
    };
    box.append(side(says, buttons([["From the beginning", () => ((s = X.rootsStart()), draw())]])));
    draw();
  },

  wagons(box) {
    drive(box, false);
  },

  pairs(box) {
    drive(box, true);
  },

  paint(box) {
    const svg = picture(box, "0 0 540 360", "A set that is painted with two colours"), says = line(), W = 15;
    const ground = S("g", {}, svg), seam = S("path", { class: "paint__seam" }, svg);
    let set, colour, nodes, at, brush = 1;
    const draw = () => {
      const list = X.seams(set, colour);
      seam.setAttribute("d", list.map(([x, y, up]) => `M${x * W} ${y * W}${up ? "v" : "h"}${W}`).join("") || "M0 0");
      nodes.forEach((row, y) => row.forEach((n, x) => n?.classList.toggle("on", !!colour[y][x])));
      hand.draw();
      says.textContent = X.paintWords(set, colour, list.length);
    };
    const dab = () => {
      set.cells.forEach((row, y) => row.forEach((c, x) => c && Math.hypot((x + 0.5) * W - at[0], (y + 0.5) * W - at[1]) < 28 && (colour[y][x] = brush)));
    };
    const hand = grip(svg, {
      label: () => "Brush", cls: "brush", step: 15, at: () => at,
      to: ([x, y]) => {
        // no gaps when the hand is quick
        const goal = [Math.max(10, Math.min(530, x)), Math.max(10, Math.min(350, y))], n = Math.ceil(Math.hypot(goal[0] - at[0], goal[1] - at[1]) / 12), from = at;
        for (let k = 1; k <= n; k++) (at = [0, 1].map((i) => from[i] + ((goal[i] - from[i]) * k) / n)), dab();
        draw();
      },
    });
    const take = (name) => {
      set = X.sets[name];
      colour = set.cells.map((row) => row.map(() => 0));
      at = [270, 340];
      ground.replaceChildren();
      nodes = set.cells.map((row, y) => row.map((c, x) => (c ? S("rect", { x: x * W, y: y * W, width: W + 0.4, height: W + 0.4, class: "paint__cell" }, ground) : null)));
      for (const x of set.cut) S("line", { x1: x * W, x2: x * W, y1: 0, y2: 360, class: "paint__cut" }, ground);
      draw();
    };
    let chosen = "ring";
    const tones = choice([[1, "Paint red"], [0, "Paint blue"]], 1, (v) => (brush = v));
    box.append(side(says, tones, choice(Object.entries(X.sets).map(([k, s]) => [k, s.name]), chosen, (k) => take((chosen = k))), buttons([["All blue", () => take(chosen)]])));
    take(chosen);
  },

  moth(box) {
    const svg = picture(box, "-215 -215 430 430", "A lamp, a circle around it, and a path that winds towards the circle"), says = line();
    let turns = 1, lens = false;
    const ground = S("g", {}, svg), K = 100;
    // in the lens: the point of the circle in the east, 32 times larger
    const at = ([x, y]) => (lens ? [(x - 1.06) * 40 * K * 0.8, -y * 40 * K * 0.8] : [x * K, -y * K]);
    const sheet = () => {
      ground.replaceChildren();
      if (lens) {
        const arc = Array.from({ length: 41 }, (_, k) => ((k - 20) / 20) * 0.075);
        path(ground, arc.map((w) => at([Math.cos(w), Math.sin(w)])), "moth__circle");
        for (let n = 8; n < 220; n++) path(ground, arc.map((w) => at(X.moth(n + w / (2 * Math.PI)))), n > 90 ? "moth__path moth__path--thin" : "moth__path");
      } else {
        dot(ground, [0, 0], 11, "moth__lamp");
        const long = [];
        for (let w = 1; w <= 32; w += 1 / 90) long.push(at(X.moth(w)));
        path(ground, long, "moth__path");
        dot(ground, [0, 0], K, "moth__circle");
      }
    };
    const fly = dot(svg, [0, 0], 9, "moth__moth");
    const draw = () => {
      const p = at(X.moth(turns)), inside = Math.max(Math.abs(p[0]), Math.abs(p[1])) < 215;
      fly.setAttribute("cx", f1(p[0]));
      fly.setAttribute("cy", f1(p[1]));
      fly.classList.toggle("off", !inside);
      says.textContent = X.mothWords(turns);
    };
    box.append(side(slider("Rounds flown", 0, 24, 0.01, 0, (v) => ((turns = 1 + v), draw())), says, choice([[false, "From above"], [true, "At the east point, through a lens"]], false, (v) => ((lens = v), sheet(), draw()))));
    sheet();
    draw();
  },

  thirteen(box) {
    const svg = picture(box, "-20 -25 660 560", "Thirteen numbered points and the lines on which three or more of them lie"), says = line();
    const corners = [[20, 510], [620, 510], [278, 15]], unit = X.unit; // chosen so that in the two given pictures no two of the points come close
    let v = [...X.one];
    const place = (w) => {
      const g = w.map((x, i) => x * unit[i]), t = g[0] + g[1] + g[2];
      return [0, 1].map((k) => g.reduce((s, x, i) => s + (x * corners[i][k]) / t, 0));
    };
    const lines = X.onLine.map((t) => [t, S("line", { class: "thirteen__line" }, svg)]), three = S("path", { class: "thirteen__three" }, svg);
    const dots = Array.from({ length: 13 }, (_, i) => {
      const g = S("g", { class: `thirteen__point${[4, 6, 8].includes(i) ? " thirteen__point--free" : ""}` }, svg);
      S("circle", { r: 14 }, g);
      S("text", { y: 5.5 }, g).textContent = i + 1;
      return g;
    });
    const bars = ["s", "t", "u"].map((n, k) => slider(`$${n}$`, 0.02, k === 2 ? 0.6 : 0.98, 0.001, v[k], (x) => ((v[k] = x), draw())));
    const draw = () => {
      const p = X.thirteen(...v), q = p.map(place), gone = X.lost(p), list = gone.length ? [] : X.changed(p);
      dots.forEach((g, i) => (g.style.display = gone.includes(i) ? "none" : ""));
      for (const [t, l] of lines) {
        l.style.display = t.some((i) => gone.includes(i)) ? "none" : "";
        if (l.style.display) continue;
        const ends = t.map((i) => q[i]).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
        for (const [k, x] of Object.entries({ x1: ends[0][0], y1: ends[0][1], x2: ends[2][0], y2: ends[2][1] })) l.setAttribute(k, f1(x));
      }
      three.setAttribute("d", list.length ? `M${list[0].map((i) => q[i].map(f1).join(" ")).join("L")}Z` : "");
      dots.forEach((g, i) => gone.includes(i) || g.setAttribute("transform", `translate(${q[i].map(f1).join(" ")})`));
      bars.forEach((b, k) => ((b.querySelector("input").value = v[k]), (b.querySelector("output").textContent = X.share(v[k]))));
      says.textContent = (gone.length ? `The point ${gone[0] + 1} has run away to infinity. So this is no picture of thirteen points.` : X.tableWords(list) + (list.length ? ` ${list.length === 1 ? "It" : "One of them"} belongs to the points ${list[0].map((i) => i + 1).join(", ").replace(/, (\d+)$/, " and $1")}.` : "")) + X.unseen(q, gone, [-20, -25, 660, 560]);
    };
    bars.forEach((b) => b.append(el("<output></output>")));
    box.append(side(...bars, says, buttons([["First picture", () => ((v = [...X.one]), draw())], ["Second picture", () => ((v = [...X.two]), draw())]])));
    draw();
  },
};
