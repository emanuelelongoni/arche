// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const signed = (x) => String(x).replace("-", "−");
const seg = (parent, [p, q], cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, parent);
const poly = (parent, list, cls) => S("polygon", { points: list.map((p) => p.map((v) => v.toFixed(1)).join()).join(" "), class: cls }, parent);
/** An arrow head on the way from p to q; `f` says how far. */
const head = (parent, p, q, cls, f = 0.5, size = 9) => {
  const l = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1, d = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], m = [p[0] + f * (q[0] - p[0]), p[1] + f * (q[1] - p[1])];
  const at = (a, b) => `${m[0] + a * d[0] - b * d[1]} ${m[1] + a * d[1] + b * d[0]}`;
  S("path", { d: `M${at(size, 0)}L${at(-size * 0.7, size * 0.8)}L${at(-size * 0.7, -size * 0.8)}Z`, class: cls }, parent);
};
const show = (x) => (Math.abs(x) < 0.005 ? "0" : signed(Number.isInteger(+x.toFixed(6)) ? +x.toFixed(6) : x.toFixed(2)));

/** A strip about a segment, so that a thin line can be pressed. */
const wide = (svg, [[a, b], [c, d]], w, name) => {
  const l = Math.hypot(c - a, d - b), x = ((b - d) / l) * (w / 2), y = ((c - a) / l) * (w / 2);
  return poly(svg, [[a + x, b + y], [c + x, d + y], [c - x, d - y], [a - x, b - y]], name);
};

/** Draw again, and give the focus back to the thing with the same name. */
const keep = (svg, redraw) => {
  const now = svg.contains(focused(svg)) && focused(svg), name = now && now.getAttribute("aria-label");
  const same = () => [...svg.querySelectorAll("[aria-label]")].filter((n) => n.getAttribute("aria-label") === name);
  const which = name ? same().indexOf(now) : -1; // a glued edge is drawn twice, with one name
  redraw();
  if (name) same()[which]?.focus({ preventScroll: true });
};

export const pieces = {
  cells(box) {
    const { w, h, holes } = X.sheet, K = 62, svg = picture(box, `-12 -12 ${w * K + 24} ${h * K + 24}`, "A sheet of squares with two holes, and a thread on it"), says = line();
    const STARTS = { both: X.loop(1, 1, 8, 5), one: X.loop(1, 1, 4, 4), spot: X.loop(3, 0, 6, 2) };
    let thread, start, pressed;
    const cells = S("g", {}, svg), top = S("g", {}, svg);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      const gone = holes.includes(`${x} ${y}`), r = S("rect", { x: x * K, y: y * K, width: K, height: K, class: gone ? "cells__gone" : "cells__one" }, cells);
      if (!gone) press(r, `Face ${x + 1}, ${y + 1}`, () => ((thread = X.add(thread, X.rimOf(x, y))), pressed++, draw()));
    }
    const draw = () => {
      top.replaceChildren();
      for (const e of thread) {
        const [k, x, y] = e.split(" "), a = +x, b = +y;
        seg(top, [[a * K, b * K], k === "h" ? [(a + 1) * K, b * K] : [a * K, (b + 1) * K]], "cells__thread");
      }
      const [l, r] = X.about(thread), n = thread.size;
      says.textContent = n === 0 ? "The thread has vanished. So it was the rim of the faces that you pressed an odd number of times." : `${n} edges. The thread goes about ${l && r ? "both holes" : l ? "the left hole only" : r ? "the right hole only" : "no hole"}.${pressed ? " Pressing has not changed that." : ""}`;
    };
    const load = (k) => ((start = k), (thread = new Set(STARTS[k])), (pressed = 0), draw());
    const pick = choice([["both", "Round both"], ["one", "Round one"], ["spot", "Round no hole"]], "both", load);
    box.append(says, pick, buttons([["Begin again", () => load(start)]]));
    load("both");
  },

  build(box) {
    let net, E, F, key = "torus";
    const svg = picture(box, "-200 -215 400 400", "A net that is built piece by piece"), says = line(), sum = el('<p class="account" aria-live="polite"></p>');
    const count = () => X.account(net.V, [...E].map((i) => net.edges[i]), [...F].map((i) => net.faces[i]));
    const putEdge = (i) => {
      const a = count();
      E.add(i);
      return count().p < a.p ? "The edge joins two pieces." : "The edge closes a round and makes a hole.";
    };
    const putFace = (i) => {
      const missing = net.faces[i].filter((e, k, all) => !E.has(e) && all.indexOf(e) === k);
      missing.forEach(putEdge);
      const a = count();
      F.add(i);
      return `${missing.length ? `First ${missing.length === 1 ? "its last edge comes" : `its ${missing.length} missing edges come`} in. ` : ""}${count().h < a.h ? "The face fills a hole." : "The rim of the face was a rim already. The face closes a skin."}`;
    };
    const act = (text) => keep(svg, () => draw(text)), there = () => act("This piece is there already.");
    const draw = (text) => {
      svg.replaceChildren();
      const all = key === "ball" ? [S("rect", { x: -200, y: -215, width: 400, height: 400, class: F.has(0) ? "build__face build__face--on" : "build__face" }, svg)] : [];
      net.draw.faces.forEach((f, i) => {
        const node = f ? poly(svg, f, F.has(i) ? "build__face build__face--on" : "build__face") : all[0];
        press(node, f ? `Face ${i + 1}` : "The face outside", () => (F.has(i) ? there() : act(putFace(i))));
      });
      net.draw.edges.forEach((list, i) => list.forEach((e) => {
        seg(svg, e, E.has(i) ? "build__edge build__edge--on" : "build__edge");
        press(wide(svg, e, 18, "build__wide"), `Edge ${i + 1}`, () => (E.has(i) ? there() : act(putEdge(i))));
      }));
      net.draw.corners.forEach((list) => list.forEach(([x, y]) => S("circle", { cx: x, cy: y, r: 6, class: "build__corner" }, svg)));
      const { p, h, c } = count(), v = net.V - E.size + F.size;
      sum.innerHTML = `<span><b>${p}</b> ${p === 1 ? "piece" : "pieces"}</span><span><b>${h}</b> ${h === 1 ? "hole" : "holes"}</span><span><b>${c}</b> ${c === 1 ? "independent skin" : "independent skins"}</span>`;
      says.textContent = `${text} ${`${net.V} − ${E.size} + ${F.size} = ${signed(v)}`.replace(/ /g, "\u00a0")} ${`= ${p} − ${h} + ${c}.`.replace(/ /g, "\u00a0")}`;
      tools.children[0].disabled = E.size === net.edges.length && F.size === net.faces.length;
    };
    const next = () => {
      const e = net.edges.map((_, i) => i).filter((i) => !E.has(i)), f = net.faces.map((_, i) => i).filter((i) => !F.has(i) && net.faces[i].every((x) => E.has(x))), all = [...e.map((i) => [putEdge, i]), ...f.map((i) => [putFace, i])];
      const [go, i] = all[Math.floor(Math.random() * all.length)];
      act(go(i));
    };
    const tools = buttons([["Any next piece", next], ["Begin again", () => load(key)]]);
    const load = (k) => ((key = k), (net = X.nets[k]), (E = new Set()), (F = new Set()), draw(k === "ball" ? "Only the corners are there. The outside is a face, too." : "Only the corners are there. Opposite sides of the square are glued" + (k === "klein" ? ", left and right with a twist." : ".")));
    box.append(side(sum, says, choice([["torus", "Torus"], ["ball", "Ball"], ["klein", "Klein bottle"]], key, load), tools));
    load(key);
  },

  fence(box) {
    const K = 92, at = ([x, y]) => [x * K, y * K], svg = picture(box, "-62 -52 716 422", "Sensors in a forest with a fence"), says = line(), f = X.fence.length;
    let on = X.inner.map(() => true), discs = false;
    const base = S("g", {}, svg), dots = S("g", {}, svg);
    const nodes = X.inner.map((p, i) => {
      const [x, y] = at(p), g = S("g", { class: "fence__sensor" }, dots);
      S("circle", { cx: x, cy: y, r: 22, class: "grip__far" }, g);
      S("circle", { cx: x, cy: y, r: 9, class: "fence__dot" }, g);
      press(g, `Sensor ${i + 1}`, () => ((on[i] = !on[i]), draw()));
      return g;
    });
    X.fence.forEach((p) => S("circle", { cx: at(p)[0], cy: at(p)[1], r: 7, class: "fence__post" }, dots));
    const draw = () => {
      const pts = [...X.fence, ...X.inner.filter((_, i) => on[i])], { edges, patch } = X.watch(pts, f), gap = X.unwatched(pts, X.fence);
      base.replaceChildren();
      if (discs) pts.forEach((p) => S("circle", { cx: at(p)[0], cy: at(p)[1], r: K, class: "fence__disc" }, base));
      for (const t of patch ?? []) poly(base, t.map((i) => at(pts[i])), "fence__tri");
      for (const [a, b] of edges) seg(base, [at(pts[a]), at(pts[b])], "fence__line");
      poly(base, X.fence.map(at), "fence__rim");
      if (gap && discs) S("circle", { cx: at(gap)[0], cy: at(gap)[1], r: 12, class: "fence__gap" }, base);
      nodes.forEach((g, i) => (g.classList.toggle("fence__sensor--off", !on[i]), g.setAttribute("aria-pressed", on[i])));
      const n = on.filter(Boolean).length;
      says.textContent = `${many(n, "sensor", "sensors")} inside. ${patch ? `The fence is the rim of ${patch.length} triangles, so every place is watched.` : gap ? "The fence is no rim, and there is a place that nobody watches." : "The fence is no rim, so the list proves nothing. A test at many places has found none that is unwatched."}`;
    };
    box.append(says, buttons([["Show what they see", (e) => ((discs = !discs), e.currentTarget.setAttribute("aria-pressed", discs), draw())], ["All on", () => ((on = on.map(() => true)), draw())], ["All off", () => ((on = on.map(() => false)), draw())]]));
    draw();
  },

  scores(box) {
    const edges = [[0, 1], [1, 2], [2, 0], [0, 3], [3, 1], [2, 3]], N = "ABCD", at = [[0, -165], [165, 110], [-165, 110], [0, 18]];
    let v = [3, 2, 1, 2, 0, -1], now = 0;
    const svg = picture(box, "-215 -215 430 380", "Four teams and the results of their six games"), bars = picture(box, "0 0 430 380", "The heights of the four teams"), says = line();
    const draw = () => {
      const { heights, round } = X.split(4, edges, v);
      svg.replaceChildren(), bars.replaceChildren();
      edges.forEach(([a, b], i) => {
        const g = S("g", { class: i === now ? "scores__game scores__game--on" : "scores__game" }, svg), [p, q] = v[i] >= 0 ? [at[a], at[b]] : [at[b], at[a]], m = [(at[a][0] + at[b][0]) / 2, (at[a][1] + at[b][1]) / 2];
        seg(g, [p, q], "scores__line");
        if (v[i]) head(g, p, q, "scores__tip", 0.72, 11);
        S("circle", { cx: m[0], cy: m[1], r: 20, class: "scores__tag" }, g);
        S("text", { x: m[0], y: m[1] + 7, class: "scores__num" }, g).textContent = Math.abs(v[i]);
        press(g, `Game ${N[a]} against ${N[b]}`, () => ((now = i), sync(), keep(svg, draw)));
      });
      at.forEach(([x, y], i) => (S("circle", { cx: x, cy: y, r: 22, class: "scores__team" }, svg), (S("text", { x, y: y + 8, class: "scores__name" }, svg).textContent = N[i])));
      const y0 = 190, k = 26;
      seg(bars, [[20, y0], [410, y0]], "axis");
      heights.forEach((t, i) => {
        const x = 50 + i * 95, y = y0 - t * k;
        S("rect", { x, y: Math.min(y, y0), width: 46, height: Math.abs(t * k), class: "scores__bar" }, bars);
        S("text", { x: x + 23, y: t >= 0 ? y - 12 : y + 28, class: "scores__num" }, bars).textContent = show(t);
        S("text", { x: x + 23, y: 370, class: "scores__num scores__under" }, bars).textContent = N[i];
      });
      const [a, b] = edges[now], big = Math.max(...round.map(Math.abs)), fit = heights[a] - heights[b], s0 = v[now] >= 0 ? 1 : -1, win = v[now] >= 0 ? [a, b] : [b, a];
      says.textContent = `${v[now] ? `${N[win[0]]} has beaten ${N[win[1]]} by ${Math.abs(v[now])}.` : `${N[a]} against ${N[b]} was a draw.`} ${big < 1e-9 ? "All results come from heights." : `By the heights ${N[win[0]]} should ${Math.abs(fit) < 0.005 ? "draw" : `${fit * s0 > 0 ? "win" : "lose"} by ${show(Math.abs(fit))}`}. The rest, ${show(round[now] * s0)}, belongs to the round.`}`;
    };
    const s = slider("Change the result", -6, 6, 1, v[0], (x) => ((v[now] = x), draw())), sync = () => (s.querySelector("input").value = v[now]);
    const load = (list) => ((v = [...list]), sync(), draw());
    box.append(side(says, s, buttons([["Only a circle", () => load([2, 2, 2, 0, 0, 0])], ["Only heights", () => load([1, 2, -3, 4, -3, 1])], ["As before", () => load([3, 2, 1, 2, 0, -1])]])));
    draw();
  },

  twice(box) {
    const { w, h } = X.strip, K = 116, svg = picture(box, `-34 -30 ${w * K + 68} ${h * K + 60}`, "A band of ten squares whose right side is glued to its left side upside down"), says = line();
    let n = Array(w * h).fill(0);
    const base = S("g", {}, svg), top = S("g", { class: "twice__top" }, svg);
    const cells = n.map((_, i) => {
      const x = (i % w) * K, y = Math.floor(i / w) * K, g = S("g", {}, base);
      S("rect", { x, y, width: K, height: K, class: "twice__cell" }, g);
      S("text", { x: x + K / 2, y: y + K / 2 + 12, class: "twice__turn" }, g);
      press(g, `Square ${i + 1}`, () => ((n[i] = n[i] === 0 ? 1 : n[i] === 1 ? -1 : 0), draw()));
      return g;
    });
    const draw = () => {
      top.replaceChildren();
      const R = X.bandRim(n);
      cells.forEach((g, i) => (g.classList.toggle("twice__on", n[i] !== 0), (g.lastChild.textContent = ["↻", "", "↺"][n[i] + 1])));
      for (const s of [0, w]) seg(top, [[s * K, 0], [s * K, h * K]], "twice__seam"), head(top, ...(s ? [[s * K, h * K], [s * K, 0]] : [[0, 0], [0, h * K]]), "twice__seamtip", 0.5, 10);
      const at = (k) => {
        const [t, x, y] = k.split(" "), a = +x, b = +y;
        return t === "h" ? [[[a * K, b * K], [(a + 1) * K, b * K]]] : a ? [[[a * K, b * K], [a * K, (b + 1) * K]]] : [[[0, b * K], [0, (b + 1) * K]], [[w * K, (h - b) * K], [w * K, (h - 1 - b) * K]]];
      };
      let edge = 0, middle = 0, cross = 0;
      for (const k in R) {
        // turning against the clock is the opposite of the direction in which the rim is listed
        const v = -R[k];
        if (!v) continue;
        k[0] === "v" ? cross++ : k.endsWith("1") ? middle++ : edge++;
        for (const [p, q] of at(k)) {
          const l = v > 0 ? [p, q] : [q, p], g = S("g", { class: Math.abs(v) > 1 ? "twice__rim twice__rim--two" : "twice__rim" }, top);
          seg(g, l, "twice__line");
          head(g, l[0], l[1], "twice__tip", 0.5, 13);
        }
      }
      const all = n.every(Boolean), done = all && !cross && middle === w;
      says.textContent = done ? "The rim runs once along the edge, and twice along the middle line." : n.every((x) => !x) ? "No square counts. The rim is empty." : cross ? `The rim still runs across the band, along ${many(cross, "edge", "edges")}.` : "The rim does not run across the band any more.";
    };
    box.append(says, buttons([["All against the clock", () => ((n = n.map(() => 1)), draw())], ["Empty", () => ((n = n.map(() => 0)), draw())]]));
    draw();
  },

  link(box) {
    let over = [true, false, true, false, true, false];
    const svg = picture(box, "-235 -225 470 450", "A violet and a gold closed thread that cross each other six times"), says = line();
    const path = (f, a, b) => `M${Array.from({ length: 181 }, (_, i) => f(a + ((b - a) * i) / 180).map((v) => v.toFixed(1)).join(" ")).join("L")}`, T = 2 * Math.PI;
    const draw = () => {
      svg.replaceChildren();
      const threads = [[X.first, "link__a"], [X.second, "link__b"]];
      for (const [f, cls] of threads) S("path", { d: path(f, 0, T), class: `link__thread ${cls}` }, svg);
      X.crossings.forEach((c, i) => {
        const [f, cls] = threads[over[i] ? 0 : 1], d = f === X.first ? 0.17 : 0.13;
        S("path", { d: path(f, c.t - d, c.t + d), class: "link__gap" }, svg);
        S("path", { d: path(f, c.t - d - 0.02, c.t + d + 0.02), class: `link__thread ${cls}` }, svg);
      });
      for (const [f, cls] of threads) for (const t of f === X.first ? [T / 3, 0.86 * T] : [T / 3, (2 * T) / 3]) head(svg, f(t - 0.02), f(t + 0.02), `${cls}tip`, 0.5, 13);
      X.crossings.forEach((c, i) => {
        const g = S("g", { class: "link__cross" }, svg);
        S("circle", { cx: c.at[0], cy: c.at[1], r: 30, class: "grip__far" }, g);
        if (over[i]) S("text", { x: c.at[0] * 0.72, y: c.at[1] * 0.72 + 9, class: "link__sign" }, g).textContent = c.sign > 0 ? "+1" : "−1";
        press(g, `Crossing ${i + 1}`, () => ((over[i] = !over[i]), keep(svg, draw)));
      });
      const L = X.linking(over), M = X.crossings.reduce((s, c, i) => s - (over[i] ? 0 : c.sign), 0);
      says.textContent = `The linking number is ${signed(L)}.${L ? " The two threads cannot be pulled apart." : ""} Counted at the other crossings, where the gold thread is above, the sum is ${signed(M)} too.`;
    };
    const set = (f) => ((over = X.crossings.map(f)), draw());
    box.append(side(says, buttons([["Violet always above", () => set(() => true)], ["Above by turns", () => set((_, i) => i % 2 === 0)]])));
    draw();
  },

  cloud(box) {
    let key = "ring", t = 0.4, data;
    const svg = picture(box, "-200 -190 400 380", "A cloud of points with the net for the chosen distance"), chart = picture(box, "0 0 430 380", "One bar for each hole"), says = line(), K = 145, MAX = 2.2;
    const x = (v) => 14 + (Math.min(v, MAX) / MAX) * 400;
    const draw = () => {
      const P = X.clouds[key], at = P.map(([a, b]) => [a * K, -b * K]), near = (i, j) => X.dist(P[i], P[j]) <= t + 1e-9;
      svg.replaceChildren(), chart.replaceChildren();
      const E = [], F = [];
      P.forEach((_, i) => P.slice(0, i).forEach((_, j) => near(i, j) && (E.push([j, i]), P.slice(0, j).forEach((_, k) => near(i, k) && near(j, k) && F.push([k, j, i])))));
      for (const f of F) poly(svg, f.map((i) => at[i]), "cloud__face");
      for (const [a, b] of E) seg(svg, [at[a], at[b]], "cloud__edge");
      for (const [a, b] of at) S("circle", { cx: a, cy: b, r: 6, class: "cloud__dot" }, svg);
      const n = data.bars.length, step = Math.min(30, 290 / Math.max(1, n));
      data.bars.forEach(([a, b], i) => S("rect", { x: x(a), y: 24 + i * step, width: Math.max(2, x(b) - x(a)), height: Math.max(4, step * 0.55), class: a <= t + 1e-9 && t + 1e-9 < b ? "cloud__bar cloud__bar--on" : "cloud__bar" }, chart));
      seg(chart, [[14, 335], [414, 335]], "axis");
      for (const v of [0, 0.5, 1, 1.5, 2]) S("text", { x: x(v), y: 364, class: "small cloud__mark" }, chart).textContent = v;
      seg(chart, [[x(t), 8], [x(t), 335]], "cloud__now");
      const holes = data.bars.filter(([a, b]) => a <= t + 1e-9 && t + 1e-9 < b).length;
      const { p } = X.account(P.length, E, []);
      says.textContent = `At the distance ${t.toFixed(2)} there ${p === 1 ? "is" : "are"} ${many(p, "piece", "pieces")} and ${many(holes, "hole", "holes")}. The net has ${many(E.length, "edge", "edges")} and ${many(F.length, "face", "faces")}.`;
    };
    const load = (k) => ((key = k), (data = X.bars(X.clouds[k])), draw());
    box.append(side(says, slider("Distance", 0, 2.2, 0.01, t, (v) => ((t = v), draw())), choice([["ring", "A ring"], ["eight", "Two rings"], ["hexagon", "Hexagon"], ["dust", "By chance"]], key, load)));
    load(key);
  },
};
