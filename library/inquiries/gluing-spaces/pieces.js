// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip } from "../draw.js";
import * as X from "./math.js";

const HUES = ["#0b6e99", "#c78500", "#9c2f00", "#2d7a3e", "#6b4fa0", "#b3437a", "#56606b", "#0f1720"];
const canvas = (w, h, label) => {
  const cv = el(`<canvas width="${w}" height="${h}" role="img" aria-label="${label}"></canvas>`);
  return [cv, cv.getContext("2d")];
};
const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const shade = (hex, k) => `rgb(${[1, 3, 5].map((i) => Math.round(255 + (parseInt(hex.slice(i, i + 2), 16) - 255) * k)).join()})`;
/** An arrow head in the middle of the way from p to q; `twice` for the second pair of sides. */
const tip = (svg, p, q, cls, twice) => {
  const l = Math.hypot(q[0] - p[0], q[1] - p[1]), d = [(q[0] - p[0]) / l, (q[1] - p[1]) / l], m = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
  for (const k of twice ? [-8, 8] : [0]) {
    const at = (a, b) => `${m[0] + (a + k) * d[0] - b * d[1]} ${m[1] + (a + k) * d[1] + b * d[0]}`;
    S("path", { d: `M${at(10, 0)}L${at(-7, 8)}L${at(-7, -8)}Z`, class: cls }, svg);
  }
};
/** A view that can be turned by dragging. It gives a function from space to [x, y, depth]. */
const turning = (node, view, draw) => {
  let from = null;
  node.style.touchAction = "pan-y";
  node.classList.add("turns");
  node.addEventListener("pointerdown", (e) => ((from = [e.clientX, e.clientY]), node.setPointerCapture?.(e.pointerId)));
  node.addEventListener("pointermove", (e) => {
    if (!from) return;
    view.a += (e.clientX - from[0]) / 120;
    view.b = Math.max(0.05, Math.min(1.5, view.b + (e.clientY - from[1]) / 160));
    from = [e.clientX, e.clientY];
    draw();
  });
  for (const t of ["pointerup", "pointercancel"]) node.addEventListener(t, () => (from = null));
  return ([x, y, z]) => {
    const u = x * Math.cos(view.a) - y * Math.sin(view.a), v = x * Math.sin(view.a) + y * Math.cos(view.a);
    return [u, -v * Math.sin(view.b) - z * Math.cos(view.b), z * Math.sin(view.b) - v * Math.cos(view.b)];
  };
};
/** Draw small faces from the back to the front: { p: corners in space, hue, line }. */
const paint = (c, faces, eye, [x0, y0, k], alpha = 1) => {
  const seen = faces.map((f) => {
    const q = f.p.map(eye), a = q[1].map((v, i) => v - q[0][i]), b = q[q.length - 1].map((v, i) => v - q[0][i]);
    const n = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], l = Math.hypot(...n) || 1;
    return { q, f, light: 0.52 + 0.48 * Math.abs((0.25 * n[0] - 0.45 * n[1] + 0.86 * n[2]) / l), far: q.reduce((s, p) => s + p[2], 0) / q.length };
  });
  seen.sort((s, t) => s.far - t.far);
  for (const { q, f, light } of seen) {
    c.beginPath();
    q.forEach((p, i) => c[i ? "lineTo" : "moveTo"](x0 + k * p[0], y0 + k * p[1]));
    c.closePath();
    c.globalAlpha = alpha;
    c.fillStyle = c.strokeStyle = shade(f.hue, light);
    c.lineWidth = 1;
    c.fill(), c.stroke();
  }
  c.globalAlpha = 1;
};
const white = (c, cv) => ((c.fillStyle = "#fff"), c.fillRect(0, 0, cv.width, cv.height));

export const pieces = {
  strip(box) {
    let h = 1 / 3, flip = true;
    const [cv, c] = canvas(1200, 640, "The band in space, coloured by the pieces that the cut leaves"), says = line(), hue = [HUES[0], "#f0a400"], view = { a: 0.5, b: 0.62 };
    const svg = picture(box, "-74 -14 748 188", "The strip before it was glued");
    const eye = turning(cv, view, () => draw());
    const draw = () => {
      const P = X.parts(h, flip), faces = [], n = 96;
      P.forEach((part, i) => part.layers.forEach(([lo, hi]) => {
        const a = lo + (lo > 0 ? 0.012 : 0), b = Math.max(a + 0.002, hi - (hi < 1 ? 0.012 : 0)), m = Math.max(1, Math.round((b - a) * 8));
        for (let u = 0; u < n; u++) for (let v = 0; v < m; v++) {
          const at = (x, y) => X.band(x / n, a + ((b - a) * y) / m, flip);
          faces.push({ p: [at(u, v), at(u + 1, v), at(u + 1, v + 1), at(u, v + 1)], hue: hue[i] });
        }
      }));
      white(c, cv);
      paint(c, faces, eye, [600, 322, 282]);
      svg.replaceChildren();
      P.forEach((part, i) => part.layers.forEach(([lo, hi]) => S("rect", { x: 0, y: 160 * (1 - hi), width: 600, height: 160 * (hi - lo), fill: hue[i] }, svg)));
      const cuts = flip ? [h, 1 - h] : [h];
      for (const y of cuts) S("line", { x1: 0, x2: 600, y1: 160 * (1 - y), y2: 160 * (1 - y), class: "cut" }, svg);
      for (const [x, up] of [[0, true], [600, !flip]]) {
        S("line", { x1: x, x2: x, y1: 0, y2: 160, class: "seam" }, svg);
        tip(svg, up ? [x, 160] : [x, 0], up ? [x, 0] : [x, 160], "seam__tip");
      }
      S("text", { x: -14, y: 160 * (1 - h) + 6, class: "small end" }, svg).textContent = h.toFixed(2);
      S("text", { x: 616, y: 160 * (flip ? h : 1 - h) + 6, class: "small" }, svg).textContent = h.toFixed(2);
      const long = (p) => `${p.rounds === 1 ? "one round" : "two rounds"} long and ${p.width.toFixed(2)} wide`;
      says.textContent = P.length === 1 ? `The cut closes after one round. One piece is left, ${long(P[0])}.` : `The cut closes after ${flip ? "two rounds" : "one round"}. Two pieces are left. One is ${long(P[0])}, the other is ${long(P[1])}.`;
    };
    box.prepend(cv);
    box.append(says, choice([[false, "No twist"], [true, "Half a twist"]], true, (v) => ((flip = v), draw())), slider("Height of the cut", 0.05, 0.95, 0.01, 0.33, (v) => ((h = Math.abs(v - 0.33) < 0.004 ? 1 / 3 : v), draw())));
    draw();
  },

  screen(box) {
    let rule = "torus", at = [0.6, 0.45, 1, 1], last = null, trail = [[]], out = [];
    const W = 400, svg = picture(box, "-34 -34 468 468", "A square screen with a flag"), says = line(), id = "screen-clip";
    S("rect", { width: W, height: W }, S("clipPath", { id }, S("defs", {}, svg)));
    S("rect", { width: W, height: W, class: "room" }, svg);
    const inside = S("g", { "clip-path": `url(#${id})` }, svg), rim = S("g", {}, svg);
    const flag = [[-0.055, 0.1], [-0.055, -0.1], [-0.03, -0.1], [-0.03, -0.01], [0.075, 0.045], [-0.03, 0.1]];
    const show = ([x, y]) => [x * W, (1 - y) * W];
    /** All places at which a part of the flag may be seen. */
    const copies = () => {
      const [x, y, sx, sy] = at, list = [], up = X.rules[rule][0];
      for (const i of [-1, 0, 1]) for (const j of [-1, 0, 1]) list.push(i && up ? [x + i, 1 - y + j, sx, -sy] : [x + i, y + j, sx, sy]);
      return list;
    };
    const g = grip(svg, {
      cls: "grip--flag", step: 16, label: () => `Flag, ${Math.round(at[0] * 100)} from the left, ${Math.round(at[1] * 100)} from below`, at: () => show(at),
      to: (p) => {
        const o = last ?? show(at), next = X.wrap([at[0] + (p[0] - o[0]) / W, at[1] - (p[1] - o[1]) / W, at[2], at[3]], rule);
        last = p;
        at = next.at;
        if (next.crossed.length) (out = next.crossed), trail.push([]);
        trail.at(-1).push(show(at));
        if (trail.length > 8) trail.shift();
        draw();
      },
    });
    g.addEventListener("pointerdown", () => (last = null));
    g.addEventListener("keydown", () => (last = null), true);
    const back = { right: "left", left: "right", top: "bottom", bottom: "top" }, where = { right: "on the right", left: "on the left", top: "at the top", bottom: "at the bottom" };
    const draw = () => {
      inside.replaceChildren(), rim.replaceChildren();
      for (const t of trail) if (t.length > 1) S("polyline", { points: t.map((p) => p.map((v) => v.toFixed(1))).join(" "), class: "trail" }, inside);
      for (const [x, y, sx, sy] of copies()) S("polygon", { points: flag.map(([a, b]) => show([x + sx * a, y + sy * b])).join(" "), class: sx * sy < 0 ? "flag flag--mirror" : "flag" }, inside);
      const up = X.rules[rule][0];
      for (const [p, q, two] of [[[0, 0], [0, 1]], [up ? [1, 1] : [1, 0], up ? [1, 0] : [1, 1]], [[0, 0], [1, 0], true], [[0, 1], [1, 1], true]]) {
        const [a, b] = [show(p), show(q)];
        S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: two ? "seam seam--b" : "seam" }, rim);
        tip(rim, a, b, two ? "seam__tip seam__tip--b" : "seam__tip", two);
      }
      g.draw();
      const m = at[2] * at[3] < 0;
      says.textContent = `${out.length ? `The flag went out ${where[out.at(-1)]} and came in ${where[back[out.at(-1)]]}.` : "The flag has not crossed an edge yet."} ${m ? "Now it is its own mirror image." : "It is as it was at the start."}`;
    };
    const start = () => ((at = [0.6, 0.45, 1, 1]), (trail = [[]]), (out = []), (last = null), draw());
    box.append(side(says, choice([["torus", "First rule"], ["klein", "Second rule"]], rule, (v) => ((rule = v), start())), buttons([["Put it back", start]])));
    draw();
  },

  chords(box) {
    let notes = [0, 1 / 3], last = null, sound = null, trail = [[]];
    const ring = picture(box, "-215 -215 430 430", "The circle of notes"), plan = picture(box, "-72 -40 342 440", "The plan of all chords of two notes"), says = line();
    const R = 160, W = 220, H = 360, at = (x, r = R) => [r * Math.sin(2 * Math.PI * x), -r * Math.cos(2 * Math.PI * x)], NAME = ["C", "C♯", "D", "D♯", "E", "F", "F♯", "G", "G♯", "A", "A♯", "B"];
    S("circle", { r: R, class: "thin ring" }, ring);
    NAME.forEach((t, i) => {
      const [x, y] = at(i / 12, 194), a = at(i / 12, 154), b = at(i / 12, 166);
      S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "axis" }, ring);
      if (t.length === 1) S("text", { x, y: y + 6, class: "small mid" }, ring).textContent = t;
    });
    const way = S("path", { class: "way" }, ring), middle = S("circle", { r: 6, class: "dot" }, ring);
    S("rect", { width: W, height: H, class: "room" }, plan);
    const path = S("g", {}, plan);
    for (const [a, b] of [[[0, 0], [0, H]], [[W, H], [W, 0]]]) S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "seam" }, plan), tip(plan, a, b, "seam__tip");
    for (const y of [0, H]) S("line", { x1: 0, x2: W, y1: y, y2: y, class: "edge" }, plan);
    for (const [x, y, t, k] of [[0, H + 28, "0", "mid"], [W, H + 28, "½", "mid"], [W / 2, H + 28, "middle", "mid"], [-14, H + 4, "0", "end"], [-14, 6, "1", "end"], [-14, H / 2 + 5, "way", "end"]]) S("text", { x, y, class: `small ${k}` }, plan).textContent = t;
    const spot = S("circle", { r: 10, class: "dot dot--big" }, plan);
    const grips = [0, 1].map((i) => {
      const g = grip(ring, { cls: `grip--${i}`, step: 14, label: () => `Note ${i + 1}, at ${notes[i].toFixed(2)} of the octave`, at: () => at(notes[i]), to: ([x, y]) => ((notes[i] = X.mod(Math.atan2(x, -y) / (2 * Math.PI))), draw()) });
      return g;
    });
    const draw = () => {
      const [m, d] = X.chord(...notes), p = [m * 2 * W, (1 - d) * H], from = notes[0], len = X.mod(notes[1] - notes[0]);
      const steps = Array.from({ length: 61 }, (_, k) => at(from + (len * k) / 60, 126).map((v) => v.toFixed(1)).join(" "));
      way.setAttribute("d", `M${steps.join("L")}`);
      const [x, y] = at(from + len / 2, 126);
      middle.setAttribute("cx", x), middle.setAttribute("cy", y);
      spot.setAttribute("cx", p[0]), spot.setAttribute("cy", p[1]);
      if (last && Math.hypot(p[0] - last[0], p[1] - last[1]) > 90) trail.push([]);
      trail.at(-1).push(p);
      while (trail.length > 5) trail.shift();
      last = p;
      path.replaceChildren();
      for (const t of trail) if (t.length > 1) S("polyline", { points: t.map((q) => q.map((v) => v.toFixed(1))).join(" "), class: "trail" }, path);
      grips.forEach((g) => g.draw());
      says.textContent = `The chord has the middle ${Math.min(m, 0.4999).toFixed(2)} and the way ${d.toFixed(2)}.${Math.min(d, 1 - d) < 0.005 ? " Both notes are the same, so it lies on the edge." : ""}`;
    };
    const raise = () => ((notes = notes.map((x) => X.mod(x + 1 / 24))), draw());
    const hear = () => {
      sound ??= new (window.AudioContext ?? window.webkitAudioContext)();
      sound.resume();
      for (const x of notes) {
        const o = sound.createOscillator(), v = sound.createGain(), t = sound.currentTime;
        o.type = "triangle";
        o.frequency.value = 261.6 * 2 ** x;
        v.gain.setValueAtTime(0, t), v.gain.linearRampToValueAtTime(0.16, t + 0.03), v.gain.exponentialRampToValueAtTime(0.001, t + 1.4);
        o.connect(v).connect(sound.destination);
        o.start(t), o.stop(t + 1.5);
      }
    };
    box.append(side(says, buttons([["Raise both notes a little", raise], ["Exchange the notes", () => (notes.reverse(), draw())], ["Hear the chord", hear]])));
    draw();
  },

  rectangle(box) {
    let pts = [[150, 8], [95, 92], [20, 60], [-40, 138], [-150, 70], [-118, -40], [-30, -72], [40, -150], [128, -100]], found = [], k = 0.5, g, wait = 0;
    const svg = picture(box, "-215 -200 430 400", "A closed curve with a rectangle whose corners lie on it"), [cv, c] = canvas(860, 800, "The surface of all pairs of points of the curve"), says = line(), view = { a: 0.12, b: 0.5 };
    const eye = turning(cv, view, () => above()), shape = S("polygon", { class: "gold" }, svg), path = S("path", { class: "curve" }, svg), across = S("g", {}, svg);
    const grips = pts.map((_, i) => grip(svg, {
      cls: "grip--curve", step: 6, label: () => `Point ${i + 1} of the curve`, at: () => pts[i],
      to: ([x, y]) => {
        const old = pts[i];
        pts[i] = [Math.max(-190, Math.min(190, x)), Math.max(-178, Math.min(178, y))];
        const h = X.curve(pts);
        if (X.crosses(Array.from({ length: 108 }, (_, j) => h(j / 108)))) pts[i] = old;
        else load();
      },
    }));
    const load = () => {
      g = X.curve(pts);
      cancelAnimationFrame(wait);
      wait = requestAnimationFrame(() => ((found = X.rectangles(g)), draw(), above()));
      path.setAttribute("d", `M${Array.from({ length: 180 }, (_, i) => g(i / 180).map((v) => v.toFixed(1)).join(" ")).join("L")}Z`);
      grips.forEach((x) => x.draw());
    };
    const now = () => found[Math.min(found.length - 1, Math.floor(k * found.length))];
    const draw = () => {
      const r = now();
      across.replaceChildren();
      shape.setAttribute("points", r ? r.p.map((p) => p.map((v) => v.toFixed(1))).join(" ") : "");
      if (r) for (const [i, j] of [[0, 2], [1, 3]]) S("line", { x1: r.p[i][0], y1: r.p[i][1], x2: r.p[j][0], y2: r.p[j][1], class: "diagonal" }, across);
      says.textContent = r ? `The gold rectangle has sides in the ratio 1 to ${(1 / r.side).toFixed(2)}. Its two diagonals give the same point of the surface.` : "The search has found no rectangle here. It looks only at a net of points, so it may have missed one.";
    };
    const above = () => {
      const n = 54, flat = (p) => [p[0], -p[1]], P = Array.from({ length: n + 1 }, (_, i) => flat(g(i / n))), up = (i, j) => X.lift(P[i], P[j]), faces = [];
      for (let i = 0; i < n; i++) for (let j = i; j < n; j++) faces.push({ p: j === i ? [up(i, i), up(i, i + 1), up(i + 1, i + 1)] : [up(i, j), up(i + 1, j), up(i + 1, j + 1), up(i, j + 1)], hue: "#d9825a" });
      const at = [430, 590, 1.66], to = (p) => {
        const q = eye(p);
        return [at[0] + at[2] * q[0], at[1] + at[2] * q[1]];
      };
      white(c, cv);
      paint(c, faces, eye, at, 0.42);
      c.lineWidth = 6, (c.strokeStyle = "#0f1720"), c.beginPath();
      P.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...to([...p, 0])));
      c.stroke();
      const dot = (p, r, fill) => (c.beginPath(), c.arc(...to(p), r, 0, 7), (c.fillStyle = fill), c.fill());
      for (const r of found) dot(X.lift(flat(r.p[0]), flat(r.p[2])), 4.5, "#b97f00");
      const r = now();
      if (!r) return;
      const m = X.lift(flat(r.p[0]), flat(r.p[2])), a = to([m[0], m[1], 0]), b = to(m);
      (c.strokeStyle = "#0f1720"), (c.lineWidth = 2.5), c.beginPath(), c.moveTo(...a), c.lineTo(...b), c.stroke();
      dot(m, 14, "#0f1720"), dot(m, 10, "#ffb000");
    };
    box.append(cv, side(says, slider("Go through those found", 0, 1, 0.005, 0.5, (v) => ((k = v), draw(), above()))));
    g = X.curve(pts);
    found = X.rectangles(g);
    load(), draw(), above();
  },

  cutpaste(box) {
    const START = [["abcabc", [1, 2, 3, 1, 2, 3]], ["abab⁻¹", [1, 2, 1, -2]], ["aba⁻¹b⁻¹cc", [1, 2, -1, -2, 3, 3]], ["abcda⁻¹b⁻¹c⁻¹d⁻¹", [1, 2, 3, 4, -1, -2, -3, -4]]];
    let parts, first, past, cutLetter;
    const svg = picture(box, "0 0 700 400", "A polygon whose sides are glued in pairs"), says = line(), read = el('<p class="word" aria-live="polite"></p>');
    const L = (x) => "abcdefgh"[Math.abs(x) - 1], word = (w) => w.map((x) => `<i>${L(x)}</i>${x < 0 ? "<sup>−1</sup>" : ""}`).join(" ");
    const shared = (a) => parts.length === 2 && parts.every((w) => w.filter((x) => Math.abs(x) === a).length === 1);
    const save = () => past.push([parts, cutLetter]);
    const corner = (i) => {
      if (parts.length > 1) return;
      const n = parts[0].length;
      if (first === null || first === i) return (first = first === i ? null : i), draw();
      if ((i - first + n) % n === 1 || (first - i + n) % n === 1) return (first = i), draw("These two corners are joined by a side already. Press a second corner farther away.");
      save();
      cutLetter = 1 + [...Array(8).keys()].find((k) => !parts[0].some((x) => Math.abs(x) === k + 1));
      parts = X.cut(parts[0], first, i, cutLetter);
      first = null;
      draw();
    };
    const glue = (a) => {
      if (!shared(a)) return;
      save();
      const undone = a === cutLetter;
      parts = [X.paste(parts[0], parts[1], a)];
      draw(undone ? "You have glued the cut again, so nothing has changed." : "");
    };
    const polygon = (w, cx, r, classes, cuttable) => {
      const n = w.length, at = (i) => (n === 2 ? [cx + (i % 2 ? r : -r), 200] : [cx + r * Math.sin((2 * Math.PI * (i - 0.5)) / n), 200 - r * Math.cos((2 * Math.PI * (i - 0.5)) / n)]);
      const bow = (i) => (n === 2 ? 0.55 * r : 0), pathOf = (i) => {
        const [p, q] = [at(i), at(i + 1)];
        return n === 2 ? `${p.join(" ")}Q${cx} ${200 + (i ? 1 : -1) * 2 * bow(i)} ${q.join(" ")}` : `${p.join(" ")}L${q.join(" ")}`;
      };
      S("path", { d: `M${w.map((_, i) => pathOf(i)).join("L")}Z`, class: "sheet" }, svg);
      w.forEach((x, i) => {
        const hue = HUES[Math.abs(x) - 1], g = S("g", { class: "edgy" }, svg), [p, q] = [at(i), at(i + 1)], m = n === 2 ? [cx, 200 + (i ? 1 : -1) * bow(i)] : [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2], l = Math.hypot(m[0] - cx, m[1] - 200);
        g.style.setProperty("--hue", hue);
        S("path", { d: `M${pathOf(i)}`, class: Math.abs(x) === cutLetter && parts.length === 2 ? "rim rim--cut" : "rim" }, g);
        const t = x > 0 ? [p, q] : [q, p], d = [t[1][0] - t[0][0], t[1][1] - t[0][1]];
        tip(g, [m[0] - d[0] / 2, m[1] - d[1] / 2], [m[0] + d[0] / 2, m[1] + d[1] / 2], "rim__tip");
        const far = (l + 27) / l, place = [cx + (m[0] - cx) * far, 200 + (m[1] - 200) * far];
        S("circle", { cx: place[0], cy: place[1], r: 19, class: shared(Math.abs(x)) ? "tag tag--live" : "tag" }, g);
        S("text", { x: place[0], y: place[1] + 7, class: "tag__in" }, g).textContent = L(x);
        if (shared(Math.abs(x))) press(g, `Glue the two parts along ${L(x)}`, () => glue(Math.abs(x)));
      });
      w.forEach((_, i) => {
        const [x, y] = at(i), g = S("g", { class: `vertex${first === i && cuttable ? " vertex--on" : ""}` }, svg);
        S("circle", { cx: x, cy: y, r: 24, class: "grip__far" }, g);
        S("circle", { cx: x, cy: y, r: 12, class: "vertex__dot" }, g);
        if (classes) S("text", { x, y: y + 5, class: "vertex__in" }, g).textContent = classes[i];
        if (cuttable) press(g, `Corner ${i + 1}, of the kind ${classes[i]}`, () => corner(i));
      });
    };
    const kindOf = (w) => {
      const [n, what] = X.kind(w), t = ["no", "one", "two", "three", "four"][n];
      return n ? `a ball with ${t} ${what}${n > 1 ? "s" : ""}` : "a ball";
    };
    const draw = (note = "") => {
      svg.replaceChildren();
      const w = parts[0];
      if (parts.length === 1) {
        const c = X.corners(w), pair = w.length > 2 && X.strike(w).length < w.length, neat = w.every((x, i) => Math.abs(x) === Math.abs(w[(i + 1) % w.length]) || Math.abs(x) === Math.abs(w.at(i - 1)));
        polygon(w, 350, 140, X.classes(w), w.length > 3);
        read.innerHTML = word(w);
        says.textContent = `${note ? note + " " : ""}Corners ${c}, sides ${w.length / 2}, so the number is ${c} − ${w.length / 2} + 1 = ${String(X.number(w)).replace("-", "−")}.${neat ? ` Now all pairs are neighbours: ${kindOf(w)}.` : ""}`;
        tools.children[0].disabled = !pair;
      } else {
        parts.forEach((p, i) => polygon(p, i ? 525 : 175, 112, null, false));
        read.innerHTML = parts.map(word).join('<span class="and">and</span>');
        says.textContent = "Two parts, and the cut is a new letter. Press a letter that lies in both parts, and they are glued along it.";
        tools.children[0].disabled = true;
      }
      tools.children[1].disabled = !past.length;
    };
    const tools = buttons([["Strike out neighbours <i>x x</i><sup>−1</sup>".replace(/<[^>]*>/g, "").replace("−1", "⁻¹"), () => (save(), (parts = [X.strike(parts[0])]), (first = null), draw())], ["One step back", () => (([parts, cutLetter] = past.pop()), (first = null), draw())]]);
    const load = (i) => ((parts = [START[i][1]]), (first = null), (past = []), (cutLetter = null), draw());
    box.append(read, says, tools, choice(START.map(([t], i) => [i, t]), 0, load));
    load(0);
  },

  frame(box) {
    let s = 0.9, t = -2.1, way = 1, D, trail = [[], []];
    const rad = Math.PI, K = 120, svg = picture(box, "-190 -250 540 500", "A frame of five equal rods"), map = picture(box, "-16 -34 660 372", "Two squares with holes, one for each place of the top"), says = line();
    const at = ([x, y]) => [x * K, -y * K], cell = 300, on = (i, a, b) => [i * 328 + ((X.mod(a + rad, 2 * rad) / (2 * rad)) * cell), 300 - (X.mod(b + rad, 2 * rad) / (2 * rad)) * cell];
    const rods = S("g", {}, svg), marks = S("g", {}, svg), base = S("g", {}, map), path = S("g", {}, map), spot = S("circle", { r: 9, class: "dot dot--big" }, map);
    for (const i of [0, 1]) {
      const x = i * 328;
      S("rect", { x, y: 0, width: cell, height: cell, class: "room" }, base);
      S("polygon", { points: X.rim.map(([a, b]) => [x + ((a + rad) / (2 * rad)) * cell, 300 - ((b + rad) / (2 * rad)) * cell].map((v) => v.toFixed(1))).join(" "), class: "hole" }, base);
      for (const q of [1, -1]) S("circle", { cx: on(i, (q * 2 * rad) / 3, 0)[0], cy: on(i, 0, (-q * 2 * rad) / 3)[1], r: 6, class: "hole hole--small" }, base);
      for (const [p, q, two] of [[[x, 300], [x, 0]], [[x + cell, 300], [x + cell, 0]], [[x, 300], [x + cell, 300], true], [[x, 0], [x + cell, 0], true]]) S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: two ? "seam seam--b" : "seam" }, base), tip(base, p, q, two ? "seam__tip seam__tip--b" : "seam__tip", two);
      S("text", { x: x + cell / 2, y: 330, class: "small mid" }, base).textContent = i ? "D on the right" : "D on the left";
    }
    const set = (a, b) => {
      const both = [1, -1].map((q) => X.top(a, b, q));
      if (!both[0]) return (says.textContent = "C and E would be too far apart for the last two rods."), false;
      const far = both.map((p) => (D ? Math.hypot(p[0] - D[0], p[1] - D[1]) : 0));
      (s = a), (t = b), (way = !D ? way : Math.abs(far[0] - far[1]) < 1e-9 ? way : far[0] < far[1] ? 1 : -1);
      D = way > 0 ? both[0] : both[1];
      draw();
      return true;
    };
    const grips = ["C", "E"].map((n) => grip(svg, {
      cls: `grip--${n}`, step: 14, label: () => `Hinge ${n}`, at: () => at(X.arms(s, t)[n]),
      to: ([x, y]) => (n === "C" ? set(Math.atan2(-y / K, x / K - 1), t) : set(s, Math.atan2(y / K, -x / K))),
    }));
    const draw = () => {
      const { C, E } = X.arms(s, t), P = [[0, 0], [1, 0], C, D, E].map(at), i = way > 0 ? 0 : 1, p = on(i, s, t);
      rods.replaceChildren(), marks.replaceChildren();
      P.forEach((a, j) => {
        const b = P[(j + 1) % 5];
        S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: j ? "rod" : "rod rod--nailed" }, rods);
      });
      for (const j of [0, 1, 3]) S("circle", { cx: P[j][0], cy: P[j][1], r: j < 3 ? 8 : 9, class: j < 3 ? "nail" : "nail nail--free" }, marks);
      const mid = [0, 1].map((c) => P.reduce((q, a) => q + a[c] / 5, 0));
      "ABCDE".split("").forEach((n, j) => {
        const v = [P[j][0] - mid[0], P[j][1] - mid[1]], l = Math.hypot(...v) || 1, off = j === 3 && P.some((q, i) => i !== 3 && Math.hypot(q[0] - P[3][0], q[1] - P[3][1]) < 24) ? 54 : 30;
        S("text", { x: P[j][0] + (off * v[0]) / l, y: P[j][1] + (off * v[1]) / l + 7, class: "hinge" }, marks).textContent = n;
      });
      const old = trail.at(-1).at(-1);
      if (old && Math.hypot(p[0] - old[0], p[1] - old[1]) > 60) trail.push([]);
      trail.at(-1).push(p);
      while (trail.length > 6) trail.shift();
      path.replaceChildren();
      for (const q of trail) if (q.length > 1) S("polyline", { points: q.map((v) => v.map((z) => z.toFixed(1))).join(" "), class: "trail" }, path);
      spot.setAttribute("cx", p[0]), spot.setAttribute("cy", p[1]);
      grips.forEach((g) => g.draw());
      const deg = (x) => `${Math.round((x * 180) / rad)}°`.replace("-", "−");
      says.textContent = `The names are s = ${deg(s)} and t = ${deg(t)}, and D lies on the ${way > 0 ? "left" : "right"} of the way from E to C.`;
    };
    const flip = () => ((way = -way), (D = X.top(s, t, way)), draw());
    box.append(side(says, buttons([["Flip D", flip]])));
    set(s, t);
  },

  names(box) {
    let x = 1.2, n = 4, octaves = false;
    const svg = picture(box, "-20 -72 720 150", "The half-line of frequencies with the names of one place"), ring = picture(box, "-215 -215 430 430", "The circle of notes with the same names"), says = line();
    const K = 165, at = (v, r = 165) => [r * Math.sin(2 * Math.PI * v), -r * Math.cos(2 * Math.PI * v)];
    S("line", { x1: 0, x2: 690, y1: 0, y2: 0, class: "axis axis--strong" }, svg);
    for (const k of [0, 1, 2, 3, 4]) S("text", { x: k * K, y: 58, class: "small mid" }, svg).textContent = k;
    for (const k of [1, 2, 3, 4]) S("line", { x1: k * K, x2: k * K, y1: 30, y2: 38, class: "axis axis--strong" }, svg);
    S("circle", { r: 165, class: "thin ring" }, ring);
    const marks = S("g", {}, svg), dots = S("g", {}, ring);
    const g = grip(svg, { cls: "grip--note", step: 6, label: () => `The note ${x.toFixed(2)}`, at: () => [x * K, 0], to: ([a]) => ((x = Math.max(0.3, Math.min(4, a / K))), draw()) });
    const draw = () => {
      const list = X.names(x, n, octaves);
      marks.replaceChildren(), dots.replaceChildren();
      for (const v of list) if (v * K < 690) S("line", { x1: v * K, x2: v * K, y1: -26, y2: 26, class: "mark" }, marks);
      for (const v of list) {
        const [a, b] = at(X.mod(Math.log2(v)));
        S("circle", { cx: a, cy: b, r: list.length > 90 ? 4 : 6, class: "dot dot--mid" }, dots);
      }
      const [a, b] = at(X.mod(Math.log2(x)));
      S("circle", { cx: a, cy: b, r: 11, class: "dot dot--big" }, dots);
      g.draw();
      const t = octaves ? "Going up and down by octaves gives one place on the circle of notes, however far one goes." : `The largest gap on the circle of notes is ${X.gap(list).toFixed(3)} of an octave.`;
      says.textContent = `${list.length === 1 ? "One name" : `${list.length} names`} of the note ${x.toFixed(2)}, with whole numbers up to ${n}. ${t}`;
    };
    box.append(side(says, choice([[true, "Only octaves"], [false, "All whole numbers"]], false, (v) => ((octaves = v), draw())), slider("Whole numbers up to", 1, 24, 1, n, (v) => ((n = v), draw()))));
    draw();
  },
};
