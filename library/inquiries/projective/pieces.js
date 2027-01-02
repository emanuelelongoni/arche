// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, x1, y1, x2, y2, cls) => S("line", { x1, y1, x2, y2, class: cls }, parent);
const word = (parent, x, y, text, cls = "small") => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};
const dot = (parent, x, y, r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const minus = (s) => String(s).replace("-", "−");

export const pieces = {
  sieve(box) {
    let a = 3, b = 4, all = false;
    const svg = picture(box, "0 0 760 470", "The curve y = x squared, and lines that join a point on the left to one on the right"), says = line(), M = 40;
    const px = (x) => 380 + 54 * x, py = (y) => 440 - 10 * y;
    const sliders = side(slider("Left", 1, 6, 1, a, (v) => ((a = v), draw())), slider("Right", 1, 6, 1, b, (v) => ((b = v), draw())));
    const draw = () => {
      svg.replaceChildren();
      const one = (p, q, cls) => seg(svg, px(-7), py(X.height(p, q, -7)), px(7), py(X.height(p, q, 7)), cls);
      if (all) for (const p of X.range(5, 2)) for (const q of X.range(19, 2)) if (p * q <= M + 2) one(p, q, "sieve__many"), one(q, p, "sieve__many");
      let d = "";
      for (let x = -66; x <= 66; x++) d += `${d ? "L" : "M"}${px(x / 10)} ${py((x * x) / 100).toFixed(1)}`;
      S("path", { d, class: "sieve__curve" }, svg);
      seg(svg, 380, 20, 380, 440, "sieve__axis");
      for (const k of X.range(6, 1)) for (const s of [-1, 1]) dot(svg, px(s * k), py(k * k), 6, "sieve__dot"), word(svg, px(s * k) + s * 22, py(k * k) + 26, k, "sieve__num");
      if (all) {
        for (const n of X.range(M - 1, 2)) if (X.prime(n)) dot(svg, 380, py(n), 7, "sieve__prime"), word(svg, 380 + (n % 4 === 3 || n === 2 ? -24 : 24), py(n) + 7, n, "sieve__num sieve__num--prime");
        says.textContent = `All lines for numbers from 2 on that cross the axis up to the height ${M}. The heights that no line hits are marked.`;
      } else {
        one(a, b, "sieve__one");
        for (const [s, k] of [[-1, a], [1, b]]) dot(svg, px(s * k), py(k * k), 10, "sieve__end");
        dot(svg, 380, py(a * b), 9, "sieve__hit");
        for (const n of X.range(4, 1)) word(svg, 366, py(10 * n) + 6, 10 * n, "sieve__num sieve__num--end"), seg(svg, 373, py(10 * n), 387, py(10 * n), "sieve__axis");
        says.textContent = `From ${a} on the left to ${b} on the right. The line crosses the axis at the height ${a * b}.`;
      }
    };
    box.append(choice([[false, "One line"], [true, "All lines"]], false, (v) => ((all = v), (sliders.style.visibility = v ? "hidden" : ""), draw())), says, sliders);
    draw();
  },

  chart(box) {
    let p = 1, q = -6;
    const svg = picture(box, "0 0 760 440", "A scale for p on the left, one for q on the right, and a curve between them"), says = line();
    const px = (t) => 90 + 580 * t, py = (h) => 210 - 25 * h;
    const draw = () => {
      svg.replaceChildren();
      for (const [t, name] of [[0, "p"], [1, "q"]]) {
        seg(svg, px(t), py(7.6), px(t), py(-8.4), "chart__scale");
        for (const k of X.range(8, -4)) if (Math.abs(2 * k) < 8) seg(svg, px(t) - 7, py(2 * k), px(t) + 7, py(2 * k), "chart__scale"), word(svg, px(t) + (t ? 20 : -20), py(2 * k) + 7, minus(2 * k), `chart__num ${t ? "chart__num--start" : "chart__num--end"}`);
        word(svg, px(t) + (t ? 62 : -66), py(0) - 30, name, "chart__name");
      }
      let d = "";
      for (let i = 0; i <= 290; i++) { const [t, h] = X.onCurve(i / 32); d += `${d ? "L" : "M"}${px(t).toFixed(1)} ${py(h).toFixed(1)}`; }
      S("path", { d, class: "chart__curve" }, svg);
      for (const x of [0.5, 1, 1.5, 2, 3, 4, 5, 6, 8]) { const [t, h] = X.onCurve(x); dot(svg, px(t), py(h), 5, "chart__mark"); word(svg, px(t) + 14, py(h) + 24, minus(x), "chart__num chart__num--start"); }
      seg(svg, px(0), py(p), px(1), py(q), "chart__ruler");
      dot(svg, px(0), py(p), 9, "chart__end"), dot(svg, px(1), py(q), 9, "chart__end");
      const s = X.solutions(p, q);
      for (const x of s) { const [t, h] = X.onCurve(x); dot(svg, px(t), py(h), 11, "chart__hit"); }
      const term = (c, x) => (c ? ` ${c < 0 ? "-" : "+"} ${Math.abs(c) === 1 && x ? "" : Math.abs(c)}${x}` : "");
      says.innerHTML = inline(`$x^2${term(p, "x")}${term(q, "")} = 0$. The line ${!s.length ? "does not meet the curve" : s.length === 2 ? "meets the curve twice" : p * p === 4 * q ? "touches the curve" : "meets the curve once"}.`);
    };
    box.append(says, side(slider("p", -7, 7, 1, p, (v) => ((p = v), draw())), slider("q", -7, 7, 1, q, (v) => ((q = v), draw()))));
    draw();
  },

  people(box) {
    let n = 0, guess = null, level = false;
    const svg = picture(box, "0 0 760 390", "Three people on a beach at different distances"), says = line();
    svg.setAttribute("role", "group");
    const F = 640, H = 118, NAMES = ["A", "B", "C"];
    const draw = (keep) => {
      const scene = X.scenes[n];
      svg.replaceChildren();
      S("rect", { x: 0, y: 0, width: 760, height: H, class: "people__sky" }, svg);
      S("rect", { x: 0, y: H, width: 760, height: 272, class: "people__sand" }, svg);
      if (!level) S("rect", { x: 0, y: H - 45, width: 760, height: 90, class: "people__mist" }, svg);
      scene.map((p, i) => [p, i]).sort((u, v) => v[0][1] - u[0][1]).forEach(([p, i]) => {
        const s = X.seen(p), x = 380 + F * s.x, y = H + F * s.foot, top = H + F * s.top, h = y - top, g = S("g", { class: `people__one ${guess === i ? "people__one--now" : ""}` }, svg);
        dot(g, x, top + h * 0.075, h * 0.075);
        S("path", { d: `M${x - h * 0.11} ${top + h * 0.2}Q${x} ${top + h * 0.13} ${x + h * 0.11} ${top + h * 0.2}L${x + h * 0.085} ${top + h * 0.55}L${x + h * 0.075} ${y}H${x + h * 0.015}L${x} ${top + h * 0.6}L${x - h * 0.015} ${y}H${x - h * 0.075}L${x - h * 0.085} ${top + h * 0.55}Z` }, g);
        word(svg, x, y + 30, NAMES[i], "people__num");
        press(g, `person ${NAMES[i]}`, () => ((guess = i), draw(i)));
        g.dataset.i = i;
      });
      if (level) seg(svg, 0, H, 760, H, "people__line");
      if (keep !== undefined) svg.querySelector(`[data-i="${keep}"]`).focus();
      const t = X.tallest(scene);
      says.textContent = !level ? (guess === null ? "Who is the tallest? Press the person you think it is. The horizon is in the mist." : `You say ${NAMES[guess]}. Now lift the mist.`) : `The horizon is visible. ${guess === null ? "Who is the tallest?" : guess === t ? `Yes, ${NAMES[t]} is the tallest.` : `It is not ${NAMES[guess]}.`}`;
    };
    box.append(says, buttons([["Lift the mist", () => ((level = true), draw())], ["Another photograph", () => ((n = (n + 1) % X.scenes.length), (guess = null), (level = false), draw())]]));
    draw();
  },

  calculate(box) {
    let a = 2, b = 1.5, k = 0, what = "sum";
    const svg = picture(box, "0 0 760 400", "A line with the numbers, and the lines of the construction"), says = line();
    const px = (x) => 50 + 104 * x, py = (y) => 345 - 128 * y;
    const draw = () => {
      svg.replaceChildren();
      const f = X.bring(k), P = (p) => { const [x, y] = f(p); return [px(x), py(y)]; };
      const go = (p, q, cls) => { // the whole line through two points, in the picture
        const [x, y] = P(p), [u, v] = P(q), t = 3000 / Math.hypot(u - x, v - y);
        seg(svg, x - t * (u - x), y - t * (v - y), x + t * (u - x), y + t * (v - y), cls);
      };
      const c = X.construct[what](a, b);
      if (k) seg(svg, 0, py(1 / k), 760, py(1 / k), "calculate__horizon"), word(svg, 745, py(1 / k) - 10, "the horizon", "calculate__num calculate__num--end");
      go([0, 0], [1, 0], "calculate__axis");
      go([0, 0], [0, 1], "calculate__axis");
      if (what === "sum") {
        go([0, 1], [1, 1], "calculate__plain"), go([b, 0], [b, 1], "calculate__plain");
        go([a, 0], c.U, "calculate__pair"), go(c.end, c.V, "calculate__pair");
      } else {
        go([1, 0], c.U, "calculate__plain"), go([b, 0], c.R, "calculate__plain");
        go([a, 0], c.U, "calculate__pair"), go(c.end, c.R, "calculate__pair");
      }
      for (const [name, p] of Object.entries(c)) if (name !== "end") { const [x, y] = P(p); dot(svg, x, y, 8, "calculate__help"); word(svg, x - 20, y + 26, name, "calculate__num"); }
      const marks = [["0", 0], ["1", 1], ["a", a], ["b", b], [what === "sum" ? "a+b" : "ab", c.end[0]]], rows = new Map();
      for (const [name, x] of marks) rows.set(x, [...(rows.get(x) ?? []), name]);
      for (const [x, names] of rows) dot(svg, px(x), py(0), names.some((n) => n.length > 1) ? 11 : 8, names.some((n) => n.length > 1) ? "calculate__end" : "calculate__dot"), word(svg, px(x) - (x ? 0 : 18), py(0) + 36, names.join(", "), "calculate__num");
      says.textContent = `a = ${a} and b = ${b}. The last line arrives at ${+c.end[0].toFixed(2)}.`;
    };
    box.append(
      choice([["sum", "Sum"], ["product", "Product"]], "sum", (v) => ((what = v), draw())), says,
      side(slider("a", 0.5, 3, 0.25, a, (v) => ((a = v), draw())), slider("b", 0.5, 2.25, 0.25, b, (v) => ((b = v), draw()))),
      slider("Horizon", 0, 0.42, 0.01, 0, (v) => ((k = v), draw())),
    );
    draw();
  },

  golden(box) {
    let t = 2;
    const svg = picture(box, "0 0 760 470", "Five points and the lines through them"), says = line(), Q = 200;
    const px = (x) => 130 + Q * x, py = (y) => 430 - 170 * y;
    const draw = () => {
      svg.replaceChildren();
      const { s, angle } = X.figure(t), ok = Math.abs(angle) < 0.05;
      const go = ([x, y], [u, v], cls) => { const c = 4000 / Math.hypot(px(u) - px(x), py(v) - py(y)); seg(svg, px(x) - c * (px(u) - px(x)), py(y) - c * (py(v) - py(y)), px(x) + c * (px(u) - px(x)), py(y) + c * (py(v) - py(y)), cls); };
      const pts = { O: [0, 0], P: [1, 0], Q: [0, 1], S: [1, s], T: [t, 1] };
      for (const [u, v] of ["OP", "OQ", "PS", "QT"]) go(pts[u], pts[v], "golden__plain");
      for (const [u, v] of ["OS", "PT"]) go(pts[u], pts[v], "golden__one");
      for (const [u, v] of ["OT", "QS"]) go(pts[u], pts[v], ok ? "golden__two" : "golden__two golden__two--no");
      for (const [n, [x, y]] of Object.entries(pts)) dot(svg, px(x), py(y), 10, "golden__dot"), word(svg, px(x) + (y ? -24 : 24), py(y) + (y ? -14 : 32), n, "golden__name");
      says.textContent = `T is at the place ${t.toFixed(3)}, and S at the height ${s.toFixed(3)}. ${ok ? "To the eye QS and OT are parallel." : `QS is ${angle > 0 ? "steeper" : "less steep"} than OT, by ${Math.abs(angle).toFixed(1)} degrees.`}`;
    };
    const sl = slider("T", 1.45, 2.6, 0.001, t, (v) => ((t = v), draw()));
    box.append(says, sl, buttons([["A little to the left", () => step(-0.001)], ["A little to the right", () => step(0.001)]]));
    const step = (d) => ((t = Math.min(2.6, Math.max(1.45, t + d))), (sl.querySelector("input").value = t), draw());
    draw();
  },

  triangles(box) {
    let n = 5, k = -1;
    const many = () => n || 6, svg = picture(box, "0 0 760 460", "Some lines, and the triangles among their fields"), says = line(), which = el("<div></div>");
    const draw = () => {
      svg.replaceChildren();
      const s = X.sent(X.drawing(n), k), { triangles, angles } = X.fields(s), R = 92;
      const far = Math.max(...s.pts.map((p) => Math.max(Math.abs(p.at[0]) / 3.4, Math.abs(p.at[1]) / 2))), z = Math.min(1, 1 / far) * R;
      const P = ([x, y]) => [380 + z * x, 230 - z * y], path = (list) => `M${list.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L")}Z`;
      const off = ([x, y], [u, v]) => { const c = 1200 / Math.hypot(u, v); return [x + c * u, y - c * v]; };
      if (k >= 0) for (const a of angles) S("path", { d: path([P(a.at), ...a.ways.map((w) => off(P(a.at), w))]), class: "triangles__angle" }, svg);
      for (const t of triangles) S("path", { d: path(t.map(P)), class: "triangles__field" }, svg);
      for (const i of s.names) {
        const [p, q] = s.pts.filter((c) => c.i === i || c.j === i).map((c) => P(c.at)), c = 2500 / Math.hypot(q[0] - p[0], q[1] - p[1]);
        seg(svg, p[0] - c * (q[0] - p[0]), p[1] - c * (q[1] - p[1]), p[0] + c * (q[0] - p[0]), p[1] + c * (q[1] - p[1]), `triangles__line triangles__line--${i}`);
      }
      // the number of each line, where the line leaves the picture and has most room
      const at = s.names.map((i) => s.pts.filter((c) => c.i === i || c.j === i).map((c) => P(c.at))), away = ([x, y], [p, q]) => Math.abs((q[0] - p[0]) * (y - p[1]) - (q[1] - p[1]) * (x - p[0])) / Math.hypot(q[0] - p[0], q[1] - p[1]);
      const taken = [];
      s.names.forEach((i, a) => {
        const [p, q] = at[a], u = [q[0] - p[0], q[1] - p[1]], len = Math.hypot(...u), ends = X.range(1200, -600).map((c) => [p[0] + (4 * c * u[0]) / len, p[1] + (4 * c * u[1]) / len]).filter(([x, y]) => x > 26 && x < 734 && y > 26 && y < 434);
        const room = (v) => Math.min(...at.filter((_, b) => b !== a).map((l) => away(v, l)), ...taken.map((w) => Math.hypot(w[0] - v[0], w[1] - v[1])));
        const best = ends.reduce((v, w) => (room(w) > room(v) ? w : v));
        taken.push(best);
        dot(svg, ...best, 17, "triangles__tag"), word(svg, best[0], best[1] + 7, i + 1, "triangles__num");
      });
      says.textContent = k < 0 ? `${many()} lines on the sheet. ${triangles.length} of the fields are triangles that lie wholly on the sheet.` : `The line ${k + 1} is at infinity. ${angles.length} triangles have a side on it. Apart from these there are ${triangles.length}.`;
    };
    const menu = () => which.replaceChildren(choice([[-1, "None"], ...X.range(many()).map((i) => [i, `Line ${i + 1}`])], -1, (v) => ((k = v), draw())));
    box.append(choice([...[4, 5, 6, 7].map((v) => [v, `${v} lines`]), [X.SPECIAL, "Six special lines"]], n, (v) => ((n = v), (k = -1), menu(), draw())), says, el("<p>Send to infinity:</p>"), which);
    menu();
    draw();
  },
};
