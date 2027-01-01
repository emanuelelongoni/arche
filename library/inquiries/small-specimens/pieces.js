// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, grip, focused, num } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const spot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a.toFixed(1), y1: b.toFixed(1), x2: c.toFixed(1), y2: d.toFixed(1), class: cls }, parent);
/** A line [point, direction], long enough for every picture. */
const long = (parent, [p, d], cls) => {
  const l = Math.hypot(...d) || 1, k = 2000 / l;
  seg(parent, [p[0] - k * d[0], p[1] - k * d[1]], [p[0] + k * d[0], p[1] + k * d[1]], cls);
};
const poly = (parent, list, cls) => S("polyline", { points: list.map((p) => p.map((x) => x.toFixed(1)).join()).join(" "), class: cls }, parent);
const held = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

/** An axis of the ball, seen from a place in front: right, up, towards the eye. */
const see = (v) => {
  const l = Math.hypot(...v), [a, b, c] = v.map((t) => t / l);
  return [-0.42 * a + 0.9 * b - 0.09 * c, -0.27 * a - 0.03 * b + 0.96 * c, 0.866 * a + 0.43 * b + 0.26 * c];
};
/** One button that stays pressed. */
const toggle = (words, act) => {
  let on = false;
  const row = buttons([[words, () => ((on = !on), b.setAttribute("aria-pressed", on), act(on))]]), b = row.firstElementChild;
  b.setAttribute("aria-pressed", false);
  return row;
};

export const pieces = {
  box(box) {
    const svg = picture(box, "0 0 470 470", "Eight letters, and for each two of them how often their product must be repeated until it is nothing"), sheet = picture(box, "-110 -330 440 440", "The sheet of paper"), says = line();
    const n = X.box.length, table = X.boxTable(), guess = X.box.map(() => ""), at = (i) => 52 + i * 52;
    let shown = false;
    const draw = () => {
      const f = svg.contains(focused(svg)) && focused(svg).dataset.at;
      svg.replaceChildren();
      table.forEach((row, i) => row.forEach((k, j) => {
        if (i === j) return;
        S("rect", { x: at(j) + 1, y: at(i) + 1, width: 50, height: 50, class: `cell ${k === 2 ? "cell--two" : k < 99 ? "cell--more" : ""}` }, svg);
        text(svg, [at(j) + 26, at(i) + 34], "cell__num", k > 99 ? "∞" : k);
      }));
      X.box.forEach((m, i) => {
        text(svg, [at(i) + 26, 36], `head head--${guess[i]}`, m.letter);
        const g = S("g", { "data-at": i }, svg);
        S("rect", { x: 2, y: at(i) + 4, width: 46, height: 44, rx: guess[i] === "point" ? 22 : 4, class: `tag tag--${guess[i]}` }, g);
        text(g, [25, at(i) + 35], `head ${guess[i] ? "head--on" : ""}`, m.letter);
        press(g, `Letter ${m.letter}, ${guess[i] || "not decided"}`, () => ((guess[i] = { "": "point", point: "line", line: "" }[guess[i]]), (shown = false), draw()));
      });
      if (f) svg.querySelector(`[data-at="${f}"]`)?.focus({ preventScroll: true });
      const open = guess.filter((g) => !g).length, wrong = guess.filter((g, i) => g && g !== X.box[i].kind).length;
      sheet.replaceChildren();
      sheet.setAttribute("aria-label", "The sheet on which the points and lines appear when the letters are sorted rightly and the paper is shown");
      S("rect", { x: -108, y: -328, width: 436, height: 436, class: "sheet" }, sheet);
      if (shown && !open && !wrong) {
        const to = ([x, y]) => [x * 110, -y * 110];
        X.box.forEach((m) => m.kind === "line" && seg(sheet, to([m.at[0] - m.way[0] * 9, m.at[1] - m.way[1] * 9]).map((v, i) => held(v, i ? -320 : -100, i ? 100 : 320)), to([m.at[0] + m.way[0] * 9, m.at[1] + m.way[1] * 9]).map((v, i) => held(v, i ? -320 : -100, i ? 100 : 320)), "mirror"));
        X.box.forEach((m) => {
          if (m.kind === "point") spot(sheet, to(m.at), 19, "spot"), text(sheet, [to(m.at)[0], to(m.at)[1] + 8], "spot__name", m.letter);
        });
        sheet.setAttribute("aria-label", "The lines p and z are parallel. The line t meets p in s and z in m. The line k goes through s, r and x, and x lies on z.");
        for (const [l, p] of [["k", [2.55, 2.75]], ["p", [-0.22, 2.7]], ["t", [2.75, -0.3]], ["z", [1.78, 2.7]]]) text(sheet, to(p), "mirror__name", l);
      } else text(sheet, [110, -104], "sheet__ask", "?");
      says.textContent = shown && !open && !wrong ? "This is the paper, up to its place and its size. Only r is not fixed by these numbers: it could stand elsewhere on k. The large table knows more, for example x = rsr, so r is in the middle between s and x." : shown && open ? `Decide for all letters first. ${open === 1 ? "One is" : `${open} are`} still open.` : shown ? "Something does not fit yet. Which products can two half turns have, and which two reflections?" : "Press a letter at the left: once for a point, twice for a line.";
    };
    box.append(side(says, buttons([["Show the paper", () => ((shown = true), draw())], ["Begin again", () => (guess.fill(""), (shown = false), draw())]])));
    draw();
  },

  detour(box) {
    const svg = picture(box, "0 0 760 440", "Two lines a and b, and a flag. Each step adds the next place of the flag"), says = line();
    const Z = [300, 300], u = [Math.cos((50 * Math.PI) / 180), -Math.sin((50 * Math.PI) / 180)], shift = ([x, y]) => [[1, 0], [0, 1], [x, y]];
    const about = (deg) => X.after(shift(Z), X.after(X.turn(deg), shift([-Z[0], -Z[1]]))), a = X.mirror(Z, [1, 0]);
    const flag = [[215, 28], [215, 104], [262, 86], [215, 68]].map(([t, n]) => [Z[0] + t * u[0] + n * u[1], Z[1] + t * u[1] - n * u[0]]);
    const steps = [X.none, about(50), a, about(-50)], words = ["The flag should be reflected in b. We have only a, and the motion g, the turn that carries a to b.", "First g⁻¹: it carries b back to a, and the flag with it.", "Then the reflection in a.", "Then g: it carries a to b again. The flag stands where the reflection in b puts it."];
    let k = 0;
    const draw = () => {
      svg.replaceChildren();
      long(svg, [Z, [1, 0]], "mirror"), long(svg, [Z, u], "mirror mirror--b");
      text(svg, [720, 288], "mirror__name", "a"), text(svg, [Z[0] + 335 * u[0] + 26, Z[1] + 335 * u[1] + 12], "mirror__name", "b");
      let at = flag;
      for (let i = 0; i <= k; i++) {
        at = at.map((p) => X.act(steps[i], p));
        const cls = i === k ? "flag flag--now" : "flag";
        S("polygon", { points: at.slice(1).map((p) => p.map((x) => x.toFixed(1)).join()).join(" "), class: `${cls} flag__cloth` }, svg);
        seg(svg, at[0], at[2 - 1], `${cls} flag__pole`);
      }
      says.textContent = words[k];
    };
    box.append(side(says, buttons([["Next step", () => ((k = Math.min(k + 1, 3)), draw())], ["Back to the start", () => ((k = 0), draw())]])));
    draw();
  },

  bisectors(box) {
    const svg = picture(box, "0 0 720 440", "A triangle with the folds u of P and Q and v of Q and R. The fold w of P and R can be added"), under = S("g", {}, svg), says = line();
    const at = { P: [180, 330], Q: [330, 90], R: [560, 340] }, grips = [], told = svg.getAttribute("aria-label");
    let third = false, way = false;
    const draw = () => {
      under.replaceChildren();
      const { P, Q, R } = at, u = X.middleLine(P, Q), v = X.middleLine(Q, R), O = X.crossing(u, v), apart = Math.min(X.far(P, Q), X.far(Q, R), X.far(P, R)) > 12;
      poly(under, [P, Q, R, P], "tri");
      svg.setAttribute("aria-label", apart ? (third ? "A triangle with the folds u of P and Q, v of Q and R, and w of P and R" : told) : "The corners P, Q and R, without folds");
      const far = O && Math.hypot(O[0] - 360, O[1] - 220) > 6000, flat = !O || far;
      if (apart) long(under, u, "mid mid--u"), long(under, v, "mid mid--v"), third && long(under, X.middleLine(P, R), "mid mid--w");
      if (apart && O && way && X.far(O, P) > 1) long(under, [P, [O[0] - P[0], O[1] - P[1]]], "mid mid--d");
      if (apart && !flat) spot(under, O, 9, "centre"), text(under, [O[0] + 24, O[1] + 34], "mid__name mid__name--o", "O");
      const name = (l, w, p, q) => {
        const d = Math.hypot(...l[1]) || 1, s = (l[1][0] * ((p[0] + q[0]) / 2 - 360) + l[1][1] * ((p[1] + q[1]) / 2 - 220)) > 0 ? 1 : -1;
        text(under, [held(l[0][0] + (s * 34 * l[1][0]) / d + 14, 14, 700), held(l[0][1] + (s * 34 * l[1][1]) / d, 24, 430)], "mid__name", w);
      };
      if (apart) name(u, "u", P, Q), name(v, "v", Q, R), third && name(X.middleLine(P, R), "w", P, R);
      grips.forEach((g) => g.draw());
      const out = !flat && (O[0] < 0 || O[0] > 720 || O[1] < 0 || O[1] > 440) ? " O lies outside the picture." : "";
      says.textContent = !apart ? "Two corners lie almost on each other, so no folds are drawn. Move these corners farther apart to see them again." : far ? `The folds meet in a point O very far outside the picture.${way ? " The line through O and P is drawn all the same." : ""}` : flat ? "The corners lie on one line, as far as the computer can tell. So the folds are parallel and do not meet." : (third ? "u carries P to Q, v carries Q to R, and w carries P to R. The three folds meet in O." : "u carries P to Q, and v carries Q to R. They meet in O.") + out;
    };
    for (const k of ["P", "Q", "R"]) {
      const g = grip(svg, { cls: "grip--corner", step: 12, label: () => `Corner ${k}`, at: () => at[k], to: ([x, y]) => ((at[k] = [held(x, 20, 700), held(y, 20, 420)]), draw()) });
      text(g, [0, 8], "grip__name", k);
      grips.push(g);
    }
    const a = toggle("Draw the fold of P and R", (on) => ((third = on), draw())), b = toggle("Draw the line through O and P", (on) => ((way = on), draw()));
    a.append(...b.children);
    box.append(side(says, a));
    draw();
  },

  middles(box) {
    const svg = picture(box, "0 0 720 480", "Midpoints, and a way that goes round by half turns"), under = S("g", {}, svg), says = line();
    const five = [[250, 130], [440, 110], [530, 240], [390, 350], [210, 290]], four = [[230, 130], [480, 120], [520, 310], [300, 360]];
    let list = five.map((p) => [...p]), A = [120, 248], next = 0;
    const starts = [[600, 400], [60, 60], [400, 240], [120, 248]];
    const g = grip(svg, { cls: "grip--start", step: 4, label: () => "First corner", at: () => A, to: ([x, y]) => ((A = [4 * Math.round(held(x, 16, 704) / 4), 4 * Math.round(held(y, 16, 464) / 4)]), draw()) });
    const draw = () => {
      under.replaceChildren();
      const way = X.round(A, list), end = way.at(-1), gap = X.far(A, end), shut = gap < 5;
      poly(under, way, shut ? "way way--shut" : "way");
      if (!shut) seg(under, A, end, "gap"), spot(under, end, 10, "end");
      list.forEach((m, i) => (spot(under, m, 15, "middle"), text(under, [m[0], m[1] + 6], "middle__num", i + 1)));
      g.draw();
      const out = way.some(([x, y]) => x < 0 || x > 720 || y < 0 || y > 480) ? " Part of the way lies outside the picture." : "";
      says.textContent = (shut ? "The way closes. All the points are the midpoints of its sides." : gap < 48 ? `The way does not close. Its last point is ${X.beside(A, end)} the first corner, so near that the dashed line can hardly be seen.` : list.length === 5 ? "The way does not close. The dashed line shows what is missing." : "The way does not close. Pull the first corner, and look at the dashed line.") + out;
    };
    const kinds = choice([[5, "Five midpoints"], [4, "Four midpoints"]], 5, (k) => ((list = (k === 5 ? five : four).map((p) => [...p])), (A = [120, 248]), (next = 0), draw()));
    box.append(side(says, kinds, buttons([["Another first corner", () => ((A = [...starts[next++ % 4]]), draw())], ["Move the last midpoint into place", () => {
      if (list.length === 4) list[3] = [list[0][0] - list[1][0] + list[2][0], list[0][1] - list[1][1] + list[2][1]];
      draw();
    }]])));
    const last = box.querySelectorAll(".buttons")[1].children[1], old = draw;
    kinds.addEventListener("click", () => (last.disabled = list.length !== 4));
    last.disabled = true;
    old();
  },

  between(box) {
    const svg = picture(box, "0 0 720 400", "Two points on a line, and a point above it that sees them at an angle"), under = S("g", {}, svg), says = line();
    const P = [220, 330], Q = [500, 330], M = [360, 330], r = 140;
    let at = [610, 170], marks = [];
    const g = grip(svg, { cls: "grip--start", step: 8, label: () => "The point S", at: () => at, to: ([x, y]) => {
      at = [held(x, 24, 696), held(y, 24, 318)];
      const d = X.far(at, M), on = [M[0] + ((at[0] - M[0]) * r) / d, M[1] + ((at[1] - M[1]) * r) / d];
      if (Math.abs(d - r) < 5 && on[1] <= 320) (at = on), marks.some((m) => X.far(m, on) < 5) || marks.push(on);
      draw();
    } });
    text(g, [0, 8], "grip__name", "S");
    const draw = () => {
      under.replaceChildren();
      const R = [at[0], 330], right = Math.abs(X.far(at, M) - r) < 1e-6, a = [P[0] - at[0], P[1] - at[1]], b = [Q[0] - at[0], Q[1] - at[1]], angle = (Math.acos((a[0] * b[0] + a[1] * b[1]) / Math.hypot(...a) / Math.hypot(...b)) * 180) / Math.PI;
      seg(under, [0, 330], [720, 330], "mirror mirror--b");
      marks.forEach((m) => spot(under, m, 7, "mark"));
      seg(under, at, P, right ? "sight sight--right" : "sight"), seg(under, at, Q, right ? "sight sight--right" : "sight"), seg(under, at, R, "drop");
      for (const [p, w] of [[P, "P"], [Q, "Q"]]) spot(under, p, 17, "spot"), text(under, [p[0], p[1] + 8], "spot__name", w);
      spot(under, R, 9, "centre"), text(under, [R[0], 378], "mirror__name", "R");
      g.draw();
      says.textContent = right ? "The angle at S is a right one." : `The angle at S is ${angle < 90 ? "smaller" : "larger"} than a right one, about ${num(angle, 0)}°.`;
    };
    box.append(side(says, buttons([["Wipe the marks", () => ((marks = []), draw())]])));
    draw();
  },

  caught(box) {
    const svg = picture(box, "0 0 760 300", "A piece of the line of numbers with its midpoint. After each of the first 18 right choices the chosen half stands below it, enlarged"), says = line();
    let list = [[3, 4]], no = false;
    const put = (x) => num(x, 6).replace(/\.?0+$/, ""), draw = () => {
      svg.replaceChildren();
      const k = list.length, now = list.at(-1), rows = k > 1 ? [[list.at(-2), 70], [now, 215]] : [[now, 215]];
      if (k > 1) {
        const [a, b] = list.at(-2), at = (x) => 70 + (620 * (x - a)) / (b - a);
        S("polygon", { points: `${at(now[0])},70 ${at(now[1])},70 690,215 70,215`, class: "lens" }, svg);
      }
      for (const [[a, b], y] of rows) {
        seg(svg, [20, y], [740, y], "mirror mirror--b");
        for (const [x, at] of [[a, 70], [(a + b) / 2, 380], [b, 690]]) seg(svg, [at, y - 16], [at, y + 16], "tick"), text(svg, [at, y + 48], "tick__name", put(x));
      }
      const room = 2 ** (k - 1);
      says.textContent = no ? `π = 3.14159265… is not in this half. The midpoint is ${put((now[0] + now[1]) / 2)}.` : `f(π) lies between ${put(now[0])} and ${put(now[1])}. ${k === 1 ? "The room is 1." : `The room is 1/${room}.`}${k === 19 ? " The picture stops here, but one can go on halving without end, and no room at all is left." : ""}`;
      row.children[0].disabled = row.children[1].disabled = k === 19;
      if (k > 6) says.textContent += " (The numbers are rounded to six places.)";
    };
    const go = (j) => () => {
      const [a, b] = list.at(-1), m = (a + b) / 2;
      no = Math.PI < m ? j === 1 : j === 0;
      if (!no) list.push(j ? [m, b] : [a, m]);
      draw();
    };
    const row = buttons([["π is in the left half", go(0)], ["π is in the right half", go(1)], ["Begin again", () => ((list = [[3, 4]]), (no = false), draw())]]);
    box.append(side(says, row));
    draw();
  },

  ball(box) {
    const svg = picture(box, "0 0 760 400", "Two balls with numbered axes, on the left as they were and on the right after a renaming"), says = line();
    let flips = [-1, -1], turn = 0, x = 0.4;
    const draw = () => {
      svg.replaceChildren();
      const home = X.ballHome(flips);
      for (const j of [0, 1]) {
        const c = [j * 380 + 190, 186], list = X.ballAxes(j ? flips : [1, 1]).map((v, i) => [v, `${i + 1}`, i < 3 ? "axis" : "axis axis--four"]);
        if (home) list.push([[0, 1, -1], "6", "axis axis--six"]);
        if (home && !j) list.push([[1, x, 0], "", "axis axis--x"], [[1, 0, x], "", "axis axis--x"]);
        spot(svg, c, 150, "dial");
        for (const [v, name, cls] of list) {
          let [p, q, d] = see(v);
          if (d < 0) (p = -p), (q = -q);
          const e = [c[0] + 150 * p, c[1] - 150 * q];
          seg(svg, c, [c[0] - 150 * p, c[1] + 150 * q], `${cls} axis--back`), seg(svg, c, e, cls);
          if (name) spot(svg, e, 16, `knob ${cls}`), text(svg, [e[0], e[1] + 8], "spot__name", name);
          else spot(svg, e, 7, `knob ${cls}`);
        }
        text(svg, [c[0], 376], "dial__name", j ? "after the renaming" : "before");
      }
      range.querySelector("input").disabled = !home;
      says.textContent = home ? "All five are home, and so axis 6 = [0, 1, −1] stays too. The two thin axes on the left are [1, x, 0] and [1, 0, x]. The half turn about axis 6 " + (Math.abs(x) < 1e-9 ? "keeps both, for with x = 0 both are axis 1." : "exchanges them.") : `${flips[0] < 0 && flips[1] < 0 ? "Axes 4 and 5 are" : flips[0] < 0 ? "Axis 4 is" : "Axis 5 is"} not yet at home.`;
    };
    const range = slider("$x$", -3, 3, 0.1, x, (v) => ((x = v), draw()));
    box.append(side(says, buttons([2, 3].map((i) => [`Half turn about ${i}`, () => ((flips = X.ballTurn(flips, i)), draw())])), buttons([["Another renaming", () => ((flips = [[-1, 1], [1, -1], [-1, -1]][turn++ % 3]), draw())]]), range));
    draw();
  },

  other(box) {
    const svg = picture(box, "0 0 760 390", "The paper on the left, and on the right the same points after the change of the sign"), says = line(), where = line(), near = line();
    const A = [[0, 0], [0, 0]], B = [[1, 0], [-1, 1]];
    let C = [[0, 1], [2, 0]];
    const to = (k) => ([x, y]) => [k * 380 + 190 + 38 * x, 195 - 38 * y];
    const draw = () => {
      svg.replaceChildren();
      const F = X.foot(A, B, C), M = X.half(B, C);
      for (const k of [0, 1]) {
        const flip = (p) => (k ? p.map(X.other) : p), g = S("svg", { x: k * 380 + 4, y: 4, width: 372, height: 382, viewBox: `${k * 380 + 4} 4 372 382` }, svg), pt = (p) => to(k)(X.see(p));
        S("rect", { x: k * 380 + 5, y: 5, width: 370, height: 380, class: "sheet" }, g);
        for (let i = -4; i <= 4; i++) seg(g, to(k)([i, -4.8]), to(k)([i, 4.8]), i ? "net" : "net net--axis"), seg(g, to(k)([-4.8, i]), to(k)([4.8, i]), i ? "net" : "net net--axis");
        // everything on each side is drawn from the three points of that side
        const [a, b, c] = [A, B, C].map(flip), f = X.foot(a, b, c), m = X.half(b, c), pa = pt(a), pb = pt(b), pc = pt(c), pf = pt(f), pm = pt(m);
        long(g, [pa, [pb[0] - pa[0], pb[1] - pa[1]]], "mid mid--u");
        seg(g, pc, pf, "drop");
        seg(g, pb, pc, "drop drop--thin");
        // the carried points, as rings
        for (const p of [F, M]) spot(g, pt(flip(p)), 12, "ringed");
        spot(g, pf, 6, "small");
        spot(g, pm, 6, "small");
        for (const [p, w] of [[pa, "A"], [pb, "B"], [pc, "C"]]) spot(g, p, 14, "spot"), text(g, [p[0], p[1] + 7], "spot__name", w);
      }
      where.textContent = `Left C = (${C.map(X.say).join(", ")}), right C = (${C.map(X.other).map(X.say).join(", ")}).`;
      says.textContent = "The rings are the foot of the perpendicular and the midpoint, carried over from the left. The dots are drawn anew on each side.";
      const d = X.far(X.see(F), X.see(C));
      if (d < 1e-9) says.textContent += " Here C lies on the line through A and B, so the foot is C itself.";
      else {
        const out = [F, F.map(X.other)].filter((p) => X.see(p).some((v, i) => Math.abs(v) > (i ? 190 : 185) / 38)).length;
        if (out) says.textContent += out === 2 ? " The foot lies outside the sheet on both sides." : " The foot lies outside one of the two sheets.";
      }
      // a mark that falls on A, B or C is hidden under it, on both sides
      const under = (p) => [[A, "A"], [B, "B"], [C, "C"]].filter(([q]) => X.far(X.see(p), X.see(q)) < 1e-9).map(([, w]) => w).join(" and ");
      if (d >= 1e-9 && under(F)) says.textContent += ` The foot falls on ${under(F)} on both sides, so it is hidden there.`;
      if (under(M)) says.textContent += ` The midpoint falls on ${under(M)} on both sides, so it is hidden there.`;
      // a mark that only lies near A, B or C can be covered on one sheet and free on the other: on a telephone the marks of the points have the radius 21, the ring 12 and its line 3
      const points = [[A, "A"], [B, "B"], [C, "C"]];
      near.textContent = [d >= 1e-9 && !under(F) && X.sayCovered("foot", F, points, 35 / 38), !under(M) && X.sayCovered("midpoint", M, points, 35 / 38)].filter(Boolean).join(" ");
    };
    const move = (i, d) => () => {
      const D = C.map((x, j) => (j === i ? X.add(x, d) : x)), ok = [D, D.map(X.other)].every((p) => X.see(p).every((v) => Math.abs(v) < 4.75));
      if (ok) (C = D), draw();
      else says.textContent = "This step would carry C too near to the edge of one of the two sheets, or over it. Try another one.";
    };
    const row = (i, w) => buttons([[`${w} + 1`, move(i, [1, 0])], [`${w} − 1`, move(i, [-1, 0])], [`${w} + √2`, move(i, [0, 1])], [`${w} − √2`, move(i, [0, -1])]]);
    where.classList.add("where");
    box.append(side(where, says, row(0, "x"), row(1, "y"), near));
    draw();
  },

  star(box) {
    const svg = picture(box, "0 0 760 390", "The corners of a regular polygon on the left, and on the right their images. The sides that are drawn so far join them in the same order"), says = line();
    let n = 5, k = 2, seen = 5;
    const names = { 5: "pentagon", 7: "polygon with seven corners", 9: "polygon with nine corners" };
    const draw = () => {
      svg.replaceChildren();
      for (const j of [0, 1]) {
        const at = (i) => {
          const [x, y] = X.corner(n, j ? k * i : i);
          return [j * 380 + 190 + 152 * x, 195 - 152 * y];
        };
        for (let i = 0; i < seen; i++) seg(svg, at(i), at(i + 1), `edge ${i === seen - 1 && seen < n ? "edge--new" : ""}`);
        for (let i = 0; i < n; i++) spot(svg, at(i), 18, "spot"), text(svg, [at(i)[0], at(i)[1] + 8], "spot__name", i);
      }
      says.textContent = `${seen < n ? `${seen} of ${n} sides are drawn.` : "All sides are drawn."} The ${names[n]} goes in steps of one corner on the left, and in steps of ${k} on the right.`;
    };
    const kinds = el("<div></div>"), again = () => {
      const all = X.steps(n).filter((x) => x > 1);
      if (!all.includes(k)) k = all[0];
      kinds.replaceChildren(choice(all.map((x) => [x, `Steps of ${x}`]), k, (x) => ((k = x), draw())));
      draw();
    };
    box.append(side(says, choice([[5, "Five corners"], [7, "Seven"], [9, "Nine"]], 5, (x) => ((n = seen = x), again())), kinds, buttons([["One side after another", () => ((seen = seen < n ? seen + 1 : 1), draw())], ["All sides", () => ((seen = n), draw())]])));
    again();
  },

  dials(box) {
    const svg = picture(box, "0 0 760 330", "Two pointers that are turned step by step"), says = line();
    let d = X.dials.fifth, k = 0;
    const draw = () => {
      svg.replaceChildren();
      for (const j of [0, 1]) {
        const c = [j * 380 + 190, 160], part = j ? d.right : d.left, to = (i, r) => [c[0] + r * Math.sin(2 * Math.PI * part * i), c[1] - r * Math.cos(2 * Math.PI * part * i)];
        spot(svg, c, 128, "dial");
        seg(svg, [c[0], c[1] - 128], [c[0], c[1] - 112], "dial__home");
        for (let i = 1; i < k; i++) seg(svg, to(i, 104), to(i, 122), "dial__old");
        seg(svg, c, to(k, 118), "dial__hand");
        spot(svg, c, 8, "small");
        text(svg, [c[0], 318], "dial__name", `${d.names[j]}${d.home[j] ? " of a turn" : " turns"}`);
      }
      says.textContent = X.sayDials(d, k);
    };
    box.append(side(says, buttons([["One step", () => ((k = Math.min(k + 1, 60)), draw())], ["Back to the start", () => ((k = 0), draw())]]), choice([["fifth", "1/5 and 2/5"], ["sixth", "1/6 and 1/3"], ["mixed", "1/8 and 3/8"], ["root", "√2 and √3"]], "fifth", (x) => ((d = X.dials[x]), (k = 0), draw()))));
    draw();
  },

  reckon(box) {
    const svg = picture(box, "0 0 760 400", "A ball with two axes, and the angle between them"), says = line(), found = el('<p class="found-list" aria-live="polite"></p>');
    let x = 1, u = 0.5, y = 1, list = [];
    const put = (v) => `${v}`.replace("-", "−");
    const draw = () => {
      svg.replaceChildren();
      const c = [220, 200], right = Math.abs(1 + x * u + y) < 1e-9, a = [1, x, 1], b = [1, u, y], angle = X.axesAngle(a, b);
      spot(svg, c, 178, "dial");
      for (const v of [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) {
        const [p, q] = see(v);
        seg(svg, [c[0] - 178 * p, c[1] + 178 * q], [c[0] + 178 * p, c[1] - 178 * q], "axis axis--back");
      }
      for (const [v, cls] of [[a, "axis axis--four"], [b, "axis axis--six"]]) {
        const [p, q, d] = see(v).map((t) => t * (see(v)[2] < 0 ? -1 : 1));
        seg(svg, c, [c[0] - 178 * p, c[1] + 178 * q], `${cls} axis--back`), seg(svg, c, [c[0] + 178 * p, c[1] - 178 * q], cls), spot(svg, [c[0] + 178 * p, c[1] - 178 * q], 13, `knob ${cls}`);
      }
      text(svg, [580, 110], "axis__name axis__name--four", `[1, ${put(x)}, 1]`), text(svg, [580, 170], "axis__name axis__name--six", `[1, ${put(u)}, ${put(y)}]`);
      text(svg, [580, 262], "axis__angle", right ? "90°" : `${num(Math.min(angle, 89.9), 1)}°`), text(svg, [580, 302], "axis__name", "between the axes");
      if (right && !list.some(([p, q]) => p === x && q === u)) list = [...list.slice(-3), [x, u, y]];
      found.textContent = `Found: ${list.map(([p, q, r]) => `x = ${put(p)}, x′ = ${put(q)}, y′ = ${put(r)}`).join("; ") || "nothing yet"}.`;
      says.textContent = right ? "The two axes are perpendicular. Their half turns commute." : "The two axes are not perpendicular.";
    };
    const round = (v, k) => Math.round(v * k) / k + 0;
    box.append(side(says, slider("$x$", -2, 2, 0.5, x, (v) => ((x = round(v, 2)), draw())), slider("$x'$", -2, 2, 0.5, u, (v) => ((u = round(v, 2)), draw())), slider("$y'$", -5, 3, 0.25, y, (v) => ((y = round(v, 4)), draw())), found));
    draw();
  },
};
