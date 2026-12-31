// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused, inline } from "../draw.js";
import * as X from "./math.js";

const range = (n) => Array.from({ length: n }, (_, i) => i);
const side = (...nodes) => { const d = el('<div class="side"></div>'); d.append(...nodes); return d; };
const seg = (parent, [p, q], cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const say = (node, words) => (node.innerHTML = inline(words));
const keep = (box, redraw) => {
  const name = box.contains(focused(box)) && focused(box).getAttribute("aria-label");
  redraw();
  if (name) [...box.querySelectorAll("[aria-label]")].find((n) => n.getAttribute("aria-label") === name)?.focus({ preventScroll: true });
};
const quiet = () => el('<p class="quiet" aria-live="polite"></p>');
const plusminus = (c, z) => (c ? `${c < 0 ? " - " : " + "}${Math.abs(c) === 1 && z ? "" : Math.abs(c)}${z}` : "");

export const pieces = {
  boxes(box) {
    let p = 5, f = [3, 1, 4, 2, 4, 1, 2, 3, 1, 4, 2, 3, 1], moves = 0;
    const row = el('<div class="boxes__row"></div>'), says = line();
    const draw = () => {
      row.replaceChildren(...f.map((c, i) => {
        const b = el(`<button type="button" aria-label="Box ${i}"><small>${i}</small><b>${c || ""}</b></button>`);
        b.classList.toggle("boxes__empty", !c);
        b.addEventListener("click", () => { f = f.map((x, j) => (j === i ? (x + 1) % p : x)); moves = 0; keep(row, draw); });
        return b;
      }));
      const left = f.filter((c) => c).length;
      say(says, left ? `${moves ? `After ${X.many(moves, "move")}` : "Before the first move"}: ${X.many(left, "box is", "boxes are")} not empty.` : `Everything is empty after ${X.many(moves, "move")}.`);
    };
    box.append(side(choice([2, 3, 5, 7].map((q) => [q, `Modulo ${q}`]), p, (q) => { p = q; f = f.map(() => 1 + Math.floor(Math.random() * (p - 1))); moves = 0; draw(); }), says, buttons([
      ["Move", () => { if (f.some((c) => c)) (f = X.move(f, p)), moves++; draw(); }],
      ["Fill all boxes", () => { f = f.map(() => 1 + Math.floor(Math.random() * (p - 1))); moves = 0; draw(); }],
      ["Empty all boxes", () => { f = f.map(() => 0); moves = 0; draw(); }],
    ]), row));
    draw();
  },

  cusp(box) {
    const svg = picture(box, "-34 -8 442 442", "A board of polynomials"), says = line();
    let p = 7, now;
    const draw = () => {
      const u = 400 / p;
      svg.replaceChildren();
      for (const b of range(p)) for (const c of range(p)) {
        const g = S("g", {}, svg), on = X.tip(b, c, p) !== undefined;
        S("rect", { x: (b * u + 1.5).toFixed(1), y: ((p - 1 - c) * u + 1.5).toFixed(1), width: (u - 3).toFixed(1), height: (u - 3).toFixed(1), rx: 4, class: `cusp__cell${on ? " cusp__cell--on" : ""}${now?.[0] === b && now[1] === c ? " cusp__cell--now" : ""}` }, g);
        press(g, `b = ${b}, c = ${c}`, () => { now = [b, c]; keep(svg, draw); });
      }
      for (const i of range(p)) text(svg, [(i + 0.5) * u, 424], "cusp__num", i), text(svg, [-16, (p - 0.5 - i) * u + 6], "cusp__num", i);
      if (!now) return say(says, "$b$ grows to the right, $c$ upwards. Nothing is pressed yet.");
      const [b, c] = now, r = X.tip(b, c, p), f = `$${X.written([c, b, 0, 1])}$`;
      say(says, r === undefined ? `${f} has no multiple root.` : r ? `${f} has the root ${r} twice.` : `${f} has the root 0 three times.`);
    };
    box.append(side(choice([5, 7, 11, 13].map((q) => [q, `Modulo ${q}`]), p, (q) => ((p = q), (now = undefined), draw())), says));
    draw();
  },

  near(box) {
    let a = 1, b = 1, c = 1;
    const two = el('<div class="near__two" aria-live="polite"></div>'), row = el('<div class="near__row"></div>'), says = line();
    const draw = () => {
      const d = X.near(a, b, c), names = ["x^4", "x^3", "x^2", "x", ""], first = d.findIndex((x) => x);
      say(two, `$f = x^2${plusminus(a, "")}$<br>$g = x^3${plusminus(b, "x")}${plusminus(c, "")}$`.replace("<br>", " \u2003 "));
      row.replaceChildren(...["x^6", "x^5", ...names].map((z, i) => { const v = i < 2 ? 0 : d[i - 2]; const e = el(`<span><b>${`${v}`.replace("-", "−")}</b>${inline(`$${z || "1"}$`)}</span>`); e.classList.toggle("near__nought", !v); return e; }));
      say(says, first < 0 ? "Nothing is left: $f^3 = g^2$." : first === 4 ? "Only a number is left." : `What is left of $f^3 - g^2$ has the degree ${4 - first}.`);
    };
    box.append(side(two, says, row, slider("$a$", -4, 4, 1, a, (v) => ((a = v), draw())), slider("$b$", -6, 6, 1, b, (v) => ((b = v), draw())), slider("$c$", -3, 3, 1, c, (v) => ((c = v), draw()))));
    draw();
  },

  tangent(box) {
    const svg = picture(box, "-30 -10 440 440", "The points of a curve modulo a prime"), says = line(), curves = [[1, 1], [2, 0], [0, 2]];
    let p = 11, [a, b] = curves[0], now;
    const draw = () => {
      const u = 400 / p, place = ([x, y]) => [(x + 0.5) * u, (p - 0.5 - y) * u], all = X.points(a, b, p), s = now && X.tangent(a, now, p), on = now ? (s === undefined ? range(p).map((y) => [now[0], y]) : X.along(now, s, p)) : [];
      svg.replaceChildren();
      for (const i of range(p + 1)) seg(svg, [[i * u, 0], [i * u, 400]], "tangent__line"), seg(svg, [[0, i * u], [400, i * u]], "tangent__line");
      for (const q of on) { const [x, y] = place(q); S("rect", { x: (x - u / 2 + 1).toFixed(1), y: (y - u / 2 + 1).toFixed(1), width: (u - 2).toFixed(1), height: (u - 2).toFixed(1), class: "tangent__on" }, svg); }
      for (const q of all) { const g = S("g", {}, svg); dot(g, place(q), Math.max(12, u * 0.36), "tangent__far"), dot(g, place(q), u * 0.27, now?.join() === q.join() ? "tangent__dot tangent__dot--now" : "tangent__dot"); press(g, `Point ${q.join(", ")}`, () => { now = q; keep(svg, draw); }); }
      for (const i of range(p)) text(svg, [(i + 0.5) * u, 424], "cusp__num", i), text(svg, [-14, (p - 0.5 - i) * u + 6], "cusp__num", i);
      if (!now) return say(says, `The curve has ${X.many(all.length, "point")} here. Press one.`);
      const others = on.filter((q) => q.join() !== now.join() && all.some((r) => r.join() === q.join()));
      say(says, s === undefined ? `At $(${now})$ we have $y = 0$. The equation gives no slope. The filled column stands upright${others.length ? "" : " and meets the curve only here"}.` : `At $(${now})$ the slope is ${s}. The line meets the curve ${others.length ? `also at $(${others[0]})$` : "nowhere else"}.`);
    };
    const curve = ([u, v]) => `$y^2 = x^3${plusminus(u, "x")}${plusminus(v, "")}$`;
    box.append(side(choice([7, 11, 13].map((q) => [q, `Modulo ${q}`]), p, (q) => ((p = q), (now = undefined), draw())), choice(curves.map((v) => [v, curve(v)]), curves[0], (v) => (([a, b] = v), (now = undefined), draw())), says));
    draw();
  },

  places(box) {
    const svg = picture(box, "-200 -170 400 340", "The different roots, and how often each is there"), says = line();
    let n = 6, p = 5;
    const draw = () => {
      const { m, e } = X.split(n, p), at = (i) => [120 * Math.cos((2 * Math.PI * i) / m), -120 * Math.sin((2 * Math.PI * i) / m)];
      svg.replaceChildren();
      dot(svg, [0, 0], 120, "places__ring");
      for (const i of range(m)) {
        const [x, y] = at(i);
        if (e > 1) seg(svg, [[x - 34, y + 20], [x + 34, y - 20]], "places__glide");
        dot(svg, [x, y], 17, "places__dot"), text(svg, [x, y + 6], "places__num", e);
      }
      say(says, `$x^{${n}} - t$ modulo ${p}: ${X.many(m, "different root")}, each ${e === 1 ? "once" : `${e} times`}. Let $K = \\mathbb{F}_{${p}}(t)$ stand still, and adjoin one root $a$. ${m > 1 ? "An embedding of $K(a)$ into an algebraically closed field that contains $K$ can send $a$ to each of the other roots: it can jump." : "There is nowhere to jump."} ${e > 1 ? "In $K(a)$ itself a derivation can give $a$ any slope: it can glide." : "It cannot glide."}`);
    };
    box.append(side(slider("The number $n$", 2, 12, 1, n, (v) => ((n = v), draw())), choice([2, 3, 5].map((q) => [q, `Modulo ${q}`]), p, (q) => ((p = q), draw())), says));
    draw();
  },

  test(box) {
    let e = X.equations[0], asked, last;
    const says = line(), row = el('<div class="test__row"></div>'), steps = el('<div class="test__steps"></div>');
    const draw = () => {
      row.replaceChildren(...X.primes.map((p) => {
        const yes = asked.has(p) && X.solvable(e, p), b = el(`<button type="button" aria-label="Modulo ${p}"><b>${p}</b><span>${asked.has(p) ? (yes ? "yes" : "no") : "?"}</span></button>`);
        b.classList.toggle("test__yes", yes), b.classList.toggle("test__no", asked.has(p) && !yes), b.classList.toggle("test__now", p === last);
        b.addEventListener("click", () => { asked.add((last = p)); keep(row, draw); });
        return b;
      }));
      if (!last) return say(says, `$y' = ay$ with $a = ${e.name}$. Press a prime. The steps begin with 1.`), steps.replaceChildren(el("<p><b>0</b><span>1</span></p>"));
      const c = X.chain(e, last), h = X.trim(e.under.map((k) => X.mod(k, last))), base = h.length === 1 ? "" : X.written(h);
      say(says, `Modulo ${last}, after ${last} steps: ${X.solvable(e, last) ? "0. So there is a solution other than 0." : "not 0. So there is only the solution 0."}`);
      const show = c.length > 8 ? [0, 1, 2, 3, c.length - 2, c.length - 1] : range(c.length);
      steps.replaceChildren(...show.map((k) => { const t = X.written(c[k]), long = c[k].filter((x) => x).length > 5; return el(`<p><b>${k}</b><span>${inline(long ? `a fraction whose numerator has the degree ${c[k].length - 1}` : `$${base && k && c[k].length ? `\\frac{${t}}{${k > 1 && base !== "x" ? `(${base})` : base}${k > 1 ? `^{${k}}` : ""}}` : t}$`)}</span></p>`); }));
    };
    const load = (v) => ((e = v), (asked = new Set()), (last = undefined), draw());
    box.append(side(choice(X.equations.map((v) => [v, `$a = ${v.name}$`]), e, load), says, row, steps));
    load(e);
  },

  eyes(box) {
    const n = 32, u = 13, svg = picture(box, `-46 -6 ${n * u + 56} ${n * u + 12}`, "Rows for powers, columns for eyes"), says = line();
    let p = 3, k = 1;
    const draw = () => {
      svg.replaceChildren();
      const rows = X.pascal(n, p);
      S("rect", { x: k * u, y: 0, width: u, height: n * u, class: "eyes__column" }, svg);
      rows.forEach((r, i) => {
        r.forEach((c, j) => { if (c) S("rect", { x: j * u + 1, y: i * u + 1, width: u - 2, height: u - 2, class: j === k ? "eyes__cell eyes__cell--now" : "eyes__cell" }, svg); });
        if (i % 3 === 0) text(svg, [-20, i * u + 11], "eyes__num", i);
      });
      const seen = rows.map((r, i) => (r[k] ? i : -1)).filter((i) => i >= 0), missed = range(n).filter((i) => i >= k && !rows[i][k]);
      const list = (l) => (l.length > 7 ? `${l.slice(0, 7).join(", ")}, …` : l.join(", ")) || "none";
      say(says, `Of the powers up to $x^{31}$, $H_{${k}}$ sees those with $n$ = ${list(seen)}. From ${k} on it misses ${missed.length ? list(missed) : "none of them"}.`.replaceAll("…. ", "… ").replace(/…\.$/, "…"));
    };
    const eye = slider("The eye $k$", 1, 27, 1, k, (v) => ((k = v), draw()));
    box.append(side(choice([2, 3, 5].map((q) => [q, `Modulo ${q}`]), p, (q) => ((p = q), draw())), eye, says));
    draw();
  },
};
