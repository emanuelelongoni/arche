// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, choice, slider, press, store } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const note = (words) => el(`<p class="note">${inline(words)}</p>`);
const f1 = (x) => x.toFixed(1);
const join = (list, close = "") => `M${list.map((p) => p.map(f1).join(" ")).join("L")}${close}`;
/** The reader's lines are drawn more exactly, so that no step is lost by rounding. */
const fine = (list, close = "") => `M${list.map((p) => p.map((v) => v.toFixed(3)).join(" ")).join("L")}${close}`;
const seg = (parent, [p, q], cls) => S("line", { x1: f1(p[0]), y1: f1(p[1]), x2: f1(q[0]), y2: f1(q[1]), class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: f1(x), cy: f1(y), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);

// The reader's own line. It is drawn in one chapter and comes back in others.
const KEY = "loops-first:line";
let mine = store.get(KEY, null);
const W = 480;
const put = ([x, y]) => [W * x, W * (1 - y)];
const TINTS = { 1: "one", 2: "two", 3: "three" };

/** A sheet of paper on which one draws a closed line with a finger, or takes one that is there. */
const paper = (box, words, given, draw, compare = () => "") => {
  const svg = picture(box, `0 0 ${W} ${W}`, words), row = el('<div class="paper__row"></div>'), warn = el('<p class="note" role="status"></p>');
  svg.classList.add("paper");
  S("rect", { x: 1, y: 1, width: W - 2, height: W - 2, class: "paper__sheet" }, svg);
  const all = S("g", {}, svg), trace = S("path", { class: "paper__trace" }, svg);
  let hand = null, change = "", now = mine ? "mine" : Object.keys(given)[0];
  const show = () => {
    const list = Object.entries(given).map(([k, v]) => [k, v.name]);
    if (mine) list.push(["mine", "Your line"]);
    row.replaceChildren(choice(list, now, (k) => ((now = k), (change = ""), (warn.textContent = ""), again())), warn);
  };
  const again = () => {
    all.replaceChildren();
    draw(all, now === "mine" ? mine : given[now].points, change);
  };
  const place = (e) => {
    const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse());
    return [p.x / W, 1 - p.y / W].map((v) => Math.max(0.02, Math.min(0.98, v)));
  };
  svg.addEventListener("pointerdown", (e) => {
    e.preventDefault();
    svg.setPointerCapture(e.pointerId);
    hand = [place(e)];
    warn.textContent = "";
  });
  svg.addEventListener("pointermove", (e) => {
    if (!hand) return;
    const p = place(e), q = hand.at(-1);
    if (Math.hypot(p[0] - q[0], p[1] - q[1]) < 0.008) return;
    hand.push(p);
    all.replaceChildren();
    trace.setAttribute("d", join(hand.map(put)));
  });
  const end = () => {
    if (!hand) return;
    if (!X.enough(hand)) warn.textContent = "Too few points were recorded. The line from before is still shown. Draw a longer line, and more slowly.";
    else (mine = X.fromFinger(hand)), (change = compare(hand, mine)), store.set(KEY, mine), (now = "mine"), show();
    hand = null;
    trace.setAttribute("d", "");
    again();
  };
  svg.addEventListener("pointerup", end);
  svg.addEventListener("pointercancel", end);
  show();
  return { svg, row, again, over: S("g", {}, svg) };
};
const arrowhead = (parent, [x, y], angle, cls, size = 11) => angle !== null && S("path", { d: `M${size} 0L${-size * 0.8} ${size * 0.75}L${-size * 0.4} 0L${-size * 0.8} ${-size * 0.75}Z`, transform: `translate(${f1(x)} ${f1(y)}) rotate(${f1(angle)})`, class: cls }, parent);
/** The direction of the line at a point, or null if the line stands still there or is too small. */
const heading = (pts, i) => {
  if (X.still(pts, i) || X.tiny(pts)) return null;
  const p = put(pts[i % pts.length]), q = put(pts[(i + 1) % pts.length]);
  return (Math.atan2(q[1] - p[1], q[0] - p[0]) * 180) / Math.PI;
};

export const pieces = {
  draw(box) {
    const says = line();
    const sheet = paper(box, "A sheet on which you draw a closed line", X.lines, (g, pts) => {
      const rows = 160, high = W / rows, runs = {};
      for (let j = 0; j < rows; j++)
        for (const [a, b, n] of X.level(pts, 1 - (j + 0.5) / rows)) if (n) (runs[n] ??= []).push(`M${f1(W * a)} ${f1(j * high)}H${f1(W * b)}v${f1(high + 0.3)}H${f1(W * a)}Z`);
      for (const [n, d] of Object.entries(runs)) S("path", { d: d.join(""), class: `draw__in draw__in--${TINTS[Math.min(3, Math.abs(n))]}${n < 0 ? " draw__in--minus" : ""}` }, g);
      S("path", { d: fine(pts.map(put), "Z"), class: "paper__line" }, g);
      [20, 100, 180].forEach((i) => arrowhead(g, put(pts[i]), heading(pts, i), "paper__arrow"));
      X.labels(pts).forEach((l) => text(g, [put(l.at)[0], put(l.at)[1] + 9], "draw__number", X.say(l.n, 0)));
      says.textContent = X.drawWords(pts);
    });
    box.append(side(note("Draw on the sheet with a finger or with the mouse. When you let go, the line is closed and smoothed."), says, sheet.row));
    sheet.again();
  },

  turn(box) {
    const says = line();
    let way = 0, now = null;
    const sheet = paper(box, "A closed line, and a pencil that moves along it", X.lines, (g, pts) => {
      now = pts;
      S("path", { d: fine(pts.map(put), "Z"), class: "paper__line" }, g);
      move();
    });
    const dial = S("g", { transform: `translate(${W - 58} 58)` }, sheet.svg);
    const move = () => {
      const i = Math.round(way * now.length), g = sheet.over, t = X.turned(now), first = heading(now, 0);
      g.replaceChildren();
      S("path", { d: fine(now.slice(0, i + 1).map(put), i >= now.length ? "Z" : ""), class: "turn__done" }, g);
      arrowhead(g, put(now[i % now.length]), heading(now, i), "turn__pencil", 19);
      dial.replaceChildren();
      S("circle", { r: 44, class: "turn__dial" }, dial);
      const far = t[Math.min(i, now.length)], steps = Math.max(2, Math.ceil(Math.abs(far) * 60)), spiral = Array.from({ length: steps + 1 }, (_, k) => {
        const u = (k / steps) * far, a = (first * Math.PI) / 180 - 2 * Math.PI * u, r = 14 + Math.min(7, 26 / Math.abs(far || 1)) * Math.abs(u);
        return [r * Math.cos(a), r * Math.sin(a)];
      });
      if (!X.tiny(now) && i < X.unclear(now)) S("path", { d: join(spiral), class: "turn__spiral", style: `stroke-width:${f1(Math.min(4, 14 / Math.abs(far || 1)))}` }, dial);
      const here = heading(now, i), a = (here * Math.PI) / 180;
      if (here !== null) seg(dial, [[0, 0], [38 * Math.cos(a), 38 * Math.sin(a)]], "turn__hand");
      says.textContent = X.turnWords(now, i);
    };
    box.append(side(says, slider("The way of the pencil, in percent", 0, 100, 1, 0, (v) => ((way = v / 100), move())), sheet.row));
    sheet.again();
  },

  coin(box) {
    const svg = picture(box, "-250 -250 500 500", "A coin that rolls round another coin"), says = line();
    let R = 1, way = 0, inside = false;
    const g = S("g", {}, svg);
    const draw = () => {
      g.replaceChildren();
      const unit = 235 / (Math.max(R, 1) + 2), at = ([x, y]) => [unit * x, -unit * y];
      if (inside && R <= 1) {
        dot(g, [0, 0], f1(unit * R), "coin__still");
        says.textContent = "On the inside the coin needs a larger ring. Make it larger.";
        return;
      }
      const p = X.roll(R, way, inside), c = at(p.centre), a = (inside ? 180 : 0) + (inside ? -360 : 360) * p.rounds;
      dot(g, [0, 0], f1(unit * R), inside ? "coin__ring" : "coin__still");
      if (way > 0) S("path", { d: join(Array.from({ length: 121 }, (_, k) => at(X.roll(R, (way * k) / 120, inside).centre))), class: "coin__way" }, g);
      dot(g, c, f1(unit), "coin__roll");
      const m = S("g", { transform: `translate(${f1(c[0])} ${f1(c[1])}) rotate(${f1(a)})` }, g);
      seg(m, [[0, unit * 0.45], [0, -unit * 0.62]], "coin__mark");
      S("path", { d: `M0 ${f1(-unit * 0.86)}l${f1(unit * 0.2)} ${f1(unit * 0.32)}h${f1(-unit * 0.4)}Z`, class: "coin__tip" }, m);
      dot(g, at(p.touch), 5, "coin__touch");
      says.textContent = X.coinWords(R, way, inside);
    };
    box.append(side(slider("Way round, in percent", 0, 100, 1, 0, (v) => ((way = v / 100), draw())), slider("Radius of the middle coin", 1, 5, 0.5, 1, (v) => ((R = v), draw())), choice([["out", "Outside"], ["in", "Inside"]], "out", (k) => ((inside = k === "in"), draw())), says));
    draw();
  },

  field(box) {
    const svg = picture(box, "0 0 440 440", "A screen with two lines that leave it on one side and come in on the other"), says = line(), w = 400;
    let one = "1 1", two = "1 2", bend = 0;
    S("rect", { x: 20, y: 20, width: w, height: w, class: "field__screen" }, svg);
    const g = S("g", {}, svg);
    const strokes = (f, cls, n = 900) => {
      let d = "", old = null;
      for (let i = 0; i <= n; i++) {
        const [x, y] = f(i / n), cell = [Math.floor(x), Math.floor(y)], here = `${f1(20 + w * (x - cell[0]))} ${f1(20 + w * (1 - (y - cell[1])))}`;
        d += old && old[0] === cell[0] && old[1] === cell[1] ? `L${here}` : `M${here}`;
        old = cell;
      }
      S("path", { d, class: cls }, g);
    };
    const draw = () => {
      const A = X.numbers(one), B = X.numbers(two);
      g.replaceChildren();
      strokes((t) => X.bright(B, t), "field__bright");
      strokes((t) => X.dark(A, bend, t), "field__dark", 1800);
      for (const { at: [x, y], n } of X.marks(A, B, bend)) {
        const [a, b] = [20 + w * x, 20 + w * (1 - y)];
        dot(g, [a, b], 8, "field__meet");
      }
      // the counts come last, each on the side of its mark where there is most room
      const all = X.marks(A, B, bend).map(({ at: [x, y], n }) => [20 + w * x, 20 + w * (1 - y), n]);
      for (const [a, b, n] of all) if (n > 1) {
        const free = ([x, y]) => (x < 40 || x > 400 || y < 32 || y > 408 ? -1 : Math.min(...all.map(([c, d]) => Math.hypot(c - x, d - y))));
        const [x, y] = [[a + 26, b], [a - 26, b], [a, b + 26], [a, b - 26]].reduce((p, q) => (free(q) > free(p) + 1e-9 ? q : p));
        text(g, [x, y + 7], "field__count", `×${n}`);
      }
      says.textContent = X.fieldWords(A, B, bend);
    };
    const pick = (list, first, act) => choice(list.map((n) => [n, `(${n.replace(" ", ", ")})`]), first, act);
    box.append(side(note("The dark line:"), pick(X.pairs, one, (v) => ((one = v), draw())), note("The bright line:"), pick(X.pairs.slice(0, -1), two, (v) => ((two = v), draw())), slider("Bend the dark line", 0, 100, 5, 0, (v) => ((bend = v / 100), draw())), says));
    draw();
  },

  words(box) {
    const says = line();
    const sheet = paper(box, "A closed line between two nails, and a cut below each nail", X.cords, (g, pts, change) => {
      X.nails.forEach((p, k) => {
        const [x, y] = put(p);
        seg(g, [[x, y], [x, W - 2]], `words__cut words__cut--${"ab"[k]}`);
        text(g, [x + 18, W - 14], `words__name words__name--${"ab"[k]}`, "ab"[k]);
      });
      S("path", { d: fine(pts.map(put), "Z"), class: "paper__line" }, g);
      [30, 110, 190].forEach((i) => arrowhead(g, put(pts[i]), heading(pts, i), "paper__arrow"));
      X.nails.forEach((p, k) => dot(g, put(p), 11, `words__nail words__nail--${"ab"[k]}`));
      dot(g, put(pts[0]), 8, "words__start");
      says.textContent = X.wordWords(pts) + change;
    }, X.wordChange);
    box.append(side(note("Draw a line of your own. When you let go, it is closed and smoothed, and only the line that you see then counts. Smoothing can change where the line begins and which nails it goes round. The white point is its beginning."), says, sheet.row));
    sheet.again();
  },

  cards(box) {
    const svg = picture(box, "0 0 640 260", "A row of places, and bows that show where the two shuffles carry the cards"), says = line();
    let w = "abAB", done = 0;
    const g = S("g", {}, svg);
    const bow = (at, from, to, k, wished) => {
      const up = k === 0 ? -1 : 1, a = at(from), b = at(to), h = Math.min(130, (wished ? 26 : 44) + 17 * Math.abs(to - from)), y = 130 + up * 24;
      if (from === to) return;
      const mid = [(a + b) / 2, y + up * h * 0.75];
      S("path", { d: `M${f1(a)} ${y}C${f1(a)} ${f1(y + up * h)} ${f1(b)} ${f1(y + up * h)} ${f1(b)} ${y}`, class: `cards__bow cards__bow--${"ab"[k]}${wished ? "" : " cards__bow--free"}` }, g);
      arrowhead(g, mid, to > from ? 0 : 180, `cards__head cards__head--${"ab"[k]}${wished ? "" : " cards__head--free"}`, 9);
    };
    const draw = () => {
      g.replaceChildren();
      const n = w.length, here = X.carry(w.slice(0, (done = Math.min(done, n))), 0, X.shuffles(w)).at(-1), at = (i) => 320 + (i - n / 2) * Math.min(86, 560 / Math.max(1, n)), s = X.shuffles(w);
      ["a", "b"].forEach((c, k) => s[c].to.forEach((to, from) => bow(at, from, to, k, s[c].wish.some(([p, q]) => p === from && q === to))));
      for (let i = 0; i <= n; i++) {
        S("rect", { x: f1(at(i) - 17), y: 108, width: 34, height: 44, rx: 5, class: i === here ? "cards__card cards__card--first" : "cards__card" }, g);
        text(g, [at(i), 138], i === here ? "cards__place cards__place--first" : "cards__place", String(i));
      }
      const way = X.carry(w, 0);
      says.textContent = n ? `Word: ${X.show(w)}. ${done ? `After ${X.show(w.slice(0, done))} the first card is at the place ${way[done]}.` : "The first card is still at the place 0."}` : "Begin with a letter.";
      next.disabled = done >= n;
      keys.forEach(([b, c]) => (b.disabled = n >= 8 || X.short(w + c).length <= n));
    };
    const keys = ["a", "A", "b", "B"].map((c) => {
      const b = el(`<button type="button" class="cards__key cards__key--${c.toLowerCase()}">${X.show(c)}</button>`);
      b.setAttribute("aria-label", c === c.toLowerCase() ? c : `${c.toLowerCase()} reversed`);
      b.addEventListener("click", () => ((w += c), (done = 0), draw()));
      return [b, c];
    });
    const row = el('<div class="cards__keys"></div>'), undo = el('<button type="button" class="cards__key">Take the last letter away</button>');
    undo.addEventListener("click", () => ((w = w.slice(0, -1)), (done = 0), draw()));
    const next = el('<button type="button" class="cards__key cards__key--go">Do the next letter</button>'), again = el('<button type="button" class="cards__key">From the start</button>');
    next.addEventListener("click", () => ((done += 1), draw()));
    again.addEventListener("click", () => ((done = 0), draw()));
    row.append(...keys.map(([b]) => b), undo, next, again);
    box.append(side(note("The bows above belong to $a$, the bows below to $b$. For $a^{-1}$ and $b^{-1}$ go against the arrows."), row, says));
    draw();
  },

  /** The three moves: what lies below is drawn first, and what lies above cuts a gap into it. */
  shadows(box) {
    const svg = picture(box, "-160 -125 320 250", "Two or three pieces of a rope, and one of them moves"), says = line();
    let kind = "loop", at = 0;
    const strand = ({ points, name, colour: c, gap }) => {
      if (gap) S("path", { d: join(gap === "all" ? points : gap), class: "shadows__gap" }, svg);
      S("path", { d: join(points), class: `shadows__line shadows__line--${c}` }, svg);
      if (name) text(svg, name[1], "shadows__name", name[0]);
    };
    const draw = () => {
      svg.replaceChildren();
      X.move(kind, at).forEach(strand);
      says.textContent = X.moveWords(kind, at);
    };
    const s = slider("Before and after", 0, 100, 1, 0, (v) => ((at = v / 100), draw()));
    box.append(side(choice([["loop", "A small loop"], ["over", "Over another piece"], ["across", "Across a crossing"]], kind, (k) => ((kind = k), draw())), s, says));
    draw();
  },

  /** Two times on a line that does not meet itself, as a point of a triangle, and the direction between the two places. */
  pairs(box) {
    const svg = picture(box, "0 -40 560 322", "A closed line with two places on it, and a triangle whose points are pairs of times"), says = line();
    let way = "short", at = 0;
    const L = ([x, y]) => [150 + 92 * x, 235 - 92 * y], T = ([s, t]) => [340 + 190 * s, 230 - 190 * t];
    const draw = () => {
      svg.replaceChildren();
      const pair = X.pairAt(way, at), [p, q] = pair.map(X.bean), a = X.sight(pair), to = L(q), from = L(p), v = [Math.cos(a), -Math.sin(a)];
      S("path", { d: `${join(Array.from({ length: 241 }, (_, i) => L(X.bean(i / 240))))}Z`, class: "pairs__line" }, svg);
      S("path", { d: `M${T([0, 0])}L${T([0, 1])}L${T([1, 1])}Z`, class: "pairs__area" }, svg);
      S("path", { d: way === "short" ? `M${T([0, 0])}L${T([1, 1])}` : `M${T([0, 0])}L${T([0, 1])}L${T([1, 1])}`, class: "pairs__way" }, svg);
      S("path", { d: `M${from}L${to}`, class: "pairs__sight" }, svg);
      const tip = [from[0] + 58 * v[0], from[1] + 58 * v[1]];
      S("path", { d: `M${from}L${tip}`, class: "pairs__arrow" }, svg);
      arrowhead(svg, tip, (Math.atan2(v[1], v[0]) * 180) / Math.PI, "pairs__tip", 11);
      dot(svg, from, 7, "pairs__early");
      dot(svg, to, 7, "pairs__late");
      dot(svg, T(pair), 7, "pairs__pair");
      text(svg, [T([0, 0])[0], 254], "pairs__name", "(0, 0)");
      text(svg, [T([0, 1])[0], 28], "pairs__name", "(0, 1)");
      text(svg, [T([1, 1])[0] - 6, 28], "pairs__name", "(1, 1)");
      says.textContent = X.pairWords(way, at);
    };
    const s = slider("Along the way, in percent", 0, 100, 1, 0, (v) => ((at = v / 100), draw()));
    box.append(side(choice([["short", "Along the side s = t"], ["long", "Over the corner (0, 1)"]], way, (k) => ((way = k), draw())), s, says));
    draw();
  },

  knot(box) {
    const svg = picture(box, "-165 -165 330 330", "The shadow of a rope, in arcs"), says = line();
    let name = "first", colours = [0, 0, 0];
    const at = (p) => [50 * p[0], -50 * p[1]];
    const draw = () => {
      const R = X.ropes[name], n = R.line.length, ok = X.fits(R, colours), had = arcs.findIndex((a) => a === svg.getRootNode().activeElement);
      svg.replaceChildren();
      R.rules.forEach((r, i) => dot(svg, at(r.at), 25, ok[i] ? "knot__fits" : "knot__fails"));
      arcs = R.gaps.map((end, i) => {
        const start = R.gaps[(i + R.arcs - 1) % R.arcs], long = (end - start + n) % n, pts = Array.from({ length: long - 25 }, (_, k) => at(R.line[(start + 13 + k) % n])), d = join(pts);
        const g = S("g", { class: `knot__arc knot__arc--${colours[i]}`, tabindex: 0 }, svg);
        S("path", { d, class: "knot__touch" }, g);
        S("path", { d, class: "knot__line" }, g);
        press(g, `Arc ${i + 1} of ${R.arcs}, colour ${colours[i] + 1}`, () => ((colours[i] = (colours[i] + 1) % 3), draw()));
        return g;
      });
      if (had >= 0) arcs[had]?.focus();
      says.textContent = X.knotWords(R, colours);
    };
    let arcs = [];
    box.append(side(choice(Object.entries(X.ropes).map(([k, r]) => [k, r.name]), name, (k) => ((name = k), (colours = Array(X.ropes[k].arcs).fill(0)), draw())), says));
    draw();
  },
};
