// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip, inline } from "../draw.js";
import * as X from "./math.js";

const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const says = (node, words) => (node.innerHTML = inline(words));
const quiet = (words) => el(`<p class="quiet">${inline(words)}</p>`);
const path = (pts) => pts.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");

/** Five friends who walk to the middles of their ropes. With `parts` the slanted pentagon and the slanted star are drawn too. */
const friends = (box, parts) => {
  const svg = picture(box, "0 0 760 400", "Five friends and their ropes, and the same form enlarged"), words = line(), TANGLE = [[70, 120], [310, 240], [110, 350], [230, 60], [250, 350]];
  let first = TANGLE.map((p) => [...p]), P = first, n = 0;
  const back = S("g", {}, svg), grips = first.map((_, k) => grip(svg, { label: () => `Friend ${k}`, cls: "field__grip", step: 12, at: () => P[k], to: ([x, y]) => {
    P = P.map((p, i) => (i === k ? [Math.min(350, Math.max(30, x)), Math.min(380, Math.max(40, y))] : p));
    (first = P), (n = 0), draw();
  } }));
  const draw = () => {
    back.replaceChildren();
    const m = X.middle(P), big = Math.max(...P.map((p) => Math.hypot(p[0] - m[0], p[1] - m[1]))) || 1, at = ([x, y]) => [570 + (150 * x) / big, 215 + (150 * y) / big], Q = P.map((p) => at([p[0] - m[0], p[1] - m[1]]));
    text(back, [190, 22], "field__num", "in the field"), text(back, [570, 22], "field__num", "enlarged");
    S("path", { d: "M380 30V390", class: "field__wall" }, back);
    S("path", { d: `${path(first)}Z`, class: "field__rope field__rope--old" }, back);
    S("path", { d: `${path(P)}Z`, class: "field__rope" }, back);
    if (parts) {
      const { A, B } = X.split(P);
      S("path", { d: `${path(A.map(at))}Z`, class: "field__part" }, back), S("path", { d: `${path(B.map(at))}Z`, class: "field__part field__part--star" }, back);
    }
    S("path", { d: `${path(Q)}Z`, class: "field__rope field__rope--big" }, back);
    Q.forEach(([x, y], k) => (S("circle", { cx: x, cy: y, r: 15, class: "field__friend" }, back), text(back, [x, y + 6], "field__name", k)));
    grips.forEach((g) => (g.draw(), g.setAttribute("visibility", n ? "hidden" : "visible")));
    if (n) P.forEach(([x, y]) => S("circle", { cx: x, cy: y, r: 6, class: "field__friend" }, back));
    else P.forEach(([x, y], k) => text(back, [x + 22, y - 12], "field__name", k));
    says(words, parts ? X.partWords(P, n) : X.fieldWords(first, P, n));
  };
  const set = (Q) => ((first = P = Q), (n = 0), draw());
  const ring = (k) => [0, 1, 2, 3, 4].map((i) => [190 + 130 * Math.sin((2 * Math.PI * k * i) / 5), 215 - 130 * Math.cos((2 * Math.PI * k * i) / 5)]);
  box.append(words, buttons([["Signal", () => (n > 19 ? says(words, "This picture stops after twenty signals.") : ((P = X.walk(P)), n++, draw()))], ["Back to the beginning", () => set(first)], ["A new tangle", () => set(first.map(() => [40 + 300 * Math.random(), 50 + 320 * Math.random()]))], ...(parts ? [["A regular star", () => set(ring(2))]] : [])]));
  if (parts) box.append(el('<p class="quiet"><span class="field__key"></span>the slanted pentagon <span class="field__key field__key--star"></span>the slanted star</p>'));
  draw();
};
/** The triangle of all populations. With `more` a win can count more than a loss, and the product is told. */
const triangle = (box, more) => {
  const svg = picture(box, "0 0 760 420", "The triangle of all populations"), words = line(), K = [[380, 34], [160, 400], [600, 400]];
  let p = [0.4, 0.33, 0.27], way = [p], w = more ? 2 : 1, h = 0.4;
  const at = ([x, y, z]) => [0, 1].map((c) => x * K[0][c] + y * K[1][c] + z * K[2][c]);
  const from = ([X0, Y0]) => {
    const x = (400 - Y0) / 366, z = (X0 - 160 - 220 * x) / 440;
    return [x, 1 - x - z, z];
  };
  S("path", { d: `${path(K)}Z`, class: "game__field" }, svg);
  for (const [k, x, y] of [["rock", 440, 40], ["paper", 104, 396], ["scissors", 664, 396]]) text(svg, [x, y], "game__num", k);
  const back = S("g", {}, svg), hand = grip(svg, { label: () => "The population", cls: "game__grip", step: 10, at: () => at(way.at(-1)), to: (q) => {
    // on the cross the three shares are exactly equal
    const c = at([1 / 3, 1 / 3, 1 / 3]), s = Math.hypot(q[0] - c[0], q[1] - c[1]) < 7.2 ? [1 / 3, 1 / 3, 1 / 3] : from(q);
    if (Math.min(...s) < 0.02) return;
    (p = s), (way = [p]), draw();
  } });
  const draw = () => {
    back.replaceChildren();
    const c = at([1 / 3, 1 / 3, 1 / 3]);
    S("path", { d: `M${c[0] - 8} ${c[1]}h16M${c[0]} ${c[1] - 8}v16`, class: "game__middle" }, back);
    S("path", { d: path(way.map(at)), class: "game__way" }, back);
    hand.draw(), says(words, X.gameWords(way, more));
  };
  const years = (k) => {
    if (way.length > 1000) return says(words, "A thousand years have gone by. Begin again.");
    for (let i = 0; i < k; i++) {
      const next = X.year(way.at(-1), w, h);
      // a border chosen well above the smallest number of the computer
      if (Math.min(...next) < 1e-300) return draw(), says(words, `Year ${way.length - 1}. Next year a share would be smaller than one divided by a one with $300$ zeros. Here this picture stops. In the model the share is still more than $0$.`);
      way.push(next);
    }
    draw();
  };
  const start = () => ((way = [p]), draw());
  box.append(words, buttons([["One year", () => years(1)], ["Ten years", () => years(10)], ["A hundred years", () => years(100)], ["Begin again", start]]), ...(more ? [quiet("What a win counts:"), choice([[1, "$1$"], [1.5, "$1.5$"], [2, "$2$"]], w, (v) => ((w = v), start()))] : []), quiet("How strongly one reacts, $h$:"), choice([0.1, 0.4, 0.5, 0.6, 0.9].map((v) => [v, `$${v}$`]), 0.4, (v) => ((h = v), start())));
  draw();
};

export const pieces = {
  strip(box) {
    const ROWS = 7, svg = picture(box, `0 0 760 ${ROWS * 38 + 40}`, "The strip of paper after each fold"), words = line();
    let p = 1, n = 3, first = 0.5, way = [first], sides = [];
    const x = (v) => 50 + 660 * v;
    const start = () => ((way = [first]), (sides = []), draw());
    const draw = () => {
      svg.replaceChildren();
      const from = Math.max(0, way.length - ROWS);
      S("path", { d: `M${x(p / n)} 26V${ROWS * 38 + 34}`, class: "strip__goal" }, svg);
      text(svg, [x(p / n), 18], "strip__num", `${p}/${n}`), text(svg, [50, 18], "strip__num", "0"), text(svg, [710, 18], "strip__num", "1");
      way.slice(from).forEach((v, i) => {
        const y = 30 + i * 38, now = from + i === way.length - 1;
        S("rect", { x: 50, y, width: 660, height: 26, class: `strip__paper${now ? " strip__paper--now" : ""}` }, svg);
        S("path", { d: `M${x(v).toFixed(1)} ${y - 3}V${y + 29}`, class: `strip__mark${now ? " strip__mark--now" : ""}` }, svg);
        text(svg, [24, y + 19], "strip__num", from + i ? sides[from + i - 1] : "start");
      });
      says(words, X.stripWords(way, p, n));
    };
    const go = (side) => (way.length > 40 ? says(words, "Forty folds. No paper bears more.") : (way.push(X.fold(way.at(-1), side)), sides.push(side), draw()));
    box.append(words, buttons([["Right edge to the mark, $R$", () => go("R")], ["Left edge to the mark, $L$", () => go("L")], ["Begin again", start]]), slider("The first guess:", 1, 99, 1, 50, (v) => ((first = v / 100), start())), quiet("Which place do you look for? This moves the dashed line."), choice([["1/3", "$\\frac13$"], ["1/5", "$\\frac15$"], ["1/7", "$\\frac17$"], ["2/9", "$\\frac29$"]], "1/3", (v) => (([p, n] = v.split("/").map(Number)), start())));
    draw();
  },

  ladder(box) {
    const words = line(), list = el('<ol class="ladder__rows"></ol>');
    let first = 1, n = 0;
    const start = () => ((n = 0), draw());
    const draw = () => {
      const all = X.ladder(first, n), from = Math.max(0, all.length - 9), last = all.at(-1);
      list.innerHTML = '<li class="ladder__head"><span>step</span><span>number</span><span>error</span><span>factor</span></li>' + all.slice(from).map((r, i) => `<li><span>${from + i}</span><span>${X.show(r.x, 7)}</span><span>${X.errorWords(r.x - X.PHI)}</span><span>${r.factor === null ? "" : X.show(r.factor)}</span></li>`).join("");
      says(words, last.x === 0 ? `After ${all.length === 2 ? "one step" : `${all.length - 1} steps`} the number is $0$, and one over $0$ does not exist. The walk ends here.` : n ? `After ${n === 1 ? "one step" : `${n} steps`} the number is $${X.show(last.x, 7)}$.` : `The beginning is $${X.show(first, 2)}$.`);
    };
    const go = (k) => {
      if (n >= 40) return says(words, "This table stops after forty steps.");
      // a walk that has met 0 has no further steps
      (n = Math.min(40, n + k, X.ladder(first, 40).length - 1)), draw();
    };
    box.append(words, buttons([["One step", () => go(1)], ["Five steps", () => go(5)], ["Begin again", start]]), list, quiet("The beginning:"), choice([1, 100, 0.01, -0.5, -0.62, -3].map((v) => [v, `$${v}$`]), 1, (v) => ((first = v), start())));
    draw();
  },

  mill(box) {
    const svg = picture(box, "0 0 760 380", "The walk on the bent line, and the same walk in the new names"), words = line(), R = 130, C = [190, 200];
    let a10 = 10, first = 2, way = [2];
    const SPECIAL = [[10, 1], [14, Math.SQRT2], [16, X.PHI], [17, Math.sqrt(3)]], a = () => SPECIAL.find(([k]) => k === a10)?.[1] ?? a10 / 10;
    const on = (c, t) => [c[0] + R * Math.sin(t), c[1] + R * Math.cos(t)];
    const start = () => ((way = [first]), draw());
    const draw = () => {
      svg.replaceChildren();
      S("circle", { cx: C[0], cy: C[1], r: R, class: "mill__ring" }, svg);
      for (const [v, w] of [[0, "0"], [1, "1"], [-1, "−1"], [Infinity, "∞"], [3, "3"], [-3, "−3"]]) {
        const t = X.angle(v), [x, y] = on(C, t);
        S("circle", { cx: x, cy: y, r: 3, class: "mill__tick" }, svg);
        text(svg, [C[0] + (R + 24) * Math.sin(t), C[1] + (R + 24) * Math.cos(t) + 6], "mill__num", w);
      }
      const A = a();
      text(svg, [190, 24], "mill__num", "the numbers"), text(svg, [570, 24], "mill__num", "their new names");
      if (A >= 2) for (const p of new Set([(A + Math.sqrt(A * A - 4)) / 2, (A - Math.sqrt(A * A - 4)) / 2])) { const [x, y] = on(C, X.angle(p)); S("circle", { cx: x, cy: y, r: 13, class: "mill__rest" }, svg); }
      const names = way.map((x) => X.name(A, x)), D = [570, 200];
      let place;
      if (A < 2) {
        S("circle", { cx: D[0], cy: D[1], r: R, class: "mill__ring" }, svg);
        place = names.map((t) => on(D, t));
      } else if (A === 2) {
        const t = names.at(-1), mid = t === Infinity ? 0 : Math.round(t > 5 ? t - 5 : t < -5 ? t + 5 : 0);
        S("path", { d: "M400 200H740", class: "mill__ring" }, svg);
        for (const k of [-5, 0, 5]) S("path", { d: `M${570 + 28 * k} 190V210`, class: "mill__ring" }, svg), text(svg, [570 + 28 * k, 236], "mill__num", String(mid + k).replace("-", "−"));
        place = names.map((t) => (t === Infinity ? null : [570 + 28 * (t - mid), 200]));
      } else {
        const l = names.map((u) => (u ? Math.log10(Math.abs(u)) : -99));
        for (const [y, s] of [[160, "+"], [240, "−"]]) S("path", { d: `M400 ${y}H740`, class: "mill__ring" }, svg), text(svg, [388, y + 6], "mill__num", s);
        for (const k of [-4, -2, 0, 2]) S("path", { d: `M${620 + 40 * k} 236V244`, class: "mill__ring" }, svg), text(svg, [620 + 40 * k, 272], "mill__num", ["0.0001", "0.01", "1", "100"][(k + 4) / 2]);
        place = l.map((v, i) => [620 + 40 * v, names[i] >= 0 ? 160 : 240]);
      }
      const from = Math.max(0, way.length - 12), n = way.length - 1;
      way.forEach((x, i) => {
        if (i < from) return;
        const cls = i === n ? "mill__dot mill__dot--now" : "mill__dot", fade = 0.25 + (0.75 * (i - from + 1)) / (n - from + 1), [p, q] = on(C, X.angle(x));
        S("circle", { cx: p.toFixed(1), cy: q.toFixed(1), r: i === n ? 10 : 7, class: cls, opacity: fade.toFixed(2) }, svg);
        const b = place[i];
        if (b && b[0] > 395 && b[0] < 750) S("circle", { cx: b[0].toFixed(1), cy: b[1].toFixed(1), r: i === n ? 10 : 7, class: cls, opacity: fade.toFixed(2) }, svg);
      });
      const b = place[n], seen = b && b[0] > 395 && b[0] < 750;
      says(words, X.millWords(A, way) + (seen ? "" : " Its new name lies outside the picture on the right."));
      label.innerHTML = inline(SPECIAL.some(([k]) => k === a10) && a10 !== 10 ? `Now $a = ${(Math.floor(A * 1e6) / 1e6).toFixed(6)}\\dots$.` : `Now $a = ${(a10 / 10).toFixed(1)}$.`.replace("-", "−"));
    };
    const label = el('<p class="quiet"></p>'), go = () => (way.length > 60 ? says(words, "Sixty steps. Begin again, or change $a$.") : (way.push(clean(X.mill(a(), way.at(-1)))), draw()));
    // a number that should be 0 or ∞ misses it by a hair on a computer
    const clean = (x) => (Math.abs(x) < 1e-12 ? 0 : Math.abs(x) > 1e12 ? Infinity : x);
    box.append(words, buttons([["One step", go], ["Begin again", start]]), slider("The number $a$:", -9, 30, 1, a10, (v) => ((a10 = v), start())), label, quiet("The beginning:"), choice([[2, "$2$"], [3, "$3$"], [0.5, "$0.5$"], [0.9, "$0.9$"], [-1, "$-1$"]], 2, (v) => ((first = v), start())));
    draw();
  },

  field(box) {
    friends(box, false);
  },

  parts(box) {
    friends(box, true);
  },

  machine(box) {
    const words = line(), list = el('<ol class="machine__rows"></ol>');
    let digits = 8, n = 3, all;
    const draw = () => {
      const some = all.slice(0, n), from = Math.max(0, n - 10);
      list.innerHTML = '<li class="machine__head"><span>number</span><span>with digits</span><span>exact fractions</span></li>' + some.slice(from).map(([a, b], i) => `<li><span>${from + i}</span><span class="machine__a">${X.decimal(a, 8)}</span><span>${X.decimal(b, 8)}</span></li>`).join("");
      says(words, X.machineWords(some, digits));
    };
    const start = () => ((n = 3), (all = X.rows(digits, 61)), draw());
    const go = (k) => (n >= 61 ? says(words, "This table stops at the number 60.") : ((n = Math.min(61, n + k)), draw()));
    box.append(words, buttons([["Next number", () => go(1)], ["Five more", () => go(5)], ["Begin again", start]]), list, quiet("How many digits does the computer keep?"), choice([8, 16, 30].map((v) => [v, `$${v}$`]), 8, (v) => ((digits = v), start())));
    start();
  },

  game(box) {
    triangle(box, false);
  },

  help(box) {
    triangle(box, true);
  },

  disc(box) {
    const svg = picture(box, "0 0 760 470", "The places of a walk under a turn with a small square"), words = line();
    let name = "2/5", r = 20;
    const draw = () => {
      svg.replaceChildren();
      const u = 410, o = [380, 235], W = X.spin(X.angles[name], r / 100);
      S("path", { d: "M80 235H680M380 10V460", class: "disc__axis" }, svg);
      S("circle", { cx: 380, cy: 235, r: (u * r) / 100, class: "disc__ring" }, svg);
      S("path", { d: W.way.map(([x, y]) => [o[0] + u * x, o[1] - u * y]).filter(([x, y]) => x > 4 && x < 756 && y > 4 && y < 466).map(([x, y]) => `M${x.toFixed(1)} ${y.toFixed(1)}h0`).join(""), class: "disc__dots" }, svg);
      S("circle", { cx: o[0] + u * (r / 100), cy: 235, r: 7, class: "disc__first" }, svg);
      says(words, X.discWords(W));
    };
    box.append(words, slider("Distance of the start:", 2, 45, 1, r, (v) => ((r = v), draw())), quiet("The angle $\\alpha$ in full turns:"), choice([["1/3", "$\\frac13$"], ["2/5", "$\\frac25$"], ["golden", "$0.618\\dots$, golden"], ["root", "$0.414\\dots = \\sqrt2 - 1$"]], "2/5", (v) => ((name = v), draw())));
    draw();
  },
};
