// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, el, picture, line, buttons, choice, slider, grip, press, inline } from "../draw.js";
import * as X from "./math.js";

const text = (parent, [x, y], cls, words) => (S("text", { x: x.toFixed(1), y: y.toFixed(1), class: cls }, parent).textContent = words);
const says = (node, words) => (node.innerHTML = inline(words));
const quiet = (words) => el(`<p class="quiet">${inline(words)}</p>`);
const path = (pts) => pts.map(([x, y], i) => `${i ? "L" : "M"}${x.toFixed(1)} ${y.toFixed(1)}`).join("");
const clip = (v, a, b) => Math.min(b, Math.max(a, v));

/** Three villages and a well. With `arrows` the ways are measured along the arrows of the best place. */
const village = (box, arrows) => {
  // the arrows are 62 long and need a margin, and the bars stand below them
  const svg = picture(box, arrows ? "-45 -45 790 585" : "0 0 700 480", "Three villages and a well"), low = arrows ? 500 : 448, words = line(), U = 80, LONGEST = 3 * Math.hypot(650, 390); // three pipes across the whole field
  let A = [[90, 380], [360, 60], [620, 330]], P = [520, 200];
  const back = S("g", {}, svg), front = S("g", { class: "towns__front" }, svg), stay = ([x, y]) => [Math.round(clip(x, 25, 675)), Math.round(clip(y, 25, 415))];
  const homes = A.map((_, i) => grip(svg, { label: () => `Village ${i + 1}`, cls: "towns__home", step: 10, at: () => A[i], to: (p) => ((A[i] = stay(p)), draw()) }));
  const well = grip(svg, { label: () => "The well", cls: "towns__well", step: 5, at: () => P, to: (p) => ((P = stay(p)), draw()) });
  const draw = () => {
    back.replaceChildren(), front.replaceChildren();
    const e = arrows ? X.best(A).arrows : null;
    for (const a of A) S("path", { d: path([P, a]), class: "towns__pipe" }, back);
    const bar = (y, l, cls) => S("path", { d: `M20 ${y}H${20 + 660 * Math.min(1, l / LONGEST)}`, class: cls }, back);
    bar(low, X.total(P, A), "towns__sum");
    if (e) {
      bar(low + 20, X.shadow(A, e), "towns__sum towns__sum--arrows");
      for (const d of e) if (Math.hypot(...d) > 0.02) {
        const [x, y] = [P[0] + 62 * d[0], P[1] + 62 * d[1]], n = [-d[1], d[0]];
        S("path", { d: `${path([P, [x, y]])}M${x - 12 * d[0] + 7 * n[0]} ${y - 12 * d[1] + 7 * n[1]}L${x} ${y}L${x - 12 * d[0] - 7 * n[0]} ${y - 12 * d[1] - 7 * n[1]}`, class: "towns__arrow" }, front);
      }
    }
    homes.forEach((h) => h.draw()), well.draw();
    says(words, X.townWords(P, A, e, U));
  };
  box.append(words);
  draw();
};

export const pieces = {
  clones(box) {
    const U = 52, svg = picture(box, "0 0 470 450", "A board that begins in the corner at the lower left and goes on to the right and upwards"), words = line(), cells = {};
    let three = false, set = X.begin(false), old = [];
    svg.classList.add("clones__board");
    const go = (at) => {
      const next = X.split(set, at);
      if (typeof next === "string") return says(words, next);
      old.push(set), (set = next), draw();
    };
    for (let j = X.SIZE - 1; j >= 0; j--) for (let i = 0; i < X.SIZE; i++) {
      const at = `${i},${j}`, x = 30 + U * i, y = 8 + U * (X.SIZE - 1 - j), g = S("g", {}, svg);
      S("rect", { x, y, width: U, height: U, class: `clones__field${X.MARKED.includes(at) ? " clones__field--marked" : ""}` }, g);
      S("circle", { cx: x + U / 2, cy: y + U / 2, r: 17, class: "clones__clone" }, g);
      press(g, "", () => go(at));
      cells[at] = g;
    }
    S("path", { d: `M30 2V${8 + U * X.SIZE}H466`, class: "clones__wall" }, svg);
    const draw = () => {
      for (const at in cells) {
        const on = set.has(at), [i, j] = at.split(",").map(Number);
        cells[at].classList.toggle("clones__on", on);
        cells[at].setAttribute("aria-label", `Column ${i + 1}, row ${j + 1}: ${on ? "a clone" : "free"}`);
        cells[at].setAttribute("tabindex", on ? "0" : "-1");
      }
      says(words, X.cloneWords(set, old.length));
    };
    const start = () => ((set = X.begin(three)), (old = []), draw());
    box.append(words, buttons([["Take one move back", () => old.length && ((set = old.pop()), draw())], ["Begin again", start]]), choice([[false, "One clone"], [true, "Three clones"]], false, (v) => ((three = v), start())));
    draw();
  },

  mix(box) {
    const svg = picture(box, "0 0 640 500", "Sugar to the right, acid upwards, the four bottles and the order"), words = line(), U = 44, at = ([x, y]) => [60 + U * x, 450 - U * y];
    let order = [5, 3];
    for (let k = 0; k <= 12; k += 2) text(svg, [at([k, 0])[0], 480], "mix__num", k);
    for (let k = 2; k <= 10; k += 2) text(svg, [34, at([0, k])[1] + 6], "mix__num", k);
    S("path", { d: `M60 10V450H${60 + U * 12.6}`, class: "mix__axis" }, svg);
    const back = S("g", {}, svg);
    for (const [name, x, y] of X.BOTTLES) {
      const [u, v] = at([x, y]);
      S("circle", { cx: u, cy: v, r: 9, class: "mix__bottle" }, svg), text(svg, name === "water" ? [u + 42, v - 12] : [u + (name === "lemon" ? -8 : 20), v - 16], "mix__name", name);
    }
    const hand = grip(svg, { label: () => `The order: sugar ${order[0]}, acid ${order[1]}`, cls: "mix__grip", step: U / 2, at: () => at(order), to: ([u, v]) => {
      (order = [clip(Math.round((u - 60) / U * 2) / 2, 0, 12), clip(Math.round((450 - v) / U * 2) / 2, 0, 9.5)]), draw();
    } });
    const draw = () => {
      back.replaceChildren();
      const s = X.shares(order), v = X.wall(order);
      if (s && s.length > 1) S("path", { d: `${path(s.map(([i]) => at(X.BOTTLES[i].slice(1))))}Z`, class: "mix__used" }, back);
      if (v) {
        const [a, b] = v.w, n = a * a + b * b, p = [(a * v.c) / n, (b * v.c) / n];
        S("clipPath", { id: "mix-sheet" }, back).append(S("rect", { x: 60, y: 10, width: 570, height: 440 }));
        S("path", { d: path([at([p[0] - 3 * b, p[1] + 3 * a]), at([p[0] + 3 * b, p[1] - 3 * a])]), class: "mix__wall", "clip-path": "url(#mix-sheet)" }, back);
      }
      hand.draw(), says(words, X.mixWords(order));
    };
    box.append(words), draw();
  },

  fingers(box) {
    const svg = picture(box, "0 0 640 230", "What you won or lost in the last rounds"), words = line(), SHOWN = 24;
    let moves, wins, sum, n, last, k = 30;
    const play = (mine, other) => ((last = [mine, other]), (n += 1), (sum += X.WIN[mine][other]), wins.push(X.WIN[mine][other]), moves.push(mine), wins.length > SHOWN && wins.shift());
    const draw = () => {
      svg.replaceChildren();
      wins.forEach((w, i) => S("rect", { x: 40 + 24 * i, y: w > 0 ? 100 - 28 * w : 100, width: 18, height: 28 * Math.abs(w), class: w > 0 ? "fingers__won" : "fingers__lost" }, svg));
      S("path", { d: "M30 100H620", class: "fingers__line" }, svg), text(svg, [18, 24], "fingers__num", "+3"), text(svg, [18, 216], "fingers__num", "−4");
      says(words, X.fingerWords(n, sum, last));
    };
    const own = (m) => () => (play(m, X.answer(X.habit(moves.slice(-60)))), draw());
    const lot = (r) => () => {
      for (let i = 0; i < r; i++) play(Math.random() * 60 < k ? 0 : 1, X.answer(k / 60));
      draw();
    };
    const start = () => ((moves = []), (wins = []), (sum = 0), (n = 0), (last = null));
    const tell = quiet(""), say = () => says(tell, `The lot says "one" in $${k}$ of $60$ cases.`);
    say();
    box.append(words, quiet("The columns are your last rounds: up what you won, down what you lost. You show"), buttons([["one finger", own(0)], ["two fingers", own(1)]]), slider("How often the lot says one finger:", 0, 60, 1, 30, (v) => ((k = v), say())), tell, quiet("Let the lot play"), buttons([["one round", lot(1)], ["$100$ rounds", lot(100)], ["$10\\,000$ rounds", lot(10000)], ["Begin again", () => (start(), draw())]]));
    start(), draw();
  },

  towns(box) {
    village(box, false);
  },

  arrows(box) {
    village(box, true);
  },

  rain(box) {
    const svg = picture(box, "0 0 700 400", "Threads of rain, and a net seen from the side"), words = line(), THREADS = Array.from({ length: 27 }, (_, i) => 25 + 25 * i);
    let knots = [[240, 250], [350, 300], [470, 230]];
    const ends = [[137, 200], [563, 200]], all = () => [ends[0], ...knots, ends[1]];
    for (const x of THREADS) S("path", { d: `M${x} 5V395`, class: "rain__thread" }, svg);
    const net = S("path", { class: "rain__net" }, svg);
    for (const [x, y] of ends) S("rect", { x: x - 10, y: y - 10, width: 20, height: 20, class: "rain__end" }, svg);
    const hands = knots.map((_, i) => grip(svg, { label: () => `Knot ${i + 1}`, cls: "rain__knot", step: 10, at: () => knots[i], to: ([x, y]) => ((knots[i] = [clip(x, 15, 685), clip(y, 15, 385)]), draw()) }));
    const draw = () => (net.setAttribute("d", path(all())), hands.forEach((h) => h.draw()), says(words, X.rainWords(all(), THREADS)));
    box.append(words), draw();
  },

  road(box) {
    const svg = picture(box, "0 0 700 330", "The best plans of both sides, as needles above and below a line"), words = line(), MAX = 33;
    let kind = "distance", n = 3;
    const draw = () => {
      svg.replaceChildren();
      const { at, first, second } = X.plans(kind, n), x = (v) => (kind === "larger" ? 40 + (620 * (v - 1)) / (MAX - 1) : 40 + 620 * v);
      S("path", { d: "M25 160H675", class: "road__line" }, svg);
      at.forEach((v, i) => {
        S("circle", { cx: x(v), cy: 160, r: 4, class: "road__place" }, svg);
        if (first[i]) S("path", { d: `M${x(v)} 156V${156 - 125 * first[i]}`, class: "road__first" }, svg);
        if (second[i]) S("path", { d: `M${x(v)} 164V${164 + 125 * second[i]}`, class: "road__second" }, svg);
      });
      text(svg, [350, 20], "road__num", kind === "larger" ? "you" : "who hides"), text(svg, [350, 316], "road__num", kind === "larger" ? "the other one" : "who digs");
      says(words, X.roadWords(kind, n));
    };
    box.append(words, quiet("What the upper side wins from the lower one:"), choice(Object.entries(X.GAMES).map(([k, g]) => [k, g.name]), kind, (v) => ((kind = v), draw())), quiet("The number of places:"), choice([3, 5, 9, 17, 33].map((v) => [v, `$${v}$`]), 3, (v) => ((n = v), draw())));
    draw();
  },

  tree(box) {
    const DEPTH = 6, svg = picture(box, "0 0 640 640", "A net of roads without a round trip, with four roads at each crossing"), words = line(), at = (w) => X.spot(w).map((v, i) => 320 + (i ? -155 : 155) * v), all = X.words(DEPTH), road = (list) => list.filter((w) => w).map((w) => path([at(w.slice(0, -1)), at(w)])).join("");
    let s = "A", away = false;
    const draw = () => {
      svg.replaceChildren();
      S("path", { d: road(all), class: "tree__road" }, svg);
      const set = away ? X.moved(s, DEPTH) : X.branch(s, DEPTH);
      S("path", { d: road(set), class: "tree__chosen" }, svg);
      S("circle", { cx: 320, cy: 320, r: 13, class: "tree__start" }, svg);
      for (const w of set) if (w.length < 5) { const [x, y] = at(w); S("circle", { cx: x, cy: y, r: 8 - 1.4 * w.length, class: "tree__dot" }, svg); }
      says(words, X.treeWords(s, away));
    };
    const where = choice([[false, "where it is"], [true, "multiplied by one letter"]], false, (v) => ((away = v), draw()));
    box.append(words, quiet("The branch:"), choice([["A", "left"], ["a", "right"], ["b", "upper"], ["B", "lower"]], "A", (v) => ((s = v), (away = false), where.set(false, true), draw())), where);
    draw();
  },
};
