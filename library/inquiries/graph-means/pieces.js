// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, group, focused } from "../draw.js";
import * as X from "./math.js";

const text = (g, x, y, says, cls = "word") => (S("text", { x, y, class: cls }, g).textContent = says);
const path = (g, pts, cls) => S("path", { d: `M${pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`, class: cls }, g);
const dot = (g, [x, y], r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, g);
const around = (n, x, y, r, turn = -Math.PI / 2) => X.range(n).map((i) => [x + r * Math.cos(turn + (2 * Math.PI * i) / n), y + r * Math.sin(turn + (2 * Math.PI * i) / n)]);
const COLOURS = ["red", "blue", "green", "white"], FILL = ["#c8322b", "#2f62c0", "#2f8f4e", "#ffffff"];

export const pieces = {
  cubes(box) {
    const taken = Array(4).fill(0).map(() => [0, 0, 0]); // 0 free, 1 front and back, 2 left and right
    const svg = picture(box, "0 0 660 600", "Four colours and the twelve pairs of opposite faces"), g = group(svg), says = line();
    const at = [[150, 110], [510, 110], [510, 410], [150, 410]], mid = [330, 260];
    // the lines: bent, so that lines between the same points lie side by side
    const shape = (() => {
      const all = X.CUBES.flatMap((c, i) => c.map((l, j) => ({ i, j, l }))), count = {};
      for (const e of all) { const k = e.l.join(); e.at = count[k] = (count[k] ?? -1) + 1; }
      for (const e of all) {
        const [a, b] = e.l.map((c) => at[c]), many = count[e.l.join()] + 1;
        if (e.l[0] === e.l[1]) {
          const out = [Math.sign(a[0] - mid[0]), Math.sign(a[1] - mid[1])], q = e.at ? 1 : 0, u = q ? [out[0], 0.1 * out[1]] : [0.1 * out[0], out[1]], p = [a[0] + 88 * u[0], a[1] + 88 * u[1]], n = [-u[1], u[0]];
          e.d = `M${a}C${p[0] + 44 * n[0]} ${p[1] + 44 * n[1]} ${p[0] - 44 * n[0]} ${p[1] - 44 * n[1]} ${a}`; e.tag = [a[0] + 68 * u[0], a[1] + 68 * u[1]];
        } else {
          const L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = [-(b[1] - a[1]) / L, (b[0] - a[0]) / L], h = (e.at - (many - 1) / 2) * 84, c = [(a[0] + b[0]) / 2 + h * n[0], (a[1] + b[1]) / 2 + h * n[1]], s = Math.abs(a[0] - b[0]) > 10 && Math.abs(a[1] - b[1]) > 10 ? (e.at ? 0.42 : 0.28) : 0.5;
          const P = (t) => [0, 1].map((k) => (1 - t) ** 2 * a[k] + 2 * t * (1 - t) * c[k] + t * t * b[k]);
          e.d = `M${a}Q${c} ${b}`; e.tag = P(s);
        }
      }
      return all;
    })();
    const draw = () => {
      const had = focused(box)?.dataset?.edge;
      g.replaceChildren();
      for (const e of shape) S("path", { d: e.d, class: `pair pair--${taken[e.i][e.j]}` }, g);
      at.forEach((p, c) => (S("circle", { cx: p[0], cy: p[1], r: 24, class: "colour", style: `fill:${FILL[c]}` }, g), text(g, p[0] + (p[0] < 330 ? -36 : 36), p[1] + (p[1] < 260 ? 42 : -30), COLOURS[c], `word ${p[0] < 330 ? "word--end" : "word--start"}`)));
      for (const e of shape) {
        dot(g, e.tag, 17, `tag tag--${taken[e.i][e.j]}`); text(g, e.tag[0], e.tag[1] + 6, `${e.i + 1}`, taken[e.i][e.j] ? "word word--on" : "word");
        const c = S("circle", { cx: e.tag[0], cy: e.tag[1], r: 24, fill: "transparent" }, g);
        c.dataset.edge = `${e.i}-${e.j}`;
        press(c, `Cube ${e.i + 1}, ${COLOURS[e.l[0]]} and ${COLOURS[e.l[1]]}: ${["not used", "front and back", "left and right"][taken[e.i][e.j]]}`, () => {
          const t = taken[e.i], v = (t[e.j] + 1) % 3;
          t.forEach((w, j) => { if (j !== e.j && w === v) t[j] = 0; });
          t[e.j] = v; draw();
        });
        if (had === `${e.i}-${e.j}`) c.focus();
      }
      const of = (v) => shape.filter((e) => taken[e.i][e.j] === v).map((e) => e.l), judge = (v) => { const l = of(v); return l.length < 4 ? `${l.length} of 4 lines` : X.good(l) ? "right" : "four lines, but not two ends at each point"; };
      // the tower: front, back, left, right
      const A = X.good(of(1)) ? X.turnThem(of(1)) : null, B = X.good(of(2)) ? X.turnThem(of(2)) : null;
      [[A, 0, "front"], [A, 1, "back"], [B, 0, "left"], [B, 1, "right"]].forEach(([T, k, name], s) => {
        for (const i of X.range(4)) S("rect", { x: 130 + 110 * s + 24 * i - 48 + 20, y: 526, width: 22, height: 30, class: "face", style: T ? `fill:${FILL[T[i][k]]}` : "fill:#e9ecef" }, g);
        text(g, 130 + 110 * s + 8, 584, name);
      });
      says.textContent = `Front and back: ${judge(1)}. Left and right: ${judge(2)}.${A && B ? " The tower is built." : ""}`;
    };
    box.append(el('<p class="key"><span class="k-one">front and back</span> <span class="k-two">left and right</span></p>'), says, buttons([["Take all lines away", () => (taken.forEach((t) => t.fill(0)), draw())]]));
    draw();
  },

  library(box) {
    const stays = X.range(7).map((i) => [[3 + 2 * i, 6 + 2 * i]]);
    let who = 0, second = false;
    const svg = picture(box, "0 0 660 560", "When each person was there, and who met whom"), g = group(svg), says = line(), px = (t) => 90 + 26 * (t - 2), spots = around(7, 330, 428, 100);
    const draw = () => {
      g.replaceChildren();
      X.NAMES.forEach((n, i) => {
        const y = 14 + 38 * i;
        text(g, 78, y + 21, n, `word word--end${i === who ? " word--bold" : ""}`);
        path(g, [[90, y + 15], [648, y + 15]], "hair");
        for (const [a, b] of stays[i]) S("rect", { x: px(a), y: y + 2, width: px(b) - px(a), height: 26, rx: 5, class: i === who ? "stay stay--on" : "stay" }, g);
      });
      const now = X.meetings(stays), all = new Set([...now, ...X.MET]);
      let right = 0, missing = 0, extra = 0;
      for (const m of all) {
        const is = now.includes(m), should = X.MET.includes(m);
        if (is && should) right++; else if (should) missing++; else extra++;
        path(g, [...m].map((c) => spots[c]), is && should ? "met met--right" : should ? "met met--missing" : "met met--extra");
      }
      spots.forEach((p, i) => { dot(g, p, 8, i === who ? "point point--on" : "point"); text(g, p[0] + (p[0] > 335 ? 14 : p[0] < 325 ? -14 : 0), p[1] + (p[0] > 325 && p[0] < 335 ? -14 : 6), X.NAMES[i], `word ${p[0] > 335 ? "word--start" : p[0] < 325 ? "word--end" : ""}`); });
      says.textContent = `${right} of 13 meetings are right, ${missing} are missing, ${extra} are too many.${!missing && !extra ? " All statements fit." : ""}`;
    };
    const from = slider("Comes at", 2, 21, 0.5, 3, (v) => { const s = stays[who][second ? 1 : 0], len = s[1] - s[0]; s[0] = v; s[1] = Math.min(23, v + len); if (s[1] - s[0] < 0.5) s[1] = s[0] + 0.5; draw(); });
    const stay = slider("Stays for", 0.5, 12, 0.5, 3, (v) => { const s = stays[who][second ? 1 : 0]; s[1] = Math.min(23, s[0] + v); draw(); });
    const show = () => { const s = stays[who][second ? 1 : 0]; for (const [w, v] of [[from, s[0]], [stay, s[1] - s[0]]]) w.querySelector("input").value = v; };
    box.append(el('<p class="key"><span class="k-right">right</span> <span class="k-missing">missing</span> <span class="k-extra">too many</span></p>'), says, choice(X.NAMES.map((n, i) => [i, n]), who, (v) => ((who = v), (second = stays[v].length > 1), show(), draw())), from, stay, buttons([["Let this person come twice", () => { if (stays[who].length < 2) stays[who].push([19, 21]); second = true; show(); draw(); }], ["Only once", () => { stays[who].length = 1; second = false; show(); draw(); }]]));
    draw();
  },

  tower(box) {
    let n = 3, pos = [0, 0, 0], way = [[0, 0, 0]];
    const svg = picture(box, "0 0 660 420", "The pegs, and the map of all positions"), g = group(svg), says = line();
    const draw = () => {
      g.replaceChildren();
      const at = (p) => { const [x, y] = X.onMap(p); return [275 + 352 * x, 380 - 352 * y]; };
      const r = [0, 7, 7, 6, 4.5, 3][n];
      for (const p of X.positions(n)) for (const [a, b] of [[0, 1], [0, 2], [1, 2]]) { const q = X.move(p, a, b); if (q && q.join("") > p.join("")) path(g, [at(p), at(q)], "met"); }
      if (way.length > 1) path(g, way.map(at), "went");
      for (const p of X.positions(n)) dot(g, at(p), r, "point");
      dot(g, at(pos), r + 5, "point point--on");
      for (const [p, t] of [[0, "1"], [1, "2"], [2, "3"]]) { const [x, y] = at(Array(n).fill(p)); text(g, x + (p === 0 ? -16 : p === 2 ? 14 : 0), y + (p === 1 ? -16 : 26), t); }
      for (const p of X.range(3)) {
        const x = 50 + 78 * p;
        S("rect", { x: x - 3, y: 90, width: 6, height: 150, class: "peg" }, g); text(g, x, 268, `${p + 1}`);
        const on = X.range(n).filter((k) => pos[k] === p).reverse();
        on.forEach((k, i) => S("rect", { x: x - 12 - 5 * k, y: 220 - 22 * i, width: 24 + 10 * k, height: 20, rx: 6, class: `disc disc--${k}` }, g));
      }
      S("rect", { x: 8, y: 240, width: 238, height: 6, class: "peg" }, g);
      const m = way.length - 1, go = X.toGo(pos, 2);
      says.textContent = `${m} ${m === 1 ? "move" : "moves"} so far. ${go === 0 ? "The tower is on the third peg." : `From here at least ${go} more ${go === 1 ? "is" : "are"} needed.`}`;
    };
    const go = (a, b) => () => { const q = X.move(pos, a, b); if (q) (pos = q), way.push(q), draw(); };
    const reset = () => ((pos = Array(n).fill(0)), (way = [pos]), draw());
    box.append(says, buttons([["Move between 1 and 2", go(0, 1)], ["Move between 2 and 3", go(1, 2)], ["Move between 1 and 3", go(0, 2)], ["Begin again", reset]]), choice([[1, "1 disc"], [2, "2 discs"], [3, "3 discs"], [4, "4 discs"], [5, "5 discs"]], n, (v) => ((n = v), reset())), el('<p class="key">Between two pegs at most one move is allowed.</p>'));
    draw();
  },

  lists(box) {
    const list = [4, 3, 3, 2, 2, 2];
    const svg = picture(box, "0 0 660 330", "Six people with their numbers, and the steps of the method"), g = group(svg), says = line(), at = around(6, 180, 165, 110);
    const draw = () => {
      const had = focused(box)?.dataset?.person;
      g.replaceChildren();
      const { lines, steps } = X.byGreed(list);
      for (const [a, b] of lines || []) path(g, [at[a], at[b]], "met met--right");
      at.forEach((p, i) => {
        dot(g, p, 24, "person"); text(g, p[0], p[1] + 7, `${list[i]}`, "word word--on");
        const c = S("circle", { cx: p[0], cy: p[1], r: 27, fill: "transparent" }, g);
        c.dataset.person = i;
        press(c, `This person has ${list[i]} friends. One more, after 5 comes 0`, () => ((list[i] = (list[i] + 1) % 6), draw()));
        if (had === String(i)) c.focus();
      });
      steps.forEach((s, i) => text(g, 400, 50 + 42 * i, s.join("   "), i === steps.length - 1 && !lines ? "word word--start word--bad" : "word word--start"));
      const sum = list.reduce((a, b) => a + b, 0);
      says.textContent = `The sum is ${sum}. ${lines ? "There is such a graph, and here is one." : `There is no such graph.${sum % 2 ? " The sum is odd." : " The last line on the right can't be satisfied."}`}`;
    };
    box.append(says, el('<p class="key">Press a person to change the number. On the right the method strikes out the largest number in each step.</p>'));
    draw();
  },

  coins(box) {
    let n = 12, seed = 5;
    const svg = picture(box, "0 0 660 440", "A graph made by coins"), g = group(svg), says = line();
    const draw = () => {
      g.replaceChildren();
      let s = seed * 7919 + n * 104729; const coin = () => ((s = (s * 48271) % 2147483647) >> 7) & 1;
      for (let i = 0; i < 5; i++) coin();
      const M = X.range(n).map(() => Array(n).fill(0)), at = around(n, 330, 220, 200);
      let lines = 0, without = 0;
      for (const i of X.range(n)) for (const j of X.range(i)) if (coin()) (M[i][j] = M[j][i] = 1), lines++, path(g, [at[i], at[j]], "thin");
      let bad = null;
      for (const i of X.range(n)) for (const j of X.range(i)) if (!M[i].some((v, k) => v && M[j][k])) without++, (bad ??= [i, j]);
      at.forEach((p, i) => dot(g, p, bad?.includes(i) ? 9 : 6, bad?.includes(i) ? "point point--on" : "point"));
      says.textContent = `${n} points and ${lines} lines. Of the ${(n * (n - 1)) / 2} pairs of points, ${without} ${without === 1 ? "has" : "have"} no common neighbour.${bad ? " One such pair is marked." : ""}`;
    };
    box.append(says, buttons([["Throw all coins again", () => (seed++, draw())]]), slider("How many points", 4, 50, 1, n, (v) => ((n = v), draw())));
    draw();
  },

  cards(box) {
    let which = 0, mine = new Set();
    const svg = picture(box, "0 0 660 540", "Five cards, and your graph"), g = group(svg), says = line(), at = around(5, 330, 362, 170);
    const cards = (n, lines) => X.range(n).map((v) => X.card(lines, v));
    const draw = () => {
      const had = focused(box)?.dataset?.pair;
      g.replaceChildren();
      const given = cards(5, X.HIDDEN[which]), own = X.deck(5, [...mine].map((m) => [...m].map(Number))), left = [...own];
      [2, 4, 0, 3, 1].forEach((v, k) => {
        const x = 66 + 132 * k, c = given[v], p = around(4, x, 80, 38, -Math.PI / 4 + k), i = left.indexOf(X.canon(4, c));
        if (i >= 0) left.splice(i, 1);
        S("rect", { x: x - 58, y: 16, width: 116, height: 128, rx: 8, class: i >= 0 ? "card card--found" : "card" }, g);
        for (const [a, b] of c) path(g, [p[a], p[b]], "met");
        p.forEach((q) => dot(g, q, 7, "point"));
      });
      for (const i of X.range(5)) for (const j of X.range(i)) {
        const id = `${j}${i}`, on = mine.has(id);
        path(g, [at[i], at[j]], on ? "met met--right" : "met met--maybe");
      }
      for (const i of X.range(5)) for (const j of X.range(i)) {
        const id = `${j}${i}`, near = Math.min(i - j, 5 - i + j) === 1, t = 0.5, a = near || i - j === 2 ? j : i, b = a === j ? i : j;
        const c = S("circle", { cx: at[a][0] + t * (at[b][0] - at[a][0]), cy: at[a][1] + t * (at[b][1] - at[a][1]), r: 17, class: mine.has(id) ? "grip grip--on" : "grip" }, g);
        c.dataset.pair = id;
        press(c, `The line between point ${j + 1} and point ${i + 1}: ${mine.has(id) ? "take it away" : "draw it"}`, () => (mine.has(id) ? mine.delete(id) : mine.add(id), draw()));
        if (had === id) c.focus();
      }
      at.forEach((p) => dot(g, p, 9, "point"));
      const k = 5 - left.length;
      says.textContent = k === 5 ? "All five cards are the same. This is the graph." : `${k} of the five cards are also cards of your graph.`;
    };
    box.append(says, choice([[0, "First graph"], [1, "Second"], [2, "Third"], [3, "Fourth"]], which, (v) => ((which = v), mine.clear(), draw())));
    draw();
  },

  rounds(box) {
    let kind = "trees", k = 0;
    const tones = ["#b9c2c9", "#236245", "#c4541c", "#2f62c0", "#d9a21b", "#8a3ea8", "#14a3a8", "#8d5a2b", "#d6336c", "#333c44", "#7aa83a", "#6b7bd6", "#a8a29a", "#0b3d2e"];
    const svg = picture(box, "0 0 660 330", "Two graphs whose points talk to each other"), g = group(svg), says = line();
    const places = (G, x) => (kind === "trees" || kind === "paths" ? X.range(G.n).map((v) => (v < (kind === "trees" ? 6 : 5) ? [x - 125 + (kind === "trees" ? 50 : 62) * v, 210] : kind === "trees" ? [x - 125 + 50 * G.lines.at(-1)[0], 110] : [x - 125 + 31 * (G.lines.at(-1)[0] + G.lines.at(-2)[0]), 110])) : around(G.n, x, 160, 105));
    const draw = () => {
      g.replaceChildren();
      const pair = X.PAIRS[kind], names = X.talk(pair, k);
      pair.forEach((G, i) => {
        const at = places(G, i ? 500 : 160);
        for (const [a, b] of G.lines) path(g, [at[a], at[b]], "met");
        at.forEach((p, v) => S("circle", { cx: p[0], cy: p[1], r: 15, class: "talker", style: `fill:${tones[names[i][v] % tones.length]}` }, g));
        text(g, i ? 500 : 160, 316, i ? "the second graph" : "the first graph");
      });
      const same = names[0].slice().sort().join() === names[1].slice().sort().join(), used = new Set(names.flat()).size;
      says.textContent = `${k === 0 ? "Nobody has spoken yet." : `After ${k} ${k === 1 ? "round" : "rounds"} there ${used === 1 ? "is one name" : `are ${used} names`}.`} ${same ? "Both graphs have the same names equally often." : "The names differ, so the graphs are different."}`;
    };
    box.append(says, slider("Rounds", 0, 5, 1, 0, (v) => ((k = v), draw())), choice([["trees", "Two trees"], ["paths", "Six points"], ["rings", "One ring, two rings"], ["threes", "Three lines everywhere"]], kind, (v) => ((kind = v), draw())));
    draw();
  },
};
