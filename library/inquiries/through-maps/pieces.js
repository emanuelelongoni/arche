import { inline, el, S, picture, line, buttons, choice, press, focused } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

export const pieces = {
  table(box) {
    let t = m.table(m.THINGS[0].maps), at = null;
    const says = line(), grid = el('<div class="table" role="group" aria-label="The table"></div>');
    const mark = () => {
      grid.querySelectorAll("button").forEach((b) => { const [i, j] = b.dataset.at.split(" ").map(Number), l = at && t[at[0]][at[1]]; b.className = `table__cell${at && i === at[0] && j === at[1] ? " table__cell--at" : at && (i === at[0] || j === at[1]) ? " table__cell--cross" : ""}${at && t[i][j] === l ? " table__cell--same" : ""}`; });
      say(says, at ? m.tableSays(t, ...at) : "Above stands the letter that is done first, on the left the one that is done then.");
    };
    const draw = () => {
      const n = t.length;
      grid.style.setProperty("--n", n + 1);
      grid.replaceChildren(el('<span class="table__head"></span>'), ...t.map((_, j) => el(`<span class="table__head">${m.LETTERS[j]}</span>`)));
      t.forEach((row, i) => {
        grid.append(el(`<span class="table__head">${m.LETTERS[i]}</span>`));
        row.forEach((v, j) => {
          const b = el(`<button type="button" data-at="${i} ${j}" aria-label="First ${m.LETTERS[j]}, then ${m.LETTERS[i]}">${m.LETTERS[v]}</button>`);
          b.addEventListener("click", () => ((at = [i, j]), mark()));
          grid.append(b);
        });
      });
      mark();
    };
    box.append(choice(m.THINGS.map((x) => [x, x.name]), m.THINGS[0], (x) => ((t = m.table(x.maps)), (at = null), draw())), says, grid);
    draw();
  },

  chase(box) {
    let net = m.NETS[0], N, time, cop, rob, moves;
    const says = line(), art = picture(box, "0 0 440 400", "The network of the chase");
    const begin = () => { N = m.near(net); time = m.solve(net); cop = rob = null; moves = 0; draw("Choose a point for the cop."); };
    const go = (v) => {
      if (cop === null) { cop = v; rob = m.start(time, v); return draw("The robber has chosen a point. It is your move."); }
      if (cop === rob) return;
      if (!N[cop].includes(v)) return draw("The cop can only stay or go to a neighbouring point.");
      cop = v;
      moves++;
      if (cop === rob) return draw(`Caught after ${moves} ${moves === 1 ? "move" : "moves"}.`);
      rob = m.flee(time, N, cop, rob);
      draw(cop === rob ? `Caught after ${moves} ${moves === 1 ? "move" : "moves"}.` : `${moves} ${moves === 1 ? "move" : "moves"}. The robber is still free.`);
    };
    const draw = (words) => {
      const had = focused(box)?.dataset?.key;
      art.replaceChildren();
      for (const [a, b] of net.lines) S("line", { x1: net.at[a][0], y1: net.at[a][1], x2: net.at[b][0], y2: net.at[b][1], class: "net__line" }, art);
      net.at.forEach(([x, y], v) => {
        const g = S("g", { "data-key": v }, art), on = v === cop || v === rob;
        S("circle", { cx: x, cy: y, r: 24, class: "net__far" }, g);
        S("circle", { cx: x, cy: y, r: on ? 21 : 11, class: `net__dot${v === rob ? " net__dot--robber" : ""}${v === cop ? " net__dot--cop" : ""}` }, g);
        if (on) text({ x, y: y + 8, class: "net__who" }, v === cop ? "C" : "R", g);
        press(g, `Point ${v + 1}${v === cop ? ", the cop" : ""}${v === rob ? ", the robber" : ""}`, () => go(v));
        if (had === String(v)) g.focus();
      });
      say(says, words);
    };
    box.prepend(choice(m.NETS.map((n) => [n, n.name]), net, (n) => ((net = n), begin())), buttons([["Begin again", begin]]), says);
    begin();
  },

  ring(box) {
    let M = 7, n = 5, steps = [];
    const says = line(), art = picture(box, "0 0 440 360", "The ring on which one walks");
    const at = (i) => [220 + 125 * Math.sin((2 * Math.PI * i) / n), 185 - 125 * Math.cos((2 * Math.PI * i) / n)];
    const draw = () => {
      const w = m.walk(steps, n), now = w[w.length - 1];
      art.replaceChildren();
      for (let i = 0; i < n; i++) { const [x1, y1] = at(i), [x2, y2] = at((i + 1) % n); S("line", { x1, y1, x2, y2, class: "net__line" }, art); }
      for (let i = 0; i < n; i++) {
        const [x, y] = at(i), here = w.flatMap((v, k) => (v === i ? [k] : []));
        S("circle", { cx: x, cy: y, r: 23, class: `net__dot${i === now ? " net__dot--cop" : ""}` }, art);
        text({ x, y: y + 8, class: i === now ? "net__who" : "ring__n" }, i, art);
        text({ x: 220 + (x - 220) * 1.36, y: 185 + (y - 185) * 1.28 + 6, class: "ring__steps" }, here.join(", "), art);
      }
      say(says, m.ringSays(steps, M, n));
    };
    const step = (d) => () => (steps.length < M && steps.push(d), draw());
    const again = () => ((steps = []), draw());
    box.prepend(choice([3, 5, 6, 7, 9].map((k) => [k, `${k} steps`]), M, (k) => ((M = k), again())), choice([3, 5, 7].map((k) => [k, `Ring with ${k}`]), n, (k) => ((n = k), again())), buttons([["One forward", step(1)], ["One back", step(-1)], ["From the beginning", again]]), says);
    draw();
  },

  draw(box) {
    let count = m.TYPES.map(() => 0), last = null;
    const says = line(), art = picture(box, "0 0 720 400", "The eleven networks with four points, and how often each has come"), P = [[0, 0], [60, 0], [60, 60], [0, 60]];
    const draw = () => {
      art.replaceChildren();
      m.TYPES.forEach((t, k) => {
        const x = 30 + 118 * (k % 6), y = 30 + 200 * Math.floor(k / 6);
        if (k === last) S("rect", { x: x - 20, y: y - 22, width: 100, height: 164, rx: 8, class: "draw__now" }, art);
        m.SIX.forEach(([a, b], i) => (t >> i) & 1 && S("line", { x1: x + P[a][0], y1: y + P[a][1], x2: x + P[b][0], y2: y + P[b][1], class: "draw__line" }, art));
        for (const [a, b] of P) S("circle", { cx: x + a, cy: y + b, r: 8, class: "draw__dot" }, art);
        text({ x: x + 30, y: y + 112, class: "draw__n" }, count[k], art);
      });
      say(says, m.drawSays(count));
    };
    const toss = (n) => () => { for (let i = 0; i < n; i++) { last = m.TYPES.indexOf(m.type(Math.floor(Math.random() * 64))); count[last]++; } draw(); };
    box.prepend(buttons([["Toss once", toss(1)], ["Toss 100 times", toss(100)], ["Begin again", () => ((count = m.TYPES.map(() => 0)), (last = null), draw())]]), says);
    draw();
  },

  stubborn(box) {
    let col = [0, 0, 0, 0, 0, 0, 0, 0], off = null, take = false;
    const says = line(), art = picture(box, "0 0 520 440", "The network with eight points");
    const draw = () => {
      const had = focused(box)?.dataset?.key, bad = m.wrong(col, off).map(String);
      art.replaceChildren();
      for (const l of m.EIGHT) { const [[x1, y1], [x2, y2]] = l.map((v) => m.PLACE[v]); S("line", { x1, y1, x2, y2, class: l.includes(off) ? "net__line net__line--off" : bad.includes(String(l)) ? "net__line net__line--bad" : "net__line" }, art); }
      m.PLACE.forEach(([x, y], v) => {
        const g = S("g", { "data-key": v }, art);
        S("circle", { cx: x, cy: y, r: 25, class: v === off ? "stubborn__off" : `stubborn__${col[v]}` }, g);
        text({ x, y: y + 8, class: v === off ? "ring__n" : "net__who" }, v, g);
        press(g, `Point ${v}, ${v === off ? "taken away" : ["blue", "orange", "green"][col[v]]}`, () => { if (take) off = off === v ? null : v; else if (v === off) off = null; else col[v] = (col[v] + 1) % 3; draw(); });
        if (had === String(v)) g.focus();
      });
      say(says, m.stubbornSays(col, off));
    };
    box.prepend(choice([[false, "Change colours"], [true, "Take a point away"]], false, (v) => (take = v)), says);
    draw();
  },
};
