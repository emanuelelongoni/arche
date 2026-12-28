// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const { upto } = X;
const label = (to, x, y, text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const used = (box, view, text) => {
  const svg = picture(box, view, text);
  svg.setAttribute("role", "group");
  return svg;
};
const round = (n, i, r, cx, cy) => [cx + r * Math.sin((2 * Math.PI * i) / n), cy - r * Math.cos((2 * Math.PI * i) / n)];
const arrow = (to, [x1, y1], [x2, y2], cut, cls) => {
  const d = Math.hypot(x2 - x1, y2 - y1), u = (x2 - x1) / d, v = (y2 - y1) / d, a = [x1 + cut * u, y1 + cut * v], b = [x2 - (cut + 9) * u, y2 - (cut + 9) * v];
  S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: `way ${cls}` }, to);
  S("polygon", { points: `${b[0] + 9 * u},${b[1] + 9 * v} ${b[0] - 6 * v},${b[1] + 6 * u} ${b[0] + 6 * v},${b[1] - 6 * u}`, class: `tip ${cls}` }, to);
};

export const pieces = {
  waiter(box) {
    let n = 4, glass, hand, moves, seen = false, won, turn = 0;
    const svg = used(box, "0 0 640 330", "A round table with glasses"), says = line();
    const begin = () => {
      do glass = upto(n).map(() => +(Math.random() < 0.5));
      while (X.alike(glass));
      (hand = upto(n).map(() => 0)), (moves = 0), (won = false), (turn = 0), draw();
    };
    const go = (m) => {
      if (won) return;
      glass = X.plus(glass, m), moves++, turn++;
      if (X.alike(glass)) won = true;
      else glass = X.turned(glass, Math.floor(Math.random() * n));
      hand = upto(n).map(() => 0);
      draw();
    };
    const draw = () => {
      svg.replaceChildren();
      S("circle", { cx: 320, cy: 165, r: 152, class: "table" }, svg);
      upto(n).forEach((i) => {
        const [x, y] = round(n, i, 108, 320, 165), g = group(svg, { class: `glass ${hand[i] ? "glass--on" : ""}` }), up = glass[i] ? 1 : -1;
        S("circle", { cx: x, cy: y, r: 36, class: "disc" }, g);
        if (seen || won) S("path", { d: `M${x - 13},${y - 20 * up} L${x + 13},${y - 20 * up} L${x + 8},${y + 18 * up} L${x - 8},${y + 18 * up} Z`, class: "cup" }, g), S("line", { x1: x - 15, x2: x + 15, y1: y + 19 * up, y2: y + 19 * up, class: "foot" }, g);
        else label(g, x, y + 8, "?", "tag big");
        press(g, `Place ${i + 1}`, () => (won || (hand[i] ^= 1), draw()));
      });
      const k = hand.filter(Boolean).length;
      say(says, won ? `The bell rings after $${moves}$ ${moves === 1 ? "move" : "moves"}. All glasses stand alike.` : `${moves ? `$${moves}$ ${moves === 1 ? "move" : "moves"}, no bell. The table has been turned.` : "Nobody has touched the glasses yet."} ${k ? `You hold $${k}$ ${k === 1 ? "glass" : "glasses"}.` : "Choose your places."}`);
      look.firstElementChild.textContent = seen ? "Cover the glasses" : "Look at the glasses";
    };
    const look = buttons([["Look at the glasses", () => ((seen = !seen), draw())], ["New glasses", begin]]);
    box.append(says, buttons([["Make the move", () => hand.some(Boolean) && go(hand)]]), look, choice([3, 4, 5, 6, 8].map((v) => [v, `$${v}$ glasses`]), n, (v) => ((n = v), begin())));
    begin();
  },

  ring(box) {
    let ring = [7, 2, 12, 5], steps = 0;
    const svg = used(box, "0 0 640 330", "Numbers in a ring"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const n = ring.length;
      S("circle", { cx: 320, cy: 165, r: 112, class: "wire" }, svg);
      ring.forEach((v, i) => {
        const [x, y] = round(n, i, 112, 320, 165), g = group(svg, { class: `bead ${v % 2 ? "bead--odd" : ""}` });
        S("circle", { cx: x, cy: y, r: 34, class: "disc" }, g);
        label(g, x, y + 9, v, "tag big");
        press(g, `Number ${i + 1}`, () => ((ring = ring.map((w, k) => (k === i ? (w + 1) % 100 : w))), (steps = 0), draw()));
      });
      const zero = ring.every((v) => v === 0), even = ring.every((v) => v % 2 === 0);
      say(says, `${steps ? `$${steps}$ ${steps === 1 ? "step" : "steps"}.` : "Press a number to raise it by one."} The largest number is $${Math.max(...ring)}$. ${zero ? "Only zeros are left." : even ? "All are even." : "The odd numbers are filled."}`);
    };
    const go = () => ((ring = X.step(ring)), steps++, draw());
    const chance = (n) => ((ring = upto(n).map(() => Math.floor(Math.random() * 60))), (steps = 0), draw());
    box.append(says, buttons([["Take the differences", go], ["Numbers by chance", () => chance(ring.length)]]), choice([3, 4, 5, 6, 8].map((v) => [v, `$${v}$ numbers`]), 4, chance));
    draw();
  },

  bracket(box) {
    let teams = upto(8), first = null, note = "";
    const seen = new Set([X.bracket(teams)]), svg = used(box, "0 0 640 300", "A plan for eight teams"), says = line();
    const swap = (i, j) => {
      const old = X.bracket(teams);
      teams = teams.map((t, k) => teams[k === i ? j : k === j ? i : k]);
      const now = X.bracket(teams);
      note = now === old ? "This is the same bracket." : seen.has(now) ? "You have seen this bracket before." : "A new bracket.";
      seen.add(now);
    };
    const draw = () => {
      svg.replaceChildren();
      const X0 = (i) => 47 + 78 * i;
      const arm = (a, b, y0, y1) => S("path", { d: `M${a},${y0} V${y1} H${b} V${y0}`, class: "arm" }, svg);
      upto(4).forEach((k) => arm(X0(2 * k), X0(2 * k + 1), 220, 165));
      upto(2).forEach((k) => arm(X0(4 * k) + 39, X0(4 * k + 2) + 39, 165, 105));
      arm(X0(1) + 39, X0(5) + 39, 105, 45);
      S("line", { x1: 320, x2: 320, y1: 45, y2: 15, class: "arm" }, svg);
      teams.forEach((t, i) => {
        const g = group(svg, { class: `team ${first === i ? "team--on" : ""}` });
        S("circle", { cx: X0(i), cy: 250, r: 32, class: "disc" }, g);
        label(g, X0(i), 259, t + 1, "tag big");
        press(g, `Team ${t + 1}`, () => {
          if (first === null) first = i;
          else {
            if (first !== i) swap(first, i);
            first = null;
          }
          draw();
        });
      });
      say(says, `${note || "Press two teams."} Different brackets seen: $${seen.size}$.`);
    };
    // the teams of two halves of the plan change places
    const halves = () => {
      const size = [1, 2, 4][Math.floor(Math.random() * 3)], at = 2 * size * Math.floor(Math.random() * (4 / size));
      const mix = [...teams.slice(0, at), ...teams.slice(at + size, at + 2 * size), ...teams.slice(at, at + size), ...teams.slice(at + 2 * size)];
      (teams = mix), (first = null), (note = `The two sides of a match in the ${{ 1: "first round", 2: "second round", 4: "final" }[size]} have changed places. This is the same bracket.`), draw();
    };
    const chance = () => {
      teams = upto(8).map((x) => [Math.random(), x]).sort((a, b) => a[0] - b[0]).map(([, x]) => x);
      const now = X.bracket(teams);
      (note = seen.has(now) ? "You have seen this bracket before." : "A new bracket."), seen.add(now), (first = null), draw();
    };
    box.append(says, buttons([["Exchange two sides of a match", halves], ["Draw lots", chance]]));
    draw();
  },

  split(box) {
    const wheel = upto(12).map((i) => (i + 1) % 12);
    let g = wheel, show = 0;
    const svg = picture(box, "0 0 640 350", "Twelve things in a circle, with arrows to where they go"), says = line(), row = el('<div class="parts"></div>');
    const draw = () => {
      svg.replaceChildren();
      const r = X.order(g), ps = X.primes(r).map(([p]) => p);
      if (!ps.includes(show)) show = 0;
      const h = show ? X.part(g, show).g : g;
      h.forEach((y, x) => x !== y && arrow(svg, round(12, x, 145, 320, 175), round(12, y, 145, 320, 175), 21, show ? "way--part" : ""));
      upto(12).forEach((i) => {
        const [x, y] = round(12, i, 145, 320, 175);
        S("circle", { cx: x, cy: y, r: 20, class: `disc ${h[i] === i ? "disc--rest" : ""}` }, svg);
        label(svg, x, y + 7, i + 1);
      });
      const pw = ps.map((p) => [p, X.part(g, p)]);
      say(says, `The move $g$ has the order $${r}$${r > 1 ? ` $= ${X.primes(r).map(([p, e]) => (e > 1 ? `${p}^${e}` : p)).join(" \\cdot ")}$` : ""}. ${show ? `You see its part for the prime $${show}$. It is $g^{${pw.find(([p]) => p === show)[1].s}}$ and has the order $${X.order(h)}$.` : ps.length > 1 ? `It is $${pw.map(([, u]) => `g^{${u.s}}`).join(" \\cdot ")}$.` : ps.length ? "Only one prime takes part." : "Nothing moves."}`);
      row.replaceChildren(choice([[0, "The move itself"], ...ps.map((p) => [p, `Its part for $${p}$`])], show, (v) => ((show = v), draw())));
    };
    const chance = () => upto(12).map((x) => [Math.random(), x]).sort((a, b) => a[0] - b[0]).map(([, x]) => x);
    const put = (h) => () => ((g = h()), (show = 0), draw());
    box.append(says, row, buttons([["Turn by one tooth", put(() => wheel)], ["A move by chance", put(chance)]]));
    draw();
  },

  numbers(box) {
    let p = 3, n = 1;
    const known = { "3 10": "It occurs all the same, as the icosahedron will show.", "5 6": "It occurs all the same, as the icosahedron will show.", "7 15": "It does not occur in any finite group.", "7 22": "It does not occur in any finite group.", "3 22": "It does not occur in any finite group (Marshall Hall, 1967)." };
    const svg = used(box, "0 0 640 230", "Numbers with the remainder 1"), says = line();
    const draw = () => {
      svg.replaceChildren();
      upto(24).forEach((k) => {
        const v = 1 + k * p, ok = X.made(v, p), x = 45 + 78.5 * (k % 8), y = 42 + 72 * Math.floor(k / 8), g = group(svg, { class: `box ${ok ? "box--in" : ""} ${v === n ? "box--on" : ""}` });
        S("rect", { x: x - 34, y: y - 28, width: 68, height: 56, rx: 7, class: "disc" }, g);
        label(g, x, y + 8, v, "tag big");
        press(g, `The number ${v}`, () => ((n = v), draw()));
      });
      const ok = X.made(n, p);
      say(says, n === 1 ? "$1$: take any group in which everything commutes." : ok ? `$${n}${ok.length > 1 ? ` = ${ok.join(" \\cdot ")}` : ""}$: ${ok.length > 1 ? "all factors leave" : "a prime or a power of a prime that leaves"} the remainder $1$ on division by $${p}$. Our construction gives it.` : `$${n} = ${X.primes(n).map(([q, e]) => (e > 1 ? `${q}^${e}` : q)).join(" \\cdot ")}$: our construction does not give it. ${known[`${p} ${n}`] ?? ""}`);
    };
    box.append(says, choice([2, 3, 5, 7].map((q) => [q, `$p = ${q}$`]), p, (v) => ((p = v), (n = 1), draw())));
    draw();
  },
};
