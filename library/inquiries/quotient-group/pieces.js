// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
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
const upto = (n) => Array.from({ length: n }, (_, i) => i);
const sign = (l, e = 1) => `${l.toLowerCase()}${(l === l.toLowerCase()) === (e === 1) ? "" : "^{-1}"}`;

export const pieces = {
  percent(box) {
    let a = 374, b = 314;
    const svg = picture(box, "0 0 640 190", "Three shares, exact and rounded"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const v = [a, b, 1000 - a - b], r = v.map(X.rounded), sum = r[0] + r[1] + r[2];
      let x = 20;
      v.forEach((s, i) => {
        const w = 0.6 * s;
        S("rect", { x, y: 20, width: w, height: 60, class: `share share--${i}` }, svg);
        x += w;
        const X0 = 120 + 200 * i;
        S("rect", { x: X0 - 86, y: 108, width: 18, height: 18, rx: 3, class: `share share--${i}` }, svg);
        label(svg, X0 + 10, 125, `${(s / 10).toFixed(1)} %`);
        label(svg, X0 + 10, 164, `rounded ${r[i]}`, "small mid");
      });
      say(says, `$${r.join(" + ")} = ${sum}$. ${sum === 100 ? "This time the names add up." : sum < 100 ? "One per cent is missing." : "There is one per cent too much."}`);
    };
    box.append(says, slider("First share", 100, 450, 1, a, (v) => ((a = v), draw())), slider("Second share", 100, 450, 1, b, (v) => ((b = v), draw())));
    draw();
  },

  blocks(box) {
    let kind = "exchange", far = false;
    const svg = picture(box, "0 0 440 440", "A multiplication table, sorted by lots"), says = line();
    const names = [["exchange", "Three cards, $1$ and an exchange"], ["rounds", "Three cards, $1$ and two rounds"], ["half", "Square, $1$ and the half turn"], ["flip", "Square, $1$ and a flip"], ["turns", "Square, the four turns"]];
    const draw = () => {
      svg.replaceChildren();
      const T = X.table(X.DIVISIONS[kind]), n = T.all.length, s = T.L[0].length, u = 400 / n, most = Math.max(...T.colours.flat());
      T.cells.forEach((row, i) => row.forEach((c, j) => S("rect", { x: 20 + u * j + (far ? 0 : 1.5), y: 20 + u * i + (far ? 0 : 1.5), width: u - (far ? 0 : 3), height: u - (far ? 0 : 3), class: `lot lot--${c}` }, svg)));
      for (let k = 0; k <= n / s; k++) {
        S("line", { x1: 20 + u * s * k, y1: 20, x2: 20 + u * s * k, y2: 420, class: "wall" }, svg);
        S("line", { x1: 20, y1: 20 + u * s * k, x2: 420, y2: 20 + u * s * k, class: "wall" }, svg);
      }
      say(says, `$${T.L.length}$ lots of $${s}$. ${most === 1 ? `Each block has a single colour. From far away it is a table with $${T.L.length}$ rows.` : `Some blocks have $${most}$ colours. The lots cannot be multiplied.`}`);
    };
    const row = choice(names, kind, (v) => ((kind = v), draw()));
    box.append(says, row, choice([[false, "From near"], [true, "From far"]], false, (v) => ((far = v), draw())));
    draw();
  },

  floor(box) {
    const N = 7;
    let floor = [...X.HAT], shown = null;
    const svg = used(box, "0 0 440 440", "Squares that can be added to the floor or taken away"), says = line(), spelt = el('<p class="spelt"></p>');
    const cells = {}, over = group(svg);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
      const c = S("rect", { x: 10 + 60 * i, y: 370 - 60 * j, width: 60, height: 60 }, svg);
      press(c, `Column ${i}, row ${j}`, () => {
        const k = `${i},${j}`;
        floor = floor.includes(k) ? floor.filter((x) => x !== k) : [...floor, k];
        shown = null;
        draw();
      });
      cells[`${i},${j}`] = c;
    }
    svg.append(over);
    const draw = () => {
      const s = new Set(floor), w = X.border(floor), bars = X.cover(floor);
      for (const [k, c] of Object.entries(cells)) c.setAttribute("class", `press tile ${s.has(k) ? "tile--in" : ""}`), c.setAttribute("aria-pressed", s.has(k));
      over.replaceChildren();
      if (shown && bars) for (const b of bars) {
        const [[i, j], , [k, l]] = b.map((c) => c.split(",").map(Number));
        S("line", { x1: 40 + 60 * i, y1: 400 - 60 * j, x2: 40 + 60 * k, y2: 400 - 60 * l, class: "bar" }, over);
      }
      if (w) {
        const go = X.short(w), text = go.map(([l, e]) => sign(l, e)).join("\\,");
        say(spelt, `The walk round it has $${w.length}$ steps. What remains: $${go.length > 16 ? go.slice(0, 16).map(([l, e]) => sign(l, e)).join("\\,") + "\\dots" : text || "1"}$`);
      } else say(spelt, floor.length ? "The border is not one closed path without self-contact." : "There is no floor.");
      const p = X.colours(floor, 1), m = X.colours(floor, -1), even = [p, m].every((c) => c[0] === c[1] && c[1] === c[2]);
      say(says, `$${floor.length}$ squares. ${!floor.length ? "" : `The colours $${p.join(", ")}$ and $${m.join(", ")}$ ${even ? "say nothing against it" : "forbid it"}. The floor ${bars ? "can" : "cannot"} be covered with bars.`}`);
    };
    const put = (f) => () => ((floor = f), (shown = null), draw());
    const rect = (p, q) => upto(q).flatMap((j) => upto(p).map((i) => `${i},${j}`));
    box.append(says, spelt, buttons([["The hat", put([...X.HAT])], ["Six by four", put(rect(6, 4))], ["Five by five", put(rect(5, 5))], ["No floor", put([])], ["Show the bars", () => ((shown = true), draw())]]));
    draw();
  },

  walk(box) {
    let word = "aabbA";
    const says = line(), spelt = el('<p class="spelt"></p>'), svg = picture(box, "0 0 440 440", "A walk on a grid"), R = 5, u = 40, at = ([x, y]) => [220 + u * x, 220 - u * y];
    const draw = (note = "") => {
      svg.replaceChildren();
      const [x, y, A] = X.triple(word), closed = !x && !y;
      for (let i = -R; i < R; i++) for (let j = -R; j < R; j++) {
        const n = X.round(word, i, j), [px, py] = at([i, j + 1]);
        // between the walk and the line x = 0 each square counts once for each time the walk passes
        const m = i >= 0 ? n : n - extra(j);
        S("rect", { x: px, y: py, width: u, height: u, class: `field ${m > 0 ? "field--plus" : m < 0 ? "field--minus" : ""}`, style: m ? `fill-opacity:${Math.min(0.75, 0.25 * Math.abs(m))}` : "" }, svg);
      }
      const p = X.path(word).map(at);
      S("polyline", { points: p.map((q) => q.join()).join(" "), class: "track" }, svg);
      S("circle", { cx: 220, cy: 220, r: 9, class: "start" }, svg);
      S("circle", { cx: p.at(-1)[0], cy: p.at(-1)[1], r: 7, class: "now" }, svg);
      let text = "";
      for (let i = 0, k; i < word.length; i = k) {
        for (k = i; word[k] === word[i]; ) k++;
        const e = (k - i) * (word[i] === word[i].toLowerCase() ? 1 : -1);
        text += `${word[i].toLowerCase()}${e === 1 ? "" : `^{${e}}`}\\,`;
      }
      say(spelt, word ? `$${text}$` : "Nothing yet");
      say(says, `${note}$${word.length}$ steps. The end is $(${x}, ${y})$, and $A = ${A}$.${closed && word ? " The walk is closed, and $A$ is its area, with a minus sign if one walks round clockwise." : ""}`);
    };
    // squares left of the line x = 0 are counted from the other side
    const extra = (j) => {
      let y = 0, n = 0;
      for (const l of word) {
        if (l === "b" && y === j) n++;
        if (l === "B" && y - 1 === j) n--;
        y += X.STEP[l][1];
      }
      return n;
    };
    const add = (l) => {
      if (word.at(-1) === (l === l.toLowerCase() ? l.toUpperCase() : l.toLowerCase())) return (word = word.slice(0, -1)), draw("Taken back. ");
      const [x, y] = X.path(word + l).at(-1);
      if (Math.abs(x) > R || Math.abs(y) > R) return draw("There is no more paper. ");
      if (word.length >= 40) return draw("That is far enough. ");
      word += l;
      draw();
    };
    box.append(says, spelt, buttons([["$a$ right", () => add("a")], ["$b$ up", () => add("b")], ["$a^{-1}$ left", () => add("A")], ["$b^{-1}$ down", () => add("B")]]), buttons([["One step back", () => ((word = word.slice(0, -1)), draw())], ["Begin again", () => ((word = ""), draw())]]));
    draw();
  },

  games(box) {
    const N = X.GAMES.length, says = line(), svg = used(box, "0 0 640 640", "A table of games played together");
    let order = upto(N), asked = new Set(), first = null;
    const name = ([k, n]) => (k === "h" ? `a heap of ${n}` : n === 1 ? "one pin" : `a row of ${n} pins`);
    const icon = (to, [k, n], x, y) => {
      for (let i = 0; i < n; i++) k === "h" ? S("circle", { cx: x + (i % 2 ? 9 : -9) * (n > 1), cy: y + 10 - 18 * Math.floor(i / 2), r: 7.5, class: "stone" }, to) : S("rect", { x: x - 4 * n + 8 * i + 1, y: y - 12, width: 6, height: 26, rx: 3, class: "pin" }, to);
    };
    const ask = (g, h) => {
      asked.add(`${g},${h}`).add(`${h},${g}`);
      const w = X.won([X.GAMES[g], X.GAMES[h]]);
      say(says, `${name(X.GAMES[g]).replace(/^./, (c) => c.toUpperCase())} and ${name(X.GAMES[h])}: ${w ? "the first player can win" : "the first player loses. So the two are worth the same"}.`);
    };
    const draw = () => {
      svg.replaceChildren();
      order.forEach((g, i) => {
        for (const side of [0, 1]) {
          const [x, y] = side ? [30, 92 + 55 * i] : [92 + 55 * i, 30], b = group(svg, { class: `side${first === g && side === 1 ? " side--on" : ""}` });
          S("rect", { x: x - 26, y: y - 26, width: 52, height: 52, rx: 5, class: "plate" }, b);
          icon(b, X.GAMES[g], x, y);
        }
        order.forEach((h, j) => {
          const known = asked.has(`${g},${h}`), w = known && X.won([X.GAMES[g], X.GAMES[h]]);
          const c = S("rect", { x: 66 + 55 * j, y: 66 + 55 * i, width: 52, height: 52, rx: 5, class: `ask ${!known ? "" : w ? "ask--won" : "ask--lost"}` }, svg);
          press(c, `${name(X.GAMES[g])} and ${name(X.GAMES[h])}`, () => (ask(g, h), draw()));
        });
      });
    };
    const all = () => {
      for (const g of order) for (const h of order) asked.add(`${g},${h}`);
      say(says, "The filled places are lost for the first player. Two games with a filled place are worth the same.");
      draw();
    };
    const arrange = () => {
      const lot = (g) => order.filter((h) => !X.won([X.GAMES[g], X.GAMES[h]])).sort((a, b) => a - b)[0];
      order = [...order].sort((g, h) => lot(g) - lot(h) || g - h);
      all();
      say(says, "Games that are worth the same now stand side by side. Each row of pins stands with a heap.");
    };
    const begin = () => {
      order = upto(N);
      asked = new Set();
      say(says, "Press a place in the table: the two games are played together.");
      draw();
    };
    box.append(says, buttons([["Fill the table", all], ["Arrange it", arrange], ["Begin again", begin]]));
    begin();
  },

  dust(box) {
    let k = 0;
    const svg = picture(box, "0 0 640 210", "Points of two lots in a short interval"), says = line(), MID = 1.23456789;
    const draw = () => {
      svg.replaceChildren();
      const w = 10 ** -k, lo = MID - w / 2;
      [[0, 70, "fractions"], [Math.SQRT2, 160, "square root of 2, and fractions"]].forEach(([shift, y, text], r) => {
        S("line", { x1: 20, y1: y, x2: 620, y2: y, class: "axis" }, svg);
        label(svg, 20, y - 34, text, "small");
        for (const [p, q] of X.fractions(lo - shift, lo + w - shift, 24)) S("line", { x1: 20 + (600 * (p / q + shift - lo)) / w, x2: 20 + (600 * (p / q + shift - lo)) / w, y1: y - 20, y2: y + 20, class: `speck speck--${r}` }, svg);
      });
      say(says, `${k ? `Enlarged $${(10 ** k).toLocaleString("en").replace(/,/g, "\\,")}$ times.` : "An interval of length $1$."} Points of both lots lie in it.`);
    };
    box.append(says, slider("Enlarge", 0, 5, 1, 0, (v) => ((k = v), draw())));
    draw();
  },
};
