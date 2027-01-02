// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "small mid") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const L = "ABCDEF";
// A square of buttons; show(r, c) gives [text, classes, label], and hit(r, c) is called when a field is pressed.
const square = (n, show, hit) => {
  const g = el(`<div class="square square--${n}"></div>`), b = [];
  for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) {
    const k = el('<button type="button"></button>');
    k.addEventListener("click", () => hit(r, c));
    b.push(k), g.append(k);
  }
  g.draw = () => b.forEach((k, i) => {
    const [text, cls, label] = show(Math.floor(i / n), i % n);
    k.textContent = text;
    k.className = cls;
    k.setAttribute("aria-label", label);
  });
  return g;
};

export const pieces = {
  torn(box) {
    let G, at, lit;
    const says = line(), name = (r, c) => `row ${r + 1}, column ${c + 1}`;
    const has = (list, r, c) => list.some(([u, v]) => u === r && v === c);
    const board = square(6, (r, c) => {
      const x = G[r][c], cls = [x < 0 ? "empty" : X.TORN[r][c] < 0 ? "mine" : ""];
      if (at && at[0] === r && at[1] === c) cls.push("chosen");
      if (lit && has(lit.ours, r, c)) cls.push("ours");
      if (lit && has(lit.other, r, c)) cls.push("other");
      return [x < 0 ? "" : L[x], cls.join(" ").trim(), `${name(r, c)}: ${x < 0 ? "empty" : L[x]}`];
    }, (r, c) => {
      lit = null;
      if (G[r][c] >= 0) (at = null), say(says, "This letter is known. Choose an empty field.");
      else (at = [r, c]), say(says, "Which letter stood here?");
      board.draw();
    });
    const write = (x) => {
      lit = null;
      if (!at) return say(says, "Choose an empty field first.");
      const [r, c] = at, k = X.corner(G, r, c);
      if (!X.free(G, r, c).includes(x)) say(says, `The letter ${L[x]} already stands in this row or this column.`);
      else if (x !== X.FULL[r][c]) (lit = k && k.letter !== x ? k : null), say(says, lit ? `${L[x]} does not fit. The two marked rectangles agree in three corners.` : `${L[x]} is not the letter that stood here.`);
      else {
        G[r][c] = x;
        at = null;
        const left = G.flat().filter((y) => y < 0).length;
        say(says, left ? `${L[x]} is right. $${left}$ ${left === 1 ? "field is" : "fields are"} still empty.` : "The table is whole again.");
      }
      board.draw();
    };
    const show = () => {
      if (!at) return say(says, "Choose an empty field first.");
            lit = X.corner(G, ...at);
      const one = X.only(G, ...at);
      say(says, lit ? "The two marked rectangles agree in three corners. One has its fourth corner in your field." : X.free(G, ...at).length === 1 ? "No rectangles help here, but only one letter is still missing in this row and column." : one ? `No rectangles help here, but the letter ${L[one[0]]} has no other place in this ${one[1]}.` : "No two rectangles help here yet, and neither do the row and the column alone. Try another field first.");
      board.draw();
    };
    const begin = () => ((G = X.TORN.map((r) => [...r])), (at = lit = null), say(says, "Choose an empty field."), board.draw());
    const keys = buttons([...L].map((l, i) => [l, () => write(i)]));
    keys.classList.add("letters");
    box.append(says, board, keys, buttons([["Show two rectangles", show], ["Begin again", begin]]));
    begin();
  },

  names(box) {
    let which = "six", at = null, tried = new Set();
    const says = line(), more = el('<p class="quiet"></p>'), place = el("<div></div>");
    let board;
    const sq = () => (which === "six" ? X.FULL : X.FIVE);
    const draw = () => {
      const q = sq(), n = q.length;
      board.draw();
      if (!at) return say(says, "Press a field. Its letter becomes $1$, wherever it stands."), say(more, "");
      const bad = X.wrong(X.named(q, ...at)), l = (x) => (x === q[at[0]][at[1]] ? "1" : `\\mathrm{${L[x]}}`);
      say(says, bad.length ? `With this choice $${bad.length}$ of the $${n ** 3}$ triples have $(xy)z \\ne x(yz)$, for example $x = ${l(bad[0][0])}$, $y = ${l(bad[0][1])}$, $z = ${l(bad[0][2])}$.` : `With this choice all $${n ** 3}$ triples have $(xy)z = x(yz)$.`);
      say(more, `The gold row names the columns and the gold column names the rows. Fields tried: $${tried.size}$ of $${n * n}$.`);
    };
    const begin = () => {
      at = null;
      tried = new Set();
      const q = sq();
      board = square(q.length, (r, c) => {
                const here = at && at[0] === r && at[1] === c, on = at && (at[0] === r || at[1] === c), text = at && q[r][c] === q[at[0]][at[1]] ? "1" : L[q[r][c]];
        return [text, here ? "one" : on ? "head" : "", `row ${r + 1}, column ${c + 1}: ${text}`];
      }, (r, c) => ((at = [r, c]), tried.add(`${r}${c}`), draw()));
      place.replaceChildren(board);
      draw();
    };
    box.append(says, place, more, choice([["six", "The table from above"], ["five", "Another square, with five letters"]], which, (v) => ((which = v), begin())));
    begin();
  },

  honest(box) {
    const N = ["1", "a", "b", "c", "d", "e"], tex = (l) => l.map((x) => N[x]).join(", ");
    let key = "first", good, bad, now;
    const says = line(), more = el('<p class="quiet"></p>'), svg = picture(box, "0 0 420 420", "The table with its margins");
    const keys = el('<div class="buttons letters"></div>');
    N.forEach((l, a) => {
      const b = el(`<button type="button" aria-label="Test ${l} in the middle">${l}</button>`);
      b.addEventListener("click", () => ((now = a), (X.middle(X.TABLES[key], a).n ? bad : good).add(a), draw()));
      keys.append(b);
    });
    const draw = () => {
      const P = X.TABLES[key];
      svg.replaceChildren();
      for (let i = 0; i < 6; i++) {
        word(svg, [90 + 60 * i, 38], N[i], "tag tag--now"), word(svg, [30, 98 + 60 * i], N[i], "tag tag--now");
        for (let j = 0; j < 6; j++) S("rect", { x: 62 + 60 * j, y: 62 + 60 * i, width: 56, height: 56, class: now === i || now === j ? "cell cell--on" : "cell" }, svg), word(svg, [90 + 60 * j, 98 + 60 * i], N[P[i][j]], "tag");
      }
      if (now === null) say(says, "Which element shall stand in the middle?");
      else {
        const m = X.middle(P, now);
        say(says, m.n ? `$${N[now]}$ is not good: $${m.n}$ of the $36$ pairs $x, y$ disagree, for example $x = ${N[m.bad[0]]}$, $y = ${N[m.bad[1]]}$.` : `$${N[now]}$ is good in the middle: all $36$ pairs $x, y$ agree.`);
      }
      const all = X.closed(P, good), rest = [...all].filter((x) => !good.has(x)).sort();
      say(more, `${good.size ? `Tested and good: $${tex([...good].sort())}$. ` : ""}${rest.length ? `Good without a test, as products of these: $${tex(rest)}$. ` : ""}${bad.size ? `Not good: $${tex([...bad].sort())}$. ` : ""}${all.size === 6 ? "So this table is honest." : ""}`);
    };
    const begin = () => ((good = new Set()), (bad = new Set()), (now = null), draw());
    box.append(says, keys, more, choice([["first", "First table"], ["second", "Second"], ["third", "Third"]], key, (v) => ((key = v), begin())));
    begin();
  },

  word(box) {
    let w = [-1, 2, 1];
    const svg = picture(box, "0 0 640 300", "The cards on a path, and the arrows of the word"), says = line(), more = el('<p class="quiet"></p>');
    const tex = (l) => (l.length ? l.map((s) => "xab"[Math.abs(s)] + (s < 0 ? "^{-1}" : "")).join("") : "1");
    const draw = (cut) => {
      svg.replaceChildren();
      const n = w.length, x = (i) => 320 + (i - n / 2) * 82, path = X.apply(w, 0), sh = X.shuffles(w);
      [1, 2].forEach((l) => {
        const y = l === 1 ? 118 : 182, up = l === 1 ? -1 : 1;
        sh[l].f.forEach((to, from) => {
          if (!sh[l].asked[from]) return;
          const d = Math.sign(to - from), m = (x(from) + x(to)) / 2;
          S("path", { d: `M${x(from) + 6 * d} ${y}Q${m} ${y + 56 * up} ${x(to) - 8 * d} ${y + 3 * up}`, class: `way way--${l}` }, svg);
          S("path", { d: `M${x(to) - 4 * d} ${y - 2 * up}l${-17 * d} ${2 * up}l${10 * d} ${13 * up}Z`, class: `tip tip--${l}` }, svg);
          word(svg, [m, y + (l === 1 ? -40 : 54)], l === 1 ? "a" : "b", `tag tag--${l}`);
        });
      });
      for (let i = 0; i <= n; i++) S("circle", { cx: x(i), cy: 150, r: 21, class: i === path.at(-1) ? "disc disc--on" : "disc" }, svg), word(svg, [x(i), 157], i, i === path.at(-1) ? "tag tag--light" : "tag");
      const list = (l) => sh[l].f.join(", ");
      say(says, `${cut ? "A letter met its inverse, and both are gone. " : ""}The word is $${tex(w)}$. ${n ? `Read from the right, it leads the card $0$ to $${path.at(-1)}$.` : "It moves no card."}`);
      say(more, `Whole shuffles: the cards $${[...sh[1].f.keys()].join(", ")}$ go under $a$ to $${list(1)}$ and under $b$ to $${list(2)}$. The arrows show what the word asked for, the rest was filled in.`);
    };
    const put = (s) => () => {
      if (w.length >= 7 && w[0] !== -s) return say(says, `The word is $${tex(w)}$. There is no room for more letters. Begin again, or put an inverse in front.`);
      const n = w.length;
      w = X.add(w, s);
      draw(w.length < n);
    };
    box.append(says, caption("Put in front of the word:"), buttons([["a", put(1)], ["a⁻¹", put(-1)], ["b", put(2)], ["b⁻¹", put(-2)]]), buttons([["Begin again", () => ((w = []), draw())]]), more);
    draw();
  },

  chain(box) {
    let p = 11;
    const svg = picture(box, "0 0 420 420", "A clock on which the hand always doubles"), says = line(), place = el("<div></div>");
    const next = buttons([["Go to the neighbour", () => {
      const q = X.primes(X.doubling(p).length)[0];
      if (q > 2) (p = q), dial(), draw();
      else say(says, `The steps on this clock are $${X.doubling(p).length}$, and so the neighbour's order is divisible by $2$. On a clock with $2$ hours doubling $1$ gives $0$ and never comes back to $1$. The chain ends here.`);
    }]]);
    const draw = () => {
      svg.replaceChildren();
      const at = (h, r = 160) => [210 + r * Math.sin((2 * Math.PI * h) / p), 210 - r * Math.cos((2 * Math.PI * h) / p)], o = X.doubling(p), q = X.primes(o.length);
      S("circle", { cx: 210, cy: 210, r: 160, class: "ring" }, svg);
      S("polygon", { points: o.map((h) => at(h).map((v) => v.toFixed(1)).join()).join(" "), class: "round" }, svg);
      for (let h = 0; h < p; h++) {
        const [cx, cy] = at(h);
        S("circle", { cx, cy, r: o.includes(h) ? 7 : 4, class: o.includes(h) ? "lit" : "dim" }, svg);
        if (p < 24 || h % 5 === 0 || h === 1) word(svg, at(h, 188).map((v, j) => v + 6 * j), h, h === 1 ? "tag tag--now" : "tag");
      }
      say(says, `On the clock with $${p}$ hours doubling comes back to $1$ after $${o.length}$ steps. The order of the neighbour is divisible by $${o.length}$, so by the ${q.length === 1 ? "prime" : "primes"} $${q.join(", ")}$.`);
    };
    const dial = () => place.replaceChildren(slider("Another prime", 0, X.ODD.length - 1, 1, X.ODD.indexOf(p), (v) => ((p = X.ODD[v]), draw())));
    box.append(says, place, next);
    dial();
    draw();
  },

  slide(box) {
    let at = [0, 3];
    const svg = used(box, "0 0 640 330", "A square of four fields with two tiles"), says = line(), xy = (i) => [175 + 150 * (i % 2), 15 + 150 * (i >> 1)];
    for (let i = 0; i < 4; i++) S("rect", { x: xy(i)[0], y: xy(i)[1], width: 140, height: 140, class: "slot" }, svg);
    const arrows = group(svg), tiles = [0, 1].map((k) => {
      const g = group(svg);
      S("rect", { width: 140, height: 140, class: `tile tile--${k}` }, g);
      word(g, [70, 88], "ab"[k], "big");
      return g;
    });
    const goal = [0, 1, 2, 3].map((i) => {
      const g = S("rect", { x: xy(i)[0] + 4, y: xy(i)[1] + 4, width: 132, height: 132, rx: 8, class: "press go" }, arrows);
      press(g, `Field ${["above left", "above right", "below left", "below right"][i]}`, () => go(i));
      return g;
    });
    // An empty field takes the tile that stands beside it; if both do, the one that moved less recently.
    let last = 1;
    const go = (i) => {
      if (at.includes(i)) return say(says, "Press an empty field. A tile that has a side in common with it moves there.");
      const can = [0, 1].filter((k) => X.side(at[k], i)), k = can.length === 2 ? 1 - last : can[0];
      (at[k] = i), (last = k);
      draw();
    };
    const f = (i) => ["a", "b"][at.indexOf(i)] ?? "1";
    const draw = () => {
      tiles.forEach((g, k) => g.setAttribute("transform", `translate(${xy(at[k])})`));
      goal.forEach((g, i) => g.setAttribute("aria-label", `Field ${["above left", "above right", "below left", "below right"][i]}: ${at.includes(i) ? "ab"[at.indexOf(i)] : "empty"}`));
      const [i, j] = [...at].sort(), short = X.side(...at) ? (i >> 1 === j >> 1 ? `${f(i)} \\cdot ${f(j)}` : `${f(i)} * ${f(j)}`) : "";
      say(says, `By rows $(${f(0)} \\cdot ${f(1)}) * (${f(2)} \\cdot ${f(3)})$, by columns $(${f(0)} * ${f(2)}) \\cdot (${f(1)} * ${f(3)})$. ${short ? `In short $${short}$.` : `In short $${f(i)} * ${f(j)}$ by rows, and $${at.includes(0) ? `${f(i)} \\cdot ${f(j)}` : `${f(j)} \\cdot ${f(i)}`}$ by columns.`}`);
    };
    svg.append(arrows);
    box.append(says, caption("Press an empty field."), buttons([["Back to the beginning", () => ((at = [0, 3]), (last = 1), draw())]]));
    draw();
  },

  alike(box) {
    const id = [0, 1, 2, 3, 4], svg = picture(box, "0 0 640 420", "The net of ten places, and where each goes"), says = line(), N = "ABCDE", nm = (p) => p.map((x) => N[x]).join("");
    let t = [...id], held = null;
    // outside AB CD EA BC DE, inside the neighbours that are left
    const out = [[0, 1], [2, 3], [0, 4], [1, 2], [3, 4]], ins = out.map((p, i) => X.PAIRS.find((q) => X.joined(p, q) && String(q) !== String(out[(i + 1) % 5]) && String(q) !== String(out[(i + 4) % 5])));
    const at = (r, i) => [320 + r * Math.sin((2 * Math.PI * i) / 5), 218 - r * Math.cos((2 * Math.PI * i) / 5)];
    const pos = new Map([...out.map((p, i) => [String(p), at(180, i)]), ...ins.map((p, i) => [String(p), at(92, i)])]);
    const keys = el('<div class="buttons letters"></div>');
    id.forEach((x) => {
      const b = el(`<button type="button" aria-pressed="false">${N[x]}</button>`);
      b.addEventListener("click", () => {
        if (held === null) held = x;
        else {
          if (held !== x) t = t.map((y) => (y === held ? x : y === x ? held : y));
          held = null;
        }
        draw();
      });
      keys.append(b);
    });
    const draw = () => {
      svg.replaceChildren();
      [...keys.children].forEach((b, i) => b.setAttribute("aria-pressed", i === held));
      X.PAIRS.forEach((p, i) => X.PAIRS.slice(i + 1).forEach((q) => X.joined(p, q) && S("line", { x1: pos.get(String(p))[0], y1: pos.get(String(p))[1], x2: pos.get(String(q))[0], y2: pos.get(String(q))[1], class: "road" }, svg)));
      const stay = X.PAIRS.filter((p) => String(X.moved(t, p)) === String(p)), twice = id.every((x) => t[t[x]] === x);
      X.PAIRS.forEach((p) => {
        const [cx, cy] = pos.get(String(p)), s = stay.includes(p);
        S("circle", { cx, cy, r: 27, class: s ? "town town--stay" : "town" }, svg);
        word(svg, [cx, cy + 6], nm(X.moved(t, p)), "tag");
      });
      say(says, held !== null ? `Exchange ${N[held]} with which letter?` : `${id.some((x) => t[x] !== x) ? `Now ${id.filter((x) => t[x] !== x).map((x) => `${N[x]} → ${N[t[x]]}`).join(", ")}.` : "Nothing is moved."} Places that stay: ${stay.length ? stay.map(nm).join(", ") : "none"}. Done twice, ${twice ? "it is nothing." : "it is not nothing."}`);
    };
    box.append(says, caption("Press two letters to exchange them. Each place shows where it goes."), keys, buttons([["All back", () => ((t = [...id]), (held = null), draw())]]));
    draw();
  },
};
