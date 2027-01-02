// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, focused } from "../draw.js";
import * as X from "./math.js";

const H = 34;
/** Rows of sticks on the ground. `hit(row, height)` is called for a stick that may be pulled. */
function rows(svg, list, { x0 = 60, gap = 84, ground = 226, may = () => false, hit, from = 0, h = H }) {
  S("line", { x1: x0 - 44, y1: ground, x2: x0 + gap * (Math.max(list.length, 1) - 1) + 44, y2: ground, class: "ground" }, svg);
  list.forEach((w, i) => [...w].forEach((c, j) => {
    const x = x0 + gap * i, y = ground - h * (j + 1), b = Math.min(64, gap - 20);
    const g = S("g", { class: `stick ${c === "L" ? "lia" : "rob"}` }, svg);
    S("rect", { x: x - b / 2, y: y + 2, width: b, height: h - 4, rx: 5 }, g);
    S("text", { x, y: y + h / 2 + 1 }, g).textContent = c;
    if (may(c)) {
      g.dataset.key = `${i + from}.${j}`;
      press(g, `Stick ${j + 1} of row ${i + from + 1}, ${c === "L" ? "Lia" : "Rob"}`, () => hit(i, j));
    }
  }));
}
const other = { L: "R", R: "L" }, name = { L: "Lia", R: "Rob" };
const keep = (box, draw) => {
  const old = focused(box)?.dataset?.key;
  draw();
  if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
};
const sign = (v) => inline(`$${X.tex(v)}$`);

export const pieces = {
  play(box) {
    let key = "a", first = "L", list, over, text;
    const fig = el('<div class="sticks"></div>'), svg = picture(fig, "0 0 640 200", "Rows of sticks"), says = line();
    const tell = (r) => `row $${r[0] + 1}$, stick $${r[1] + 1}$`;
    const rob = () => {
      const m = X.best(list, "R");
      if (!m) return (over = true), " Rob has no stick left. **You win.**";
      list = X.pull(list, m);
      const lost = !X.moves(list, "L").length;
      if (lost) over = true;
      return ` Rob pulls ${tell(m)}.${lost ? " You have no stick left. **Rob wins.**" : " Your move."}`;
    };
    const fresh = () => {
      (list = [...X.starts[key]]), (over = false);
      text = first === "L" ? "You begin. Pull one of the sticks marked $L$." : rob().trim();
      draw();
    };
    const draw = () => {
      svg.replaceChildren();
      rows(svg, list, { x0: 80, gap: 118, h: 46, ground: 192, may: (c) => c === "L" && !over, hit: (i, j) => { list = X.pull(list, [i, j]); text = `You pull ${tell([i, j])}.${rob()}`; keep(box, draw); } });
      says.innerHTML = inline(text);
    };
    box.append(choice([["a", "Three rows"], ["b", "Four rows"], ["c", "Other three"], ["d", "Again three"], ["e", "Five rows"]], key, (v) => ((key = v), fresh())), fig, says, choice([["L", "You begin"], ["R", "Rob begins"]], first, (v) => ((first = v), fresh())), buttons([["Again", fresh]]));
    fresh();
  },

  copy(box) {
    const start = ["LRRL", "RL", "LLR"];
    let list, turn, text;
    const fig = el('<div class="sticks"></div>'), svg = picture(fig, "0 0 640 200", "Three rows and their mirror images"), says = line();
    const fresh = () => ((list = [...start, ...start.map(X.mirror)]), (turn = null), (text = "You may be Lia or Rob. Pull any stick."), draw());
    const hit = (i, j) => {
      const who = list[i][j], k = (i + 3) % 6;
      turn = who;
      list = X.pull(X.pull(list, [i, j]), [k, j]);
      const left = X.moves(list, who).length;
      text = `${name[who]} pulls in row $${i + 1}$, and ${name[other[who]]} pulls the same stick in row $${k + 1}$. ${left ? `${name[who]} has to move again.` : `${name[who]} has no stick left and loses.`}`;
      keep(box, draw);
    };
    const draw = () => {
      svg.replaceChildren();
      S("line", { x1: 320, y1: 8, x2: 320, y2: 192, class: "glass" }, svg);
      const o = { ground: 192, gap: 92, h: 46, may: (c) => turn === null || c === turn };
      rows(svg, list.slice(0, 3), { ...o, x0: 66, hit });
      rows(svg, list.slice(3), { ...o, x0: 390, hit: (i, j) => hit(i + 3, j), from: 3 });
      says.innerHTML = inline(text);
    };
    box.append(fig, says, buttons([["Again", fresh]]));
    fresh();
  },

  row(box) {
    let w = "";
    const fig = el('<div class="sticks"></div>'), svg = picture(fig, "0 0 640 300", "A row and its steps on the line"), says = line();
    const draw = () => {
      svg.replaceChildren();
      rows(svg, [w], { x0: 62, ground: 288 });
      const at = (v) => 390 + 72 * v;
      S("line", { x1: 130, y1: 288, x2: 630, y2: 288, class: "axis" }, svg);
      for (let v = -3; v <= 3; v++) {
        S("line", { x1: at(v), y1: 281, x2: at(v), y2: 295, class: "axis" }, svg);
        S("text", { x: at(v) + 11, y: 272, class: "mark" }, svg).textContent = v < 0 ? `−${-v}` : v;
      }
      let v = 0;
      X.counts(w).forEach((c, j) => {
        const y = 288 - H * (j + 0.5);
        S("line", { x1: at(v), y1: y, x2: at(v + c), y2: y, class: c > 0 ? "go lia" : "go rob" }, svg);
        S("line", { x1: at(v + c), y1: y, x2: at(v + c), y2: y - H, class: "up" }, svg);
        S("circle", { cx: at(v + c), cy: y, r: 5, class: "stop" }, svg);
        v += c;
      });
      says.innerHTML = w ? inline(`$${w}$ is worth $${X.counts(w).map((c, i) => (c < 0 ? "-" : i ? "+" : "") + X.tex(Math.abs(c))).join(" ")} = ${X.tex(v)}$.${v === 0.625 ? " That is it." : ""}`) : "No stick yet.";
      add.children[0].disabled = w.length > 6 || (w.length === 3 && /^L*$/.test(w));
      add.children[1].disabled = w.length > 6 || (w.length === 3 && /^R*$/.test(w));
      add.children[2].disabled = add.children[3].disabled = !w;
    };
    const set = (v) => () => ((w = v()), draw());
    const add = buttons([["One of Lia's", set(() => w + "L")], ["One of Rob's", set(() => w + "R")], ["Take the top one", set(() => w.slice(0, -1))], ["From the start", set(() => "")]]);
    box.append(fig, says, add);
    draw();
  },

  balance(box) {
    let i = 0, w = "";
    const fig = el('<div class="sticks"></div>'), svg = picture(fig, "0 0 640 226", "Rows that stand on the table, and yours"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const r = X.riddles[i], list = [...r, w], v = X.total(list);
      rows(svg, list, { x0: 90, gap: 115, ground: 192 });
      S("text", { x: 90 + 115 * r.length, y: 213, class: "mark" }, svg).textContent = "yours";
      says.innerHTML = v > 0 ? "Lia wins, whoever begins." : v < 0 ? "Rob wins, whoever begins." : inline("**Whoever begins loses.** The rows balance.");
      add.children[0].disabled = add.children[1].disabled = w.length > 4;
      add.children[2].disabled = !w;
    };
    const set = (f) => () => ((w = f()), draw());
    const add = buttons([["One of Lia's", set(() => w + "L")], ["One of Rob's", set(() => w + "R")], ["Take the top one", set(() => w.slice(0, -1))]]);
    box.append(choice(X.riddles.map((_, k) => [k, `Table $${k + 1}$`]), i, (v) => ((i = v), (w = ""), draw())), fig, says, add);
    draw();
  },

  between(box) {
    let a = 2, b = 7;
    const fig = el('<div class="sticks"></div>'), svg = picture(fig, "0 0 640 130", "Two numbers and the simplest one between them"), says = line(), row = el('<div class="two"></div>');
    const field = (text, get, set) => {
      const d = el(`<div><h4>${text}</h4></div>`), out = el("<output></output>");
      const by = (s) => () => (set(get() + s), draw());
      const bs = buttons([["$-1$", by(-1)], ["$-\\frac18$", by(-0.125)], ["$+\\frac18$", by(0.125)], ["$+1$", by(1)]]);
      d.append(out, bs);
      d.out = out;
      d.bs = [...bs.children];
      return d;
    };
    const one = field("Lia's move leads to", () => a, (v) => (a = v)), two = field("Rob's move leads to", () => b, (v) => (b = v));
    const draw = () => {
      svg.replaceChildren();
      const at = (v) => 320 + 37 * v, x = X.simplest(a, b);
      S("line", { x1: 10, y1: 80, x2: 630, y2: 80, class: "axis" }, svg);
      for (let v = -8; v <= 8; v++) {
        S("line", { x1: at(v), y1: 74, x2: at(v), y2: 86, class: "axis" }, svg);
        if (v % 2 === 0) S("text", { x: at(v), y: 108, class: "mark" }, svg).textContent = v < 0 ? `−${-v}` : v;
      }
      S("line", { x1: at(a), y1: 80, x2: at(b), y2: 80, class: "span" }, svg);
      S("circle", { cx: at(a), cy: 80, r: 8, class: "end lia" }, svg);
      S("circle", { cx: at(b), cy: 80, r: 8, class: "end rob" }, svg);
      S("path", { d: `M${at(x)},70 l-10,-22 h20 z`, class: "here" }, svg);
      one.out.innerHTML = sign(a);
      two.out.innerHTML = sign(b);
      [-1, -0.125, 0.125, 1].forEach((s, i) => {
        one.bs[i].disabled = a + s < -8 || a + s >= b;
        two.bs[i].disabled = b + s > 8 || b + s <= a;
      });
      says.innerHTML = inline(`The position is worth $${X.tex(x)}$${x === 0 ? ", the empty row" : `, the row $${X.row(x)}$`}. ${x === (a + b) / 2 ? "That is the middle." : `The middle would be $${X.tex((a + b) / 2)}$.`}`);
    };
    row.append(one, two);
    box.append(row, fig, says);
    draw();
  },

  endless(box) {
    const list = { third: ["$\\frac13$", 1 / 3, "\\frac13"], fifth: ["$\\frac35$", 0.6, "\\frac35"], root: ["$\\sqrt2$", Math.SQRT2, "\\sqrt2"], pi: ["$\\pi$", Math.PI, "\\pi"] };
    let key = "third", n = 3;
    const fig = el('<div class="sticks"></div>'), svg = picture(fig, "0 0 640 250", "A row that grows, and where it has come to"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const [, x, t] = list[key], w = X.row(x, n), c = X.counts(w), v = X.value(w);
      [...w].forEach((k, j) => {
        const g = S("g", { class: `stick ${k === "L" ? "lia" : "rob"}` }, svg);
        S("rect", { x: 14 + 38.5 * j, y: 190, width: 35, height: 36, rx: 5 }, g);
        S("text", { x: 31.5 + 38.5 * j, y: 209 }, g).textContent = k;
      });
      const top = key === "pi" ? 4.2 : key === "root" ? 2.1 : 1.05, y = (u) => 165 - (150 * u) / top;
      S("line", { x1: 10, y1: y(0), x2: 630, y2: y(0), class: "axis" }, svg);
      S("line", { x1: 10, y1: y(x), x2: 630, y2: y(x), class: "aim" }, svg);
      let u = 0, d = `M12,${y(0)}`;
      c.forEach((s, j) => ((u += s), (d += ` L${31.5 + 38.5 * j},${y(u)}`)));
      S("path", { d, class: "way" }, svg);
      u = 0;
      c.forEach((s, j) => ((u += s), S("circle", { cx: 31.5 + 38.5 * j, cy: y(u), r: 4.5, class: "stop" }, svg)));
      says.innerHTML = inline(`After $${n}$ sticks one is at $${X.tex(v)}$, ${v < x ? "below" : "above"} $${t}$. The last step was $${X.tex(Math.abs(c[c.length - 1]))}$.`);
      more.children[0].disabled = n >= 16;
      more.children[1].disabled = n <= 1;
    };
    const more = buttons([["One more stick", () => (n++, draw())], ["One less", () => (n--, draw())]]);
    box.append(choice(Object.entries(list).map(([k, [s]]) => [k, s]), key, (v) => ((key = v), draw())), fig, el("<figcaption>The ground is on the left. Above each stick one sees where the row has come to.</figcaption>"), says, more);
    draw();
  },

  dominoes(box) {
    const sizes = { 2: [2, 2], 3: [3, 2], 33: [3, 3], 4: [4, 4] };
    let key = "2", first = "L", turn, b, put;
    const fig = el('<div class="sticks board"></div>'), svg = picture(fig, "0 0 640 290", "A board with dominoes"), says = line();
    const fresh = () => {
      const [w, h] = sizes[key];
      (b = "0".repeat(w * h)), (put = []), (turn = first), draw();
    };
    const draw = () => {
      svg.replaceChildren();
      const [w, h] = sizes[key], c = 66, x0 = 320 - (w * c) / 2, y0 = 145 - (h * c) / 2;
      X.range(w * h).forEach((i) => {
        const x = x0 + (i % w) * c, y = y0 + Math.floor(i / w) * c, n = X.place(b, w, turn, i);
        const g = S("g", { class: "field" }, svg);
        S("rect", { x, y, width: c, height: c }, g);
        if (n !== null) {
          g.dataset.key = i;
          press(g, `${name[turn]} at column ${(i % w) + 1}, line ${Math.floor(i / w) + 1}`, () => (put.push([turn, i]), (b = n), (turn = other[turn]), keep(box, draw)));
        }
      });
      for (const [who, i] of put) {
        const x = x0 + (i % w) * c, y = y0 + Math.floor(i / w) * c, g = S("g", { class: `stick ${who === "L" ? "lia" : "rob"}` }, svg);
        S("rect", { x: x + 7, y: y + 7, width: (who === "L" ? c : 2 * c) - 14, height: (who === "L" ? 2 * c : c) - 14, rx: 8 }, g);
        S("text", { x: x + (who === "L" ? c / 2 : c), y: y + (who === "L" ? c : c / 2) + 1 }, g).textContent = who;
      }
      const can = X.range(w * h).some((i) => X.place(b, w, turn, i) !== null);
      const l = X.wins(b, w, "L") ? "Lia" : "Rob", r = X.wins(b, w, "R") ? "Rob" : "Lia";
      says.innerHTML = inline(can ? `${name[turn]} is on move. If both play well from here: ${l === r ? `${l} wins, whoever moves now` : l === "Lia" ? "whoever moves now wins" : "whoever moves now loses"}.` : `${name[turn]} has no place left. **${name[other[turn]]} wins.**`);
    };
    box.append(choice([["2", "$2$ by $2$"], ["3", "$3$ wide, $2$ high"], ["33", "$3$ by $3$"], ["4", "$4$ by $4$"]], key, (v) => ((key = v), fresh())), fig, says, choice([["L", "Lia begins"], ["R", "Rob begins"]], first, (v) => ((first = v), fresh())), buttons([["Empty the board", fresh]]));
    fresh();
  },
};
