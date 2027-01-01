// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, focused } from "../draw.js";
import * as X from "./math.js";

const times = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
/** n places on a ring round (cx, cy), the first at the top. */
const round = (n, cx, cy, r, ry = r) => X.range(n).map((i) => [cx + r * Math.sin((2 * Math.PI * i) / n), cy - ry * Math.cos((2 * Math.PI * i) / n)]);
const head = (svg, x, y, t, cls) => S("polygon", { points: [0, 2.6, -2.6].map((d) => `${x + 11 * Math.cos(t + d)},${y + 11 * Math.sin(t + d)}`).join(" "), class: `tip ${cls}` }, svg);
/** An arrow from one place to another, bent to its left, or a loop away from `mid`. */
function arrow(svg, p, q, r, { cls = "", bend = 16, mid = [320, 200] } = {}) {
  if (p === q) {
    const t = Math.atan2(p[1] - mid[1], p[0] - mid[0]), at = (d, a) => [p[0] + d * Math.cos(t + a), p[1] + d * Math.sin(t + a)];
    const [a, b, c, d] = [at(r, -0.5), at(r + 48, -0.62), at(r + 48, 0.62), at(r + 10, 0.42)];
    S("path", { d: `M${a} C${b} ${c} ${d}`, class: `way ${cls}` }, svg);
    return head(svg, ...d, t + Math.PI + 0.1, cls);
  }
  const d = Math.hypot(q[0] - p[0], q[1] - p[1]), nx = (q[1] - p[1]) / d, ny = (p[0] - q[0]) / d;
  const c = [(p[0] + q[0]) / 2 + 2 * bend * nx, (p[1] + q[1]) / 2 + 2 * bend * ny];
  const from = Math.atan2(c[1] - p[1], c[0] - p[0]), to = Math.atan2(q[1] - c[1], q[0] - c[0]);
  const b = [q[0] - (r + 10) * Math.cos(to), q[1] - (r + 10) * Math.sin(to)];
  S("path", { d: `M${p[0] + r * Math.cos(from)},${p[1] + r * Math.sin(from)} Q${c} ${b}`, class: `way ${cls}` }, svg);
  head(svg, ...b, to, cls);
}
const person = (svg, [x, y], r, text, cls = "") => {
  const g = S("g", { class: `person ${cls}` }, svg);
  S("circle", { cx: x, cy: y, r }, g);
  if (text !== "") S("text", { x, y: y + 1 }, g).textContent = text;
  return g;
};
/** Draws anew and gives the focus back to the same thing. */
const keep = (box, draw) => {
  const old = focused(box)?.dataset?.key;
  draw();
  if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
};

export const pieces = {
  crowd(box) {
    const start = [3, 4, 7, 6, 4, 2, 0, 1, 3], at = round(9, 320, 215, 205, 165);
    let f = [...start], hand = null, k = 0;
    const fig = el('<div class="crowd"></div>'), svg = picture(fig, "0 0 640 430", "Nine people who point at one another"), says = line();
    const hit = (x) => {
      if (hand === null) hand = x;
      else (f[hand] = x), (hand = null), (k = 0);
      keep(box, draw);
    };
    const draw = () => {
      svg.replaceChildren();
      const on = X.occupied(f, k);
      f.forEach((y, x) => arrow(svg, at[x], at[y], 27, { cls: x === hand ? "held" : "", mid: [320, 215] }));
      at.forEach((p, x) => {
        const g = person(svg, p, 27, x + 1, `${on.includes(x) ? "on" : ""} ${x === hand ? "held" : ""}`);
        g.dataset.key = x;
        press(g, `Person ${x + 1}, points at ${f[x] + 1}`, () => hit(x));
      });
      const n = X.settles(f);
      says.innerHTML = inline(hand !== null ? `At whom shall ${hand + 1} point?` : k === 0 ? "All nine places are occupied." : `After ${times(k, "move")} ${on.length === 1 ? "one place is" : `${on.length} places are`} occupied. ${k > n ? `The number has not fallen since move $${n}$.` : ""}${k === 8 && n === 8 ? " It took all eight moves." : ""}`);
    };
    box.append(fig, says, buttons([["All move", () => ((hand = null), k < 12 && k++, draw())], ["Back to the start", () => ((k = 0), (hand = null), draw())], ["Other fingers", () => ((f = f.map(() => Math.floor(Math.random() * 9))), (k = 0), (hand = null), draw())]]));
    draw();
  },

  marks(box) {
    let b = 0, s = 0, q = 0, t = 0, phase = 1, was = null;
    const row = el('<div class="pages"></div>'), says = line();
    const cells = X.range(13).map((i) => { const d = el(`<div><small>${i}</small><b></b><i></i></div>`); row.append(d); return d; });
    const go = buttons([["Slow one step, fast two", () => step()], ["Put the slow one back to page $0$", () => ((s = 0), (phase = 2), (t = 0), draw())], ["Both one step", () => step()]]);
    const step = () => {
      const f = X.books[b];
      was = [s, q];
      s = f[s];
      q = phase === 1 ? f[f[q]] : f[q];
      t++;
      draw();
    };
    const fresh = () => ((s = q = t = 0), (phase = 1), (was = null), draw());
    const draw = () => {
      const f = X.books[b], met = t > 0 && s === q;
      cells.forEach((d, i) => {
        const here = [s === i && "slow", q === i && "fast"].filter(Boolean);
        d.className = here.join(" ");
        d.querySelector("b").textContent = here.length || (phase === 2 && met && was.includes(i)) ? f[i] : "";
        d.querySelector("i").textContent = here.length === 2 ? "both" : here[0] ?? "";
      });
      go.children[0].disabled = phase === 2 || met;
      go.children[1].disabled = phase === 2 || !met;
      go.children[2].disabled = phase === 1 || met;
      says.innerHTML = inline(
        phase === 1
          ? t === 0 ? "Both bookmarks are at page $0$. The other pages are closed." : met ? `They meet at page $${s}$ after ${times(t, "move")}.` : `After ${times(t, "move")}: the slow one is at page $${s}$, the fast one at page $${q}$.`
          : met ? `They meet at page $${s}$. They came from the pages $${was[0]}$ and $${was[1]}$. On both of them the number $${s}$ is printed.` : `The slow one is at page $${s}$ and the other at page $${q}$.`,
      );
    };
    box.append(choice([[0, "First book"], [1, "Second book"], [2, "Third book"]], 0, (v) => ((b = v), fresh())), row, says, go);
    draw();
  },

  houses(box) {
    const at = round(6, 320, 200, 200, 145);
    let first = X.wishes[1][0], left = X.range(6), gets = [];
    const fig = el('<div class="crowd"></div>'), svg = picture(fig, "0 0 640 400", "Six people who point at the owners of houses"), says = line(), list = el('<div class="wishes"></div>');
    const wish = () => X.lie(first);
    const fresh = () => ((left = X.range(6)), (gets = []), draw("Everybody points at the best house that is left."));
    const hit = (x) => {
      const r = X.swapRing(wish(), left, x), to = X.points(wish(), left);
      if (!r) return keep(box, () => draw(`${X.names[x]} does not stand in a ring.`));
      r.forEach((y) => (gets[y] = to[y]));
      left = left.filter((y) => !r.includes(y));
      const what = r.length === 1 ? `${X.names[x]} stays at home.` : `${r.map((y) => `${X.names[y]} gets the house of ${X.names[to[y]]}`).join(", ")}.`;
      const end = left.length ? "" : first === X.wishes[1][0] ? " All have a house. Now let Ben say something else." : ` All have a house. ${X.wishes[1].indexOf(gets[1]) === 2 ? "Ben has the same house as with the truth." : "With the truth Ben would have got the house of Emil, and Ben likes that better."}`;
      keep(box, () => draw(what + end));
    };
    const draw = (text) => {
      svg.replaceChildren();
      const w = wish(), to = X.points(w, left);
      left.forEach((x) => arrow(svg, at[x], at[to[x]], 38, { mid: [320, 200] }));
      at.forEach((p, x) => {
        const g = person(svg, p, 38, X.names[x], left.includes(x) ? "" : "gone");
        if (left.includes(x)) (g.dataset.key = x), press(g, `${X.names[x]} points at the house of ${X.names[to[x]]}`, () => hit(x));
      });
      list.replaceChildren(...w.map((h, x) => el(`<p><b>${X.names[x]}</b>${h.map((y) => `<span class="${gets[x] === y ? "got" : left.includes(y) ? "" : "away"}">${X.names[y]}</span>`).join("")}</p>`)));
      says.innerHTML = inline(text);
    };
    box.append(el("<figcaption>Ben says that the best house is the one of</figcaption>"), choice(X.names.map((n, i) => [i, n]), first, (v) => ((first = v), fresh())), fig, says, el("<figcaption>What they say, the best house first</figcaption>"), list, buttons([["Begin again", fresh]]));
    fresh();
  },

  rows(box) {
    const kinds = [["A", "It begins in $A$"], ["B", "It begins in $B$"], ["", "It has no beginning"]];
    box.append(el("<figcaption>Discs belong to A, squares to B. Everyone points to the right.</figcaption>"));
    for (const [first, name] of kinds) {
      let to = true;
      const fig = el('<div class="row"></div>'), svg = picture(fig, "0 0 640 92", `A row: ${name.replace(/\$/g, "")}`), says = line();
      const draw = () => {
        svg.replaceChildren();
        const isA = (i) => (first === "B" ? i % 2 === 1 : i % 2 === 0), x = (i) => 60 + 84 * i, n = 7;
        for (let i = first ? 0 : -1; i < n; i++) {
          const pair = isA(i) === to;
          S("line", { x1: x(i), y1: 44, x2: x(i + 1), y2: 44, class: pair ? "pair" : "thin" }, svg);
          if (!pair) head(svg, x(i) + 50, 44, 0, "");
        }
        const alone = first === "A" ? !to : first === "B" ? to : false;
        for (let i = 0; i < n; i++) {
          const cls = i === 0 && alone ? "one alone" : "one";
          if (isA(i)) S("circle", { cx: x(i), cy: 44, r: 21, class: cls }, svg);
          else S("rect", { x: x(i) - 19, y: 25, width: 38, height: 38, class: cls }, svg);
          S("text", { x: x(i), y: 45 }, svg).textContent = isA(i) ? "A" : "B";
        }
        says.innerHTML = inline(alone ? `The first one, in $${first}$, stays alone.` : "Everyone in this row is married.");
      };
      box.append(el(`<h4>${inline(name)}</h4>`), fig, choice([[true, "$A$ marries the one it points at"], [false, "$A$ marries the one who points at it"]], to, (v) => ((to = v), draw())), says);
      draw();
    }
  },

  half(box) {
    const kinds = { 3: [3], 4: [4], 5: [5], 44: [4, 4], 444: [4, 4, 4], 35: [3, 5] };
    let key = "4", f, at, g, now, done;
    const fig = el('<div class="crowd"></div>'), svg = picture(fig, "0 0 640 250", "Rings of people, with half steps"), says = line();
    const fresh = () => {
      const l = kinds[key], w = 640 / l.length;
      f = X.crowdOf(l);
      at = l.flatMap((n, i) => round(n, w * (i + 0.5), 125, Math.min(95, w / 2 - 34), 92));
      (g = []), (now = 0), (done = false);
      draw(`Where does the half step take person $1$?`);
    };
    const hit = (y) => {
      if (done) return;
      const r = X.follow(f, g, now, y);
      g = r.g;
      const next = X.range(f.length).find((x) => g[x] === undefined);
      let text;
      if (!r.ok) (done = true), (text = `This goes wrong: person $${r.at + 1}$ would have to go to two places. Begin again.`);
      else if (next === undefined) {
        done = true;
        text = X.isHalf(f, g) ? "It works. Two coloured steps are always one grey step." : "This goes wrong.";
      } else (now = next), (text = `So far it fits. Where does the half step take person $${next + 1}$?`);
      keep(box, () => draw(text));
    };
    const draw = (text) => {
      svg.replaceChildren();
      f.forEach((y, x) => arrow(svg, at[x], at[y], 21, { cls: "old", bend: 9 }));
      g.forEach((y, x) => arrow(svg, at[x], at[y], 21, { cls: "new", bend: -11, mid: [320, 125] }));
      at.forEach((p, x) => {
        const d = person(svg, p, 21, x + 1, x === now && !done ? "on" : "");
        d.dataset.key = x;
        press(d, `Person ${x + 1}`, () => hit(x));
      });
      says.innerHTML = inline(text);
    };
    box.append(choice([["4", "One ring of $4$"], ["5", "One of $5$"], ["3", "One of $3$"], ["44", "Two of $4$"], ["444", "Three of $4$"], ["35", "One of $3$, one of $5$"]], key, (v) => ((key = v), fresh())), fig, says, buttons([["Begin again", fresh]]));
    fresh();
  },

  colours(box) {
    const at = round(10, 320, 200, 210, 155), tell = ["first", "second", "third"];
    let i = 0, n = 2, c = Array(10).fill(0);
    const fig = el('<div class="crowd hats"></div>'), svg = picture(fig, "0 0 640 400", "Ten people with hats"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const f = X.hatCrowds[i], bad = X.clashes(f, c);
      f.forEach((y, x) => arrow(svg, at[x], at[y], 27, { cls: bad.includes(x) ? "bad" : "", mid: [320, 200] }));
      at.forEach((p, x) => {
        const g = person(svg, p, 27, "", `c${c[x]}`);
        S("text", { x: p[0], y: p[1] + 1 }, g).textContent = ["●", "▲", "■"][c[x]];
        g.dataset.key = x;
        press(g, `Person ${x + 1} with the ${tell[c[x]]} colour`, () => ((c[x] = (c[x] + 1) % n), keep(box, draw)));
      });
      says.innerHTML = inline(bad.length ? `${times(bad.length, "person points", "people point")} at somebody in their own colour.` : `Nobody points at somebody in their own colour. You needed ${new Set(c).size} colours.`);
    };
    box.append(choice([[2, "Two colours"], [3, "Three colours"]], n, (v) => ((n = v), (c = c.map((x) => x % n)), draw())), fig, says, buttons([["Another crowd", () => ((i = (i + 1) % X.hatCrowds.length), (c = Array(10).fill(0)), draw())]]));
    draw();
  },

  orders(box) {
    let o = "two", p = "tail";
    const fig = el('<div class="crowd"></div>'), svg = picture(fig, "0 0 640 300", "A crowd and its shadows"), says = line();
    const draw = () => {
      const pic = X.pictures[p], F = X.orders[o][1], bad = X.differs(F, pic), letter = (y) => "abcd"[y];
      svg.replaceChildren();
      const sides = [[pic.f, round(pic.f.length, 165, 160, 105), [165, 160], (x) => letter(pic.h[x])], [pic.g, round(pic.g.length, 490, 160, 90), [490, 160], letter]];
      for (const [f, at, mid, name] of sides) {
        f.forEach((y, x) => arrow(svg, at[x], at[y], 23, { cls: "old", bend: 9, mid }));
        f.forEach((_, x) => F(f, x) !== x && arrow(svg, at[x], at[F(f, x)], 23, { cls: "new", bend: -13, mid }));
        at.forEach((q, x) => person(svg, q, 23, name(x), f === pic.f && bad.includes(x) ? "bad" : ""));
      }
      says.innerHTML = inline(bad.length ? `It makes a difference for ${times(bad.length, "person", "people")}: whoever goes first and then looks at the shadow sees another letter than the one to which the shadow goes.` : "It makes no difference here. Everyone arrives at somebody whose shadow is where their own shadow has gone.");
    };
    box.append(el("<figcaption>The order</figcaption>"), choice(Object.entries(X.orders).map(([k, [t]]) => [k, t]), o, (v) => ((o = v), draw())), el("<figcaption>The picture</figcaption>"), choice([["tail", "First"], ["rings", "Second"], ["fold", "Third"], ["coil", "Fourth"]], p, (v) => ((p = v), draw())), fig, el("<figcaption>Left the crowd, right the one in which it has its shadows. A letter on the left names the shadow. Grey: the fingers. Coloured: where the order sends them. Whoever stays has no coloured arrow.</figcaption>"), says);
    draw();
  },
};
