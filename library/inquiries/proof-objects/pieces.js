// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, focused } from "../draw.js";
import * as X from "./math.js";

const times = (n, one, many = `${one}s`) => `$${n}$ ${n === 1 ? one : many}`;
const keep = (box, draw) => {
  const old = focused(box)?.dataset?.key;
  draw();
  if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
};
function coinGame(box, { top, goal, self }) {
  const first = () => X.range(top + 1).map((i) => (i === 1 ? 1 : 0));
  let a = first(), past = [], text;
  const c = 640 / (top + 1);
  const fig = el('<div class="coins"></div>'), svg = picture(fig, "0 0 640 190", "Squares with coins"), says = line();
  const split = el('<div class="ways"></div>'), join = el('<div class="ways"></div>');
  split.style.gridTemplateColumns = join.style.gridTemplateColumns = `repeat(${top - 1},minmax(0,1fr))`;
  const go = (b) => { past.push(a); a = b; keep(box, draw); };
  const draw = () => {
    svg.replaceChildren();
    a.forEach((n, k) => {
      S("rect", { x: k * c + 2, y: 146, width: c - 4, height: 40, class: k === goal ? "goal" : "" }, svg);
      S("text", { x: (k + 0.5) * c, y: 167 }, svg).textContent = k;
      const r = Math.min(24, c / 2 - 7), step = Math.min(2 * r + 3, (138 - 2 * r) / Math.max(n - 1, 1));
      X.range(n).forEach((i) => S("circle", { cx: (k + 0.5) * c, cy: 140 - r - i * step, r }, svg));
    });
    const row = (div, f, sign, name) => div.replaceChildren(...X.range(top - 1).map((i) => {
      const k = i + 1, b = el(`<button type="button" aria-label="${name} ${k}">${k}</button>`), to = f(a, k, self);
      b.dataset.key = sign + k;
      b.disabled = !to || to.reduce((x, y) => x + y) > 24;
      b.addEventListener("click", () => go(to));
      return b;
    }));
    row(split, X.split, "s", "Split a coin on square");
    row(join, X.join, "j", "Put together on square");
    const sum = a.reduce((x, y) => x + y), won = sum === 1 && a[goal] === 1;
    says.innerHTML = inline(won ? `**One coin, on the square $${goal}$, after ${times(past.length, "move")}.**` : `${times(sum, "coin")}, after ${times(past.length, "move")}.`);
    more.children[0].disabled = more.children[1].disabled = !past.length;
  };
  const more = buttons([["One move back", () => ((a = past.pop()), draw())], ["From the start", () => ((a = first()), (past = []), draw())]]);
  box.append(fig, el(`<figcaption>${self ? "One coin becomes three, on and beside the square" : "Split a coin on the square"}</figcaption>`), split, el(`<figcaption>${self ? "Three coins become one, on the square" : "Put its two neighbours together on the square"}</figcaption>`), join, says, more);
  draw();
}

export const pieces = {
  recipes(box) {
    let key = "a", pick, found = {};
    const form = el('<div class="ask"></div>'), says = line();
    const fresh = () => ((pick = X.statements[key].ask.map(() => null)), (found[key] ??= new Set()), draw());
    const draw = () => {
      const s = X.statements[key], n = X.number(s);
      if (pick.every((x) => x !== null)) found[key].add(pick.join());
      form.replaceChildren(...s.ask.map(([q, o], i) => {
        const d = el(`<div><h4>${inline(q)}</h4></div>`), c = choice(o.map((t, j) => [j, t]), pick[i], (v) => ((pick[i] = v), keep(box, draw)));
        [...c.children].forEach((b, j) => (b.dataset.key = `${i}.${j}`));
        d.append(c);
        return d;
      }));
      const k = found[key].size;
      says.innerHTML = inline(k === 0 ? "No proof yet." : `You have found ${times(k, "proof")}. ${k === n ? (n === 1 ? "**There is no other one.**" : "**Those are all.**") : "There are more."}`);
    };
    box.append(choice(Object.entries(X.statements).map(([k, s]) => [k, s.says]), key, (v) => ((key = v), fresh())), form, says);
    fresh();
  },

  twice(box) {
    let k = 1;
    const out = el('<p class="tower"></p>'), low = el('<p class="straight"></p>'), says = line();
    const draw = () => {
      out.textContent = Array(k).fill("twice").join(" ");
      const t = X.towers[k];
      low.innerHTML = k < 4 ? inline(`$${"f(".repeat(Number(t))}x${")".repeat(Number(t))}$`.replace(/f\(f\(f\(f\(/g, "f(f(f(f(\\allowbreak ")) : k === 4 ? inline("$f(f(f(f( \\cdots$") : "";
      says.innerHTML = inline(k < 4 ? `Do it $${t}$ times.` : k === 4 ? "Do it $65\\,536$ times. Written out, this would fill some sixty pages." : "Do it $2^{65\\,536}$ times. Nobody can write this out.");
      add.children[0].disabled = k > 4;
      add.children[1].disabled = k < 2;
    };
    const add = buttons([["One word more", () => (k++, draw())], ["One word less", () => (k--, draw())]]);
    box.append(out, el("<figcaption>Carried out on $x$ with the recipe $f$</figcaption>".replace(/\$(\w)\$/g, (_, c) => inline(`$${c}$`))), low, says, add);
    draw();
  },

  states(box) {
    const at = [[320, 250], [180, 155], [460, 155], [180, 55], [460, 55]], none = () => ({ p: Array(5).fill(false), q: Array(5).fill(false) });
    let key = "a", V = none();
    const fig = el('<div class="states"></div>'), svg = picture(fig, "0 0 640 300", "Five states of knowledge, the later ones above"), says = line();
    const draw = () => {
      svg.replaceChildren();
      for (const [a, b] of [[0, 1], [0, 2], [1, 3], [2, 4]]) S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1] }, svg);
      const f = X.formulas[key][1];
      at.forEach(([x, y], w) => {
        const yes = X.known(f, V, w);
        S("rect", { x: x - 74, y: y - 33, width: 148, height: 66, rx: 10, class: yes ? "state yes" : "state" }, svg);
        for (const [l, dx] of [["p", -34], ["q", 34]]) {
          const g = S("g", { class: V[l][w] ? "letter on" : "letter" }, svg);
          S("rect", { x: x + dx - 28, y: y - 24, width: 56, height: 48, rx: 5 }, g);
          S("text", { x: x + dx, y: y + 1 }, g).textContent = l;
          g.dataset.key = l + w;
          press(g, `${l} at state ${w + 1}, ${V[l][w] ? "known" : "not known"}`, () => ((V = X.change(V, l, w)), keep(box, draw)));
        }
      });
      const yes = X.known(f, V, 0);
      says.innerHTML = inline(yes ? "Known at the lowest state, and so everywhere." : "**Not known at the lowest state.** So this statement has no proof.");
    };
    box.append(choice(Object.entries(X.formulas).map(([k, [s]]) => [k, s]), key, (v) => ((key = v), draw())), fig, el("<figcaption>Later states are above. Where the frame is coloured, the statement is known.</figcaption>"), says, buttons([["Nothing known", () => ((V = none()), draw())]]));
    draw();
  },

  mind(box) {
    let i = 0, m = 0, seen, back;
    const row = el('<div class="list"></div>'), says = line();
    const fresh = () => ((m = 0), (seen = new Set([0])), (back = 0), draw(`The proof says: the least value stands at the place $0$. It is $${X.lists[i][0]}$.`));
    const hit = (k) => {
      const f = X.lists[i];
      if (k === m) return;
      const old = m;
      seen.add(k);
      if (f[k] < f[m]) (m = k), back++;
      draw(f[k] < f[old] ? `At the place $${k}$ there is $${f[k]}$, and this is less than $${f[old]}$. The proof takes back what it said, and says now: the place $${k}$. It has changed its mind ${back === 1 ? "once" : `$${back}$ times`}.` : `At the place $${k}$ there is $${f[k]}$. That is no objection. The proof stays with the place $${m}$.`);
    };
    const draw = (text) => {
      const old = focused(box)?.dataset?.key;
      row.replaceChildren(...X.lists[i].map((v, k) => {
        const b = el(`<button type="button" class="${k === m ? "here" : ""}" aria-label="Place ${k}"><small>${k}</small><b>${seen.has(k) ? v : "·"}</b></button>`);
        b.dataset.key = k;
        b.addEventListener("click", () => hit(k));
        return b;
      }));
      if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
      says.innerHTML = inline(text);
    };
    box.append(choice([[0, "First list"], [1, "Second list"], [2, "Third list"]], i, (v) => ((i = v), fresh())), row, says, buttons([["From the start", () => fresh()]]));
    fresh();
  },

  algebra(box) {
    const laws = {
      a: ["Two conditions", "$(p \\text{ and } q) \\to r$", "$p \\to (q \\to r)$", "c^{a \\cdot b} = (c^b)^a", (a, b, c) => c ** (a * b), (a, b, c) => (c ** b) ** a],
      b: ["Two cases", "$(p \\text{ or } q) \\to r$", "$(p \\to r) \\text{ and } (q \\to r)$", "c^{a + b} = c^a \\cdot c^b", (a, b, c) => c ** (a + b), (a, b, c) => c ** a * c ** b],
      c: ["Two results", "$p \\to (q \\text{ and } r)$", "$(p \\to q) \\text{ and } (p \\to r)$", "(b \\cdot c)^a = b^a \\cdot c^a", (a, b, c) => (b * c) ** a, (a, b, c) => b ** a * c ** a],
      d: ["A case inside", "$p \\text{ and } (q \\text{ or } r)$", "$(p \\text{ and } q) \\text{ or } (p \\text{ and } r)$", "a \\cdot (b + c) = a \\cdot b + a \\cdot c", (a, b, c) => a * (b + c), (a, b, c) => a * b + a * c],
    };
    let key = "a", n = [2, 1, 3];
    const two = el('<div class="two"></div>'), says = line(), sizes = el('<div class="sizes"></div>');
    "pqr".split("").forEach((l, i) => {
      const d = el(`<div><h4>${inline(`Proofs of $${l}$`)}</h4></div>`);
      d.append(choice([0, 1, 2, 3].map((v) => [v, `$${v}$`]), n[i], (v) => ((n[i] = v), draw())));
      sizes.append(d);
    });
    const draw = () => {
      const [, x, y, law, f, g] = laws[key];
      two.innerHTML = `<div><p>${inline(x)}</p><output>${inline(`$${f(...n)}$`)}</output></div><div><p>${inline(y)}</p><output>${inline(`$${g(...n)}$`)}</output></div>`;
      says.innerHTML = inline(`$${law}$${n.includes(0) ? ". Here $0^0 = 1$: if there is nothing to give, one recipe is enough." : ""}`);
    };
    box.append(choice(Object.entries(laws).map(([k, [s]]) => [k, s]), key, (v) => ((key = v), draw())), sizes, two, says);
    draw();
  },

  coins(box) {
    coinGame(box, { top: 8, goal: 7, self: false });
  },

  coinsthree(box) {
    coinGame(box, { top: 6, goal: 5, self: true });
  },
};
