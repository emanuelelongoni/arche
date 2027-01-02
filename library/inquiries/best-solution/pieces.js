// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group } from "../draw.js";
import * as X from "./math.js";

const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: cls }, svg).textContent = text);
const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;

export const pieces = {
  fire(box) {
    const N = 8, W = 58;
    let lit = [], late = [];
    const svg = picture(box, "0 0 472 472", "A board of 64 fields, some of them burning"), says = line();
    const cells = Array.from({ length: N * N }, (_, c) => {
      const x = 4 + W * (c % N), y = 4 + W * Math.floor(c / N), g = group(svg, { class: "bs-field" });
      S("rect", { x, y, width: W, height: W }, g);
      const t = S("text", { x: x + W / 2, y: y + 37, class: "bs-no" }, g);
      press(g, `Field ${(c % N) + 1} in row ${Math.floor(c / N) + 1}`, () => {
        late = [];
        lit = lit.includes(c) ? lit.filter((d) => d !== c) : [...lit, c];
        draw();
      });
      return [g, t];
    });
    const fire = () => new Set([...lit, ...late]);
    const draw = () => {
      const now = fire(), next = X.threatened(now, N);
      cells.forEach(([g, t], c) => {
        const when = late.indexOf(c);
        g.setAttribute("class", `press bs-field${lit.includes(c) ? " bs-field--lit" : when >= 0 ? " bs-field--burnt" : next.includes(c) ? " bs-field--next" : ""}`);
        g.setAttribute("aria-pressed", now.has(c));
        t.textContent = when >= 0 ? when + 1 : "";
      });
      says.innerHTML = inline(!lit.length ? "Nothing burns. Press some fields." : now.size === N * N ? `**The whole board burns**, with ${many(lit.length, "match", "matches")}.` : `${many(lit.length, "match", "matches")}, and ${many(now.size, "field burns", "fields burn")}. ${next.length ? `${many(next.length, "field is", "fields are")} threatened, with a gold edge.` : "The fire has come to its end."}`);
    };
    const spread = (times) => () => {
      for (let t; times-- > 0 && (t = X.threatened(fire(), N)).length; ) late.push(t[Math.floor(Math.random() * t.length)]);
      draw();
    };
    lit = [10, 19, 13, 44, 53];
    box.append(says, buttons([["One field", spread(1)], ["To the end", spread(64)], ["The same matches again", () => ((late = []), draw())], ["An empty board", () => ((lit = []), (late = []), draw())]]));
    draw();
  },

  lamps(box) {
    let on = [0], rules = X.ifthen;
    const svg = picture(box, "0 0 520 330", "Six lamps, and the smallest sets that obey the rules"), says = line(), list = el('<ul class="bs-rules"></ul>');
    word(svg, 4, 20, "You switch on", "bs-side");
    const lamp = (g, i, x, y, cls) => {
      S("circle", { cx: x, cy: y, r: 28, class: `bs-lamp ${cls}` }, g);
      word(g, x, y + 7, i + 1, `bs-no${cls ? " bs-no--light" : ""}`);
    };
    const keys = Array.from({ length: 6 }, (_, i) => {
      const g = group(svg);
      press(g, `Lamp ${i + 1}`, () => {
        on = on.includes(i) ? on.filter((j) => j !== i) : [...on, i].sort();
        draw();
      });
      return g;
    });
    const under = group(svg);
    const draw = () => {
      keys.forEach((g, i) => {
        g.replaceChildren();
        g.setAttribute("aria-pressed", on.includes(i));
        lamp(g, i, 44 + 86 * i, 62, on.includes(i) ? "bs-lamp--you" : "");
      });
      under.replaceChildren();
      const least = X.minimal(on, 6, rules);
      word(under, 4, 136, least.length === 1 ? "The smallest set that obeys" : "Two sets that obey with as little as possible", "bs-side");
      least.forEach((s, r) => Array.from({ length: 6 }, (_, i) => lamp(under, i, 44 + 86 * i, 180 + 90 * r, on.includes(i) ? "bs-lamp--you" : s.includes(i) ? "bs-lamp--must" : "")));
      list.innerHTML = rules.map(([a, b]) => `<li>${inline(`if ${a.map((i) => `$${i + 1}$`).join(" and ")}, then ${b.map((i) => `$${i + 1}$`).join(" **or** ")}`)}</li>`).join("");
      const more = least[0].length - on.length;
      says.innerHTML = inline(least.length > 1 ? "Neither of the two lies in the other. **There is no smallest set.**" : more ? `${many(more, "more lamp has", "more lamps have")} to be on. Every other set that obeys and contains yours contains these too.` : "Your lamps obey all rules as they are.");
    };
    const right = el("<div></div>");
    right.append(list, choice([["then", "Then $3$"], ["or", "Then $3$ or $4$"]], "then", (k) => ((rules = k === "or" ? X.ifor : X.ifthen), draw())), says);
    box.append(right);
    draw();
  },

  ask(box) {
    let turn = "s", s = X.start(4);
    const names = { s: (i) => i + 1, h: (i) => "ABCD"[i] };
    const svg = picture(box, "0 0 640 372", "Four students and four hospitals with their lists"), says = line();
    const layer = group(svg);
    const row = (side, i) => {
      const asks = side === turn, left = side === "s", x = left ? 4 : 336, y = 48 + 80 * i, g = group(layer, { class: "bs-row" });
      const [wants, ranks] = [X.wants, X.ranks], theirs = (left ? wants : ranks)[i], other = left ? "h" : "s";
      const has = asks ? s.at.indexOf(i) : (s.at[i] ?? -1), waits = asks && has < 0;
      S("rect", { x, y, width: 300, height: 66, rx: 6, class: `bs-box${waits ? " bs-box--waits" : ""}` }, g);
      word(g, x + 34, y + 43, names[side](i), "bs-name");
      theirs.forEach((j, k) => {
        const cx = x + 96 + 54 * k, gone = asks ? k < s.next[i] && j !== has : s.refused.some(([a, b]) => a === j && b === i);
        if (j === has) S("circle", { cx, cy: y + 33, r: 23, class: "bs-has" }, g);
        word(g, cx, y + 41, names[other](j), `bs-pref${j === has ? " bs-pref--has" : gone ? " bs-pref--gone" : ""}`);
        if (gone) S("line", { x1: cx - 15, x2: cx + 15, y1: y + 46, y2: y + 20, class: "bs-cross" }, g);
      });
      if (asks) {
        press(g, `${left ? "Student" : "Hospital"} ${names[side](i)} asks`, () => waits && step(i));
        g.setAttribute("aria-disabled", !waits);
      }
    };
    const step = (i) => {
      s = turn === "s" ? X.ask(s, i, X.wants, X.ranks) : X.ask(s, i, X.ranks, X.wants);
      draw(i);
    };
    const draw = (focus) => {
      layer.replaceChildren();
      word(layer, 4, 28, "The students", "bs-side");
      word(layer, 336, 28, "The hospitals", "bs-side");
      for (let i = 0; i < 4; i++) row("s", i), row("h", i);
      if (focus !== undefined) layer.querySelectorAll(".press")[focus]?.focus?.({ preventScroll: true });
      const me = names[turn], you = names[turn === "s" ? "h" : "s"], l = s.last;
      const told = !l ? "Nobody has a place yet." : `$\\text{${me(l.a)}}$ asks $\\text{${you(l.b)}}$. ${l.old === null ? `$\\text{${you(l.b)}}$ was free and says yes, for the time being.` : `$\\text{${you(l.b)}}$ keeps $\\text{${me(l.keeps)}}$ and sends $\\text{${me(l.keeps === l.a ? l.old : l.a)}}$ away.`}`;
      says.innerHTML = inline(`${told} ${X.free(s).length ? "Those with a gold edge may ask." : `**The plan is ready**, after ${many(s.next.reduce((a, b) => a + b), "question", "questions")}.`}`);
    };
    const again = () => ((s = X.start(4)), draw());
    box.append(says, buttons([["Begin again", again]]), choice([["s", "The students ask"], ["h", "The hospitals ask"]], "s", (k) => ((turn = k), again())));
    draw();
  },

  walk(box) {
    let step = [3, 4, 6, 5, 1, 1, 2, 6], count = 0;
    const svg = picture(box, "0 0 460 460", "Eight places, each with an arrow to the next one"), says = line();
    const at = (i, r = 160) => [230 + r * Math.sin((i * Math.PI) / 4), 230 - r * Math.cos((i * Math.PI) / 4)];
    const under = group(svg);
    const keys = step.map((_, i) => {
      const g = group(svg), [cx, cy] = at(i);
      S("circle", { cx, cy, r: 30, class: "bs-place" }, g);
      S("text", { x: cx, y: cy + 8, class: "bs-no" }, g);
      press(g, `Place ${"abcdefgh"[i]}: turn its arrow`, () => ((step[i] = (step[i] + 1) % 8), (count = 0), draw()));
      return g;
    });
    const draw = () => {
      under.replaceChildren();
      const steps = X.walk(step, count + 1), here = steps.at(-1);
      step.forEach((to, i) => {
        const [x, y] = at(i), used = steps.slice(0, -1).includes(i), cls = `bs-arrow${used ? " bs-arrow--used" : ""}`;
        if (to === i) {
          const [a, b] = at(i, 206);
          S("circle", { cx: a, cy: b, r: 17, class: cls }, under);
          return;
        }
        const [u, v] = at(to), dx = u - x, dy = v - y, d = Math.hypot(dx, dy), nx = -dy / d, ny = dx / d, bend = 22;
        const mx = (x + u) / 2 + nx * bend * 2, my = (y + v) / 2 + ny * bend * 2;
        const e = Math.hypot(u - mx, v - my), ex = u - ((u - mx) / e) * 33, ey = v - ((v - my) / e) * 33, tx = (u - mx) / e, ty = (v - my) / e;
        S("path", { d: `M${x} ${y}Q${mx} ${my} ${ex - tx * 8} ${ey - ty * 8}`, class: cls }, under);
        S("polygon", { points: [[ex, ey], [ex - tx * 15 - ty * 7, ey - ty * 15 + tx * 7], [ex - tx * 15 + ty * 7, ey - ty * 15 - tx * 7]].map((p) => p.join(",")).join(" "), class: used ? "bs-tip bs-tip--used" : "bs-tip" }, under);
      });
      keys.forEach((g, i) => {
        g.querySelector("circle").setAttribute("class", `bs-place${i === here ? " bs-place--here" : steps.includes(i) ? " bs-place--seen" : ""}`);
        const t = g.querySelector("text"), last = steps.lastIndexOf(i);
        t.setAttribute("class", `bs-no${i === here ? " bs-no--light" : ""}`);
        t.textContent = last < 0 ? "" : last;
      });
      const { tail, round, missed } = X.shape(step), done = count >= tail + round;
      says.innerHTML = inline(count === 0 ? "The counting begins at the top, with $0$." : !done ? `$${count}$ is sent to the place that is reached in $${count}$ ${count === 1 ? "step" : "steps"}.` : `$${tail}$ and $${tail + round}$ are sent to the same place. ${tail ? `A tail of ${many(tail, "place", "places")}, then a` : "A"} ring of $${round}$. ${missed ? `${many(missed, "place is", "places are")} never reached.` : "Every place is reached."}`);
    };
    box.append(says, buttons([["Count on", () => ((count = (count + 1) % 100), draw())], ["Count ten", () => ((count = Math.min(count + 10, 99)), draw())], ["From $0$ again", () => ((count = 0), draw())]]));
    draw();
  },

  clocks(box) {
    let n = 5, which = 0;
    const svg = picture(box, "0 0 624 432", "A grid of points a + bi, each with the hour to which it goes"), says = line();
    const layer = group(svg), other = buttons([["Another hour for $i$", () => (which++, draw())]]);
    const draw = () => {
      layer.replaceChildren();
      const rs = X.roots(n), r = rs[which % (rs.length || 1)];
      for (let b = 4; b >= -4; b--) for (let a = -6; a <= 6; a++) {
        const cx = 24 + 48 * (a + 6), cy = 24 + 48 * (4 - b), v = rs.length ? X.mod(a + b * r, n) : null;
        S("circle", { cx, cy, r: 21, class: v === 0 ? "bs-zero" : "bs-hour", style: v ? `fill-opacity:${(0.05 + (0.4 * v) / n).toFixed(3)}` : "" }, layer);
        if (a === 0 && b === 0) S("circle", { cx, cy, r: 22, class: "bs-origin" }, layer);
        if (v !== null) word(layer, cx, cy + 7, v, `bs-no bs-no--small${v === 0 ? " bs-no--light" : ""}`);
      }
      other.querySelector("button").disabled = rs.length < 2;
      says.innerHTML = inline(rs.length ? `$i$ goes to the hour $${r}$, for $${r}^2 = ${r * r}$ is $-1$ on this clock. ${many(rs.length, "translation", "translations")} to the clock with $${n}$ hours. The gold ring is the point $0$.` : `On the clock with $${n}$ hours no square is $-1$. There is no translation.`);
    };
    box.append(says, choice([5, 7, 10, 13, 25, 65].map((v) => [v, `$${v}$`]), n, (v) => ((n = v), (which = 0), draw())), other);
    draw();
  },

  pegs(box) {
    const full = X.holes.map((_, i) => i).filter((i) => i !== X.hole(0, 0));
    let pegs = full, before = [], from = null, view = 0, guided = 0;
    const svg = picture(box, "0 0 448 448", "The board with 33 holes"), says = line();
    const cells = X.holes.map(([x, y], i) => {
      const g = group(svg), cx = 224 + 62 * x, cy = 224 - 62 * y;
      S("circle", { cx, cy, r: 28, class: "bs-hole" }, g);
      S("circle", { cx, cy, r: 19, class: "bs-peg" }, g);
      press(g, `Hole ${x}, ${y}`, () => {
        if (pegs.includes(i)) from = from === i ? null : i;
        else if (from !== null) {
          const next = X.move(pegs, from, i);
          if (next) before.push(pegs), (pegs = next), (from = null), (guided = -1);
        }
        draw();
      });
      return g;
    });
    const dot = (c) => (c ? `<b class="bs-dot bs-dot--${c}">${c}</b>` : '<b class="bs-dot">0</b>');
    const draw = () => {
      cells.forEach((g, i) => {
        const has = pegs.includes(i);
        g.classList.toggle("bs-cell--has", has);
        g.classList.toggle("bs-cell--from", from === i);
        g.classList.toggle("bs-cell--to", from !== null && !has && !!X.move(pegs, from, i));
        g.setAttribute("aria-pressed", from === i);
        g.querySelector(".bs-hole").setAttribute("class", `bs-hole bs-hole--${X.colours(X.holes[i])[view]}`);
      });
      const [a, b] = X.watch(pegs), stuck = !X.jumps.some(([p, , q]) => X.move(pegs, p, q));
      says.innerHTML = `${inline(pegs.length === 1 ? "**One peg is left.**" : `$${pegs.length}$ pegs. ${stuck ? "No jump is possible." : from === null ? "Press a peg." : "Press the hole where it lands."}`)} The observation: <span class="bs-seen">${dot(a)} ${dot(b)}</span>`;
    };
    const again = () => ((pegs = full), (before = []), (from = null), (guided = 0), draw());
    const lead = () => {
      if (guided < 0 || guided >= X.solution.length) again();
      const [p, q] = X.solution[guided];
      before.push(pegs);
      pegs = X.move(pegs, p, q);
      from = null;
      guided++;
      draw();
    };
    box.append(says, buttons([["One move back", () => { if (before.length) (pegs = before.pop()), (from = null), (guided = guided > 0 ? guided - 1 : before.length ? -1 : 0); draw(); }], ["Begin again", again], ["A solution, move by move", lead]]), choice([[0, "Colours of the first kind"], [1, "Colours of the second kind"]], 0, (v) => ((view = v), draw())));
    draw();
  },

  homophones(box) {
    let gone = new Set(), last = null;
    const abc = el('<p class="bs-abc"></p>'), says = line(), row = el('<div class="buttons bs-pairs"></div>');
    const strike = (w) => [...w].map((c) => (gone.has(c) ? `<s>${c}</s>` : c)).join("");
    const keys = X.pairs.map((p) => {
      const b = el('<button type="button"></button>');
      b.addEventListener("click", () => {
        const [u, v] = X.says(p, gone), rest = u + v;
        last = { p, u, v };
        if (rest.length === 1) gone.add(rest);
        draw();
      });
      row.append(b);
      return b;
    });
    const draw = () => {
      abc.innerHTML = [..."abcdefghijklmnopqrstuvwxyz"].map((c) => `<span class="${gone.has(c) ? "bs-silent" : ""}">${c}</span>`).join("");
      keys.forEach((b, i) => {
        b.innerHTML = `${strike(X.pairs[i][0])} = ${strike(X.pairs[i][1])}`;
        b.setAttribute("aria-label", X.pairs[i].join(" sounds like "));
      });
      if (!last) return void (says.textContent = "All letters can still be heard. Press a pair.");
      const { p, u, v } = last, side = (w) => w || "nothing", rest = (u + v).length;
      says.innerHTML = `<i>${p[0]}</i> and <i>${p[1]}</i>: ${!rest ? "nothing new." : `what is left is <i>${side(u)}</i> = <i>${side(v)}</i>. ${rest === 1 ? `So <i>${u + v}</i> is silent. ` : "That is not enough yet. "}`}${gone.size === 26 ? "<strong>No letter can be heard any more.</strong>" : `${26 - gone.size} ${gone.size === 25 ? "letter" : "letters"} can still be heard.`}`;
    };
    box.append(abc, says, row, buttons([["All letters again", () => ((gone = new Set()), (last = null), draw())]]));
    draw();
  },
};
