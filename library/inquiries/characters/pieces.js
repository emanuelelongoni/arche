// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const label = (to, [x, y], text, cls = "tag") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const spaced = (n) => String(n).replace(/\B(?=(\d{3})+$)/g, "\\,");
const minus = (x) => String(x).replace("-", "−");
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
/** A row of four cards. `act(i, j)` is called when two places have been pressed. */
const cards = (svg, y, act) => {
  let first = null, order = [];
  const spots = [0, 1, 2, 3].map((i) => {
    const g = group(svg, { transform: `translate(${110 + 140 * i} ${y})` });
    S("rect", { x: -52, y: -72, width: 104, height: 144, rx: 10, class: "card" }, g);
    const t = label(g, [0, 17], "", "card__number");
    press(g, `Place ${i + 1}`, () => {
      const a = first;
      first = a === null ? i : null;
      if (a !== null && a !== i) act(a, i);
      show(order);
    });
    return { g, t };
  });
  const show = (row) => {
    order = row;
    spots.forEach(({ g, t }, i) => {
      t.textContent = row[i] + 1;
      g.classList.toggle("held", first === i);
      g.classList.toggle("home", row[i] === i);
      g.setAttribute("aria-label", `Place ${i + 1}, card ${row[i] + 1}`);
    });
  };
  return { show, free: () => (first = null) };
};
const change = (row, i, j) => row.map((x, k) => (k === i ? row[j] : k === j ? row[i] : x));

export const pieces = {
  deck(box) {
    let row, steps;
    const found = new Set(), svg = used(box, "0 0 640 180", "Four cards in a row");
    const says = line(), list = el('<p class="list"></p>');
    const three = cards(svg, 90, (i, j) => {
      if (steps.length === 4) begin();
      row = change(row, i, j);
      steps.push([i, j].sort().map((x) => x + 1).join("–"));
      draw();
    });
    const begin = () => {
      row = [0, 1, 2, 3];
      steps = [];
      three.free();
      draw();
    };
    const draw = () => {
      three.show(row);
      const home = row.every((x, i) => x === i), n = steps.length;
      let text = n ? `${n} of $4$ exchanges: ${steps.join(", ")}.` : "The row is in order. Press two cards.";
      if (n === 4) {
        const old = found.has(steps.join());
        if (home) found.add(steps.join());
        text += home ? (old ? " Back in order, but you had this way already." : " Back in order.") : " Not in order.";
      }
      say(says, text);
      say(list, `Ways back that you have found: $${found.size}$.`);
    };
    box.append(says, buttons([["Begin again", () => begin()]]), list);
    begin();
  },

  kinds(box) {
    let n = 0, ways = [1n, 0n, 0n, 0n, 0n];
    const at = [[95, 95], [235, 235], [405, 95], [405, 375], [545, 235]], svg = used(box, "0 0 690 470", "The five kinds of orders, and how the exchanges lead from one to another"), says = line();
    for (let i = 0; i < 5; i++)
      for (let j = i + 1; j < 5; j++)
        if (X.steps[i][j]) {
          const [a, b] = [at[i], at[j]], l = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / l, (b[1] - a[1]) / l];
          S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "road" }, svg);
          for (const [p, s, k] of [[a, 1, X.steps[i][j]], [b, -1, X.steps[j][i]]]) label(svg, [p[0] + s * u[0] * 76 - u[1] * 15, p[1] + s * u[1] * 76 + u[0] * 15 + 7], k, "tag tag--road");
        }
    const spots = at.map(([x, y], i) => {
      S("circle", { cx: x, cy: y, r: 56, class: "node" }, svg);
      label(svg, [x + (i === 4 ? 38 : i === 1 ? -14 : 0), y + (i % 2 || i === 4 ? 84 : -66)], X.kinds[i], "tag tag--name");
      return label(svg, [x, y + 8], "", "tag tag--count");
    });
    const draw = () => {
      spots.forEach((t, i) => {
        t.textContent = String(ways[i]).replace(/\B(?=(\d{3})+$)/g, " ");
        t.classList.toggle("none", ways[i] === 0n);
      });
      say(says, n ? `After $${n}$ ${n === 1 ? "exchange" : "exchanges"} $${spaced(ways[0])}$ of $${spaced(6n ** BigInt(n))}$ ways lead back.` : "No exchange yet. The row is in order.");
    };
    box.append(says, buttons([["One more exchange", () => n < 9 && (n++, (ways = X.oneMore(ways)), draw())], ["Begin again", () => ((n = 0), (ways = [1n, 0n, 0n, 0n, 0n]), draw())]]));
    draw();
  },

  diagonal(box) {
    let row = [0, 1, 2, 3], fresh = false;
    const svg = used(box, "0 0 640 180", "Four cards in a row"), says = line(), grid = el('<div class="matrix"></div>');
    const four = cards(svg, 90, (i, j) => ((row = change(row, i, j)), draw()));
    const draw = () => {
      four.show(row);
      const p = X.undo(row), m = fresh ? X.turned(p) : X.matrix(p), stay = X.inPlace(p);
      grid.replaceChildren(...m.flatMap((r, i) => r.map((x, j) => el(`<span class="${i === j ? "on" : ""}${x ? "" : " zero"}${fresh && i > 0 && j > 0 ? " block" : ""}${fresh && !i && !j ? " block" : ""}">${minus(x + 0 || 0)}</span>`))));
      const d = m.map((r, i) => r[i] || 0);
      say(says, `${stay === 1 ? "One card is" : `${["No", "", "Two", "", "Four"][stay]} cards are`} in place. The diagonal has the sum $${d.map((x, i) => (i ? (x < 0 ? `- ${-x}` : `+ ${x}`) : x)).join(" ")} = ${X.trace(m) || 0}$.`);
    };
    box.append(says, choice([[false, "Old axes"], [true, "New axes"]], false, (v) => ((fresh = v), draw())), grid, buttons([["Back in order", () => (four.free(), (row = [0, 1, 2, 3]), draw())]]));
    draw();
  },

  cube(box) {
    let x = [1, 0, 0, 0, 0, 0], n = 0;
    // the net: 0 top, 1 bottom, 2 left, 3 right, 4 front, 5 back
    const at = [[1, 0], [1, 2], [0, 1], [2, 1], [1, 1], [3, 1]], sort = [0, 0, 1, 1, 2, 2], svg = used(box, "0 0 640 420", "A die, unfolded, with a number on each face"), says = line();
    const spots = at.map(([c, r], i) => {
      const g = group(svg, { transform: `translate(${60 + 132 * c} ${10 + 134 * r})` });
      S("rect", { x: 0, y: 0, width: 126, height: 126, rx: 6, class: "face" }, g);
      S("rect", { x: 10, y: 10, width: 106, height: 106, rx: 4, class: `frame frame--${sort[i]}` }, g);
      press(g, `Face ${i + 1}`, () => ((x = x.map((y, j) => y + (i === j))), (n = 0), draw()));
      return { g, t: label(g, [63, 73], "", "tag tag--face") };
    });
    const draw = () => {
      const top = Math.max(1e-9, ...x.map((y) => Math.abs(y)));
      spots.forEach(({ g, t }, i) => {
        t.textContent = minus(+x[i].toFixed(3) || 0);
        g.style.setProperty("--much", `${Math.round((60 * Math.abs(x[i])) / top)}%`);
        g.classList.toggle("less", x[i] < 0);
      });
      say(says, X.dieSays(x, n));
    };
    const set = (l) => ((x = l), (n = 0), draw());
    box.append(says, buttons([["Let the rule work", () => ((x = X.blur(x)), n++, draw())], ["All zero", () => set([0, 0, 0, 0, 0, 0])]]), buttons([["$1$ and $-1$ opposite", () => set([1, -1, 0, 0, 0, 0])], ["$1, 1$ and $-1, -1$", () => set([1, 1, -1, -1, 0, 0])]]));
    draw();
  },

  table(box) {
    const mine = [0, 0, 0, 0, 0], known = [0, 1, 3, 4], says = line(), grid = el('<div class="sheet"></div>');
    const cell = (t, cls = "") => el(`<span class="${cls}">${inline(t)}</span>`);
    grid.append(cell(""), ...["$1$", "exch.", "double", "three", "four"].map((t) => cell(t, "head")), cell("sum", "head"), cell("moves", "head"), ...X.sizes.map((n) => cell(`$${n}$`, "head")), cell(""));
    const sums = known.map((r) => {
      const s = cell("");
      grid.append(cell(["I", "II", "", "IV", "V"][r], "head"), ...X.rows[r].map((v) => cell(`$${v}$`)), s);
      return s;
    });
    const own = cell(""), spots = mine.map(() => cell("", "mine"));
    grid.append(cell("yours", "head"), ...spots, own);
    const step = (d) => mine.map((_, i) => {
      const b = el(`<button type="button" aria-label="Column ${i + 1}, ${d > 0 ? "one more" : "one less"}">${d > 0 ? "+" : "−"}</button>`);
      b.addEventListener("click", () => Math.abs(mine[i] + d) <= 3 && ((mine[i] += d), draw()));
      return b;
    });
    grid.append(cell(""), ...step(1), cell(""), cell(""), ...step(-1), cell(""));
    const draw = () => {
      spots.forEach((s, i) => (s.innerHTML = inline(`$${mine[i]}$`)));
      const got = known.map((r) => X.pair(X.rows[r], mine)), self = X.pair(mine, mine);
      sums.forEach((s, i) => ((s.innerHTML = inline(`$${got[i]}$`)), s.classList.toggle("good", got[i] === 0 && self > 0)));
      own.innerHTML = inline(`$${self}$`);
      own.classList.toggle("good", self === 24);
      const right = got.filter((x) => x === 0).length;
      say(says, !self ? "Your row is empty. Change it with $+$ and $-$." : right === 4 && self === 24 ? (mine[0] > 0 ? "Perpendicular to all four, and with itself the sum is $24$. This is the last row." : "Perpendicular to all four, and with itself the sum is $24$. But the first number is a dimension, so it cannot be negative.") : `Perpendicular to $${right}$ of the four rows. With itself the sum is $${self}$, and it should be $24$.`);
    };
    box.append(says, grid, caption("On the right stands the sum over all $24$ moves of the product of your row with this one, and below that with itself."));
    draw();
  },

  split(box) {
    let what = 0, taken;
    const says = line(), rest = el('<div class="rest"></div>'), had = el('<p class="list"></p>');
    const take = (r, d) => {
      if (taken[r] + d < 0) return say(says, `You have not taken row ${X.names[r]}, so there is nothing to put back.`);
      taken[r] += d;
      draw();
    };
    const draw = () => {
      const left = X.seen[what][1].map((x, k) => x - X.rows.reduce((s, r, i) => s + taken[i] * r[k], 0));
      rest.replaceChildren(...["$1$", "exch.", "double", "three", "four"].map((t) => el(`<span class="head">${inline(t)}</span>`)), ...left.map((x) => el(`<b>${inline(`$${x}$`)}</b>`)));
      say(had, taken.some(Boolean) ? `Taken: ${taken.map((n, i) => (n ? `${n > 1 ? `$${n}\\times$ ` : ""}${X.names[i]}` : "")).filter(Boolean).join(", ")}.` : "Nothing taken yet.");
      say(says, left.every((x) => x === 0) ? `Nothing is left. The list has been divided into $${taken.reduce((a, b) => a + b)}$ simple parts.` : left[0] < 0 ? "The dimension is negative. You have taken too much." : left[0] === 0 ? "The dimension is $0$, but the list is not empty. Something wrong has been taken." : `A space of dimension $${left[0]}$ is left.`);
    };
    const begin = () => ((taken = [0, 0, 0, 0, 0]), draw());
    box.append(choice(X.seen.map(([t], i) => [i, t]), 0, (v) => ((what = v), begin())), rest, says, el('<p class="lead">Take away a row</p>'), buttons(X.names.map((t, r) => [t, () => take(r, 1)])), el('<p class="lead">Put a row back</p>'), buttons(X.names.map((t, r) => [t, () => take(r, -1)])), had);
    begin();
  },

  ways(box) {
    let k = 1, n = 4;
    const says = line(), sheet = el('<div class="powers"></div>');
    const draw = () => {
      sheet.replaceChildren(
        ...["row", "weight", "number", "power"].map((t) => el(`<span class="head">${t}</span>`)),
        ...X.rows.flatMap((r, i) => {
          const c = X.number(i, k);
          return [X.names[i], `$${r[0] ** 2}$`, `$${c}$`, `$${spaced(BigInt(c) ** BigInt(n))}$`].map((t) => el(`<span>${inline(t)}</span>`));
        }),
      );
      const back = X.waysBack(k, n), every = BigInt(X.sizes[k]) ** BigInt(n);
      say(says, `$${spaced(back)}$ of $${spaced(every)}$ ways lead back. Their share is $${(Number(back) / Number(every)).toFixed(4)}$.`);
    };
    box.append(choice([[1, "one exchange"], [2, "two exchanges"], [3, "circle of three"], [4, "circle of four"]], 1, (v) => ((k = v), draw())), slider("Steps", 0, 12, 1, n, (v) => ((n = v), draw())), says, sheet);
    draw();
  },

  methane(box) {
    let stiff = 5, between = 1.3, heavy = 0, which = 0, turn = 0, swing = 0.8, list;
    const svg = used(box, "0 0 640 440", "A molecule of methane"), scale = used(box, "0 0 640 130", "The pitches on a line"), says = line();
    const see = ([x, y, z]) => {
      const c = Math.cos(0.42), s = Math.sin(0.42), a = Math.cos(-0.3), b = Math.sin(-0.3);
      // the hydrogen (1,1,1) upwards
      const u = (x + y + z) / Math.sqrt(3), v = (x - y) / Math.sqrt(2), w = (x + y - 2 * z) / Math.sqrt(6);
      const p = c * v + s * w, q = -s * v + c * w;
      return [320 + 108 * p, 262 - 108 * (a * u - b * q), a * q + b * u];
    };
    const draw = () => {
      svg.replaceChildren();
      const m = list[which].motions[turn], at = X.atoms.map((v, a) => see(v.map((x, i) => x + 0.42 * swing * m[a][i]))), still = X.atoms.map(see);
      for (let a = 0; a < 5; a++) for (let b = a + 1; b < 5; b++) S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: a ? "spring" : "bond" }, svg);
      for (const a of [0, 1, 2, 3, 4].sort((i, j) => at[i][2] - at[j][2])) {
        S("circle", { cx: still[a][0], cy: still[a][1], r: a ? 7 : 9, class: "rest-place" }, svg);
        S("circle", { cx: at[a][0], cy: at[a][1], r: a ? (a <= heavy ? 25 : 18) : 34, class: a ? (a <= heavy ? "atom atom--heavy" : "atom") : "atom atom--carbon" }, svg);
        label(svg, [at[a][0], at[a][1] + 7], a ? (a <= heavy ? "D" : "H") : "C", `tag${a && a > heavy ? "" : " tag--on"}`);
      }
      scale.replaceChildren();
      S("line", { x1: 20, y1: 70, x2: 620, y2: 70, class: "road" }, scale);
      const top = 4.8, x = list.map((l) => 24 + (590 * l.pitch) / top);
      let up = -99, down = -99;
      list.forEach((l, i) => {
        const g = group(scale), high = x[i] - up >= x[i] - down;
        if (high) up = x[i];
        else down = x[i];
        S("rect", { x: x[i] - 14, y: high ? 8 : 70, width: 28, height: 62, class: "far" }, g);
        S("line", { x1: x[i], y1: 70, x2: x[i], y2: high ? 38 : 102, class: "pitch" }, g);
        label(g, [x[i], high ? 28 : 124], l.motions.length, "tag");
        press(g, `Pitch ${i + 1}, ${l.motions.length} motions`, () => ((turn = i === which ? (turn + 1) % l.motions.length : 0), (which = i), draw()));
        g.classList.toggle("on", i === which);
      });
      const l = list[which], c = l.motions.length;
      say(says, `$${list.length}$ pitches. ${c > 1 ? `The one that you see has $${c}$ independent motions, and this is number $${turn + 1}$. Press it again for the next.` : "The one that you see has a single motion."}`);
    };
    const work = () => {
      list = X.pitches(stiff, between, heavy);
      which = Math.min(which, list.length - 1);
      turn = Math.min(turn, list[which].motions.length - 1);
      draw();
    };
    box.append(says, slider("Swing", -1, 1, 0.05, swing, (v) => ((swing = v), draw())), slider("Springs to C", 2, 10, 0.5, stiff, (v) => ((stiff = v), work())), slider("Springs H to H", 0.2, 3, 0.1, between, (v) => ((between = v), work())), choice([[0, "no heavy atom"], [1, "one"], [2, "two"]], 0, (v) => ((heavy = v), work())));
    work();
  },

  squares(box) {
    let k = null;
    const both = ["square", "quaternions"], pressed = new Set(), says = line(), svg = used(box, "0 0 640 500", "Two groups, their kinds, and where the squares lie");
    const X0 = (i) => 72 + 124 * i, parts = both.map((name, n) => {
      const y = 40 + 250 * n, g = X.eight[name];
      label(svg, [12, y - 12], `Moves of ${g.title}`.replace("Moves of the quaternions", "The eight quaternions"), "tag tag--left");
      const top = g.names.map((t, i) => {
        const b = group(svg);
        S("rect", { x: X0(i) - 58, y, width: 116, height: 62, rx: 6, class: "case" }, b);
        t.split(" ").reduce((l, w) => (l.length && (l.at(-1) + w).length < 8 ? [...l.slice(0, -1), `${l.at(-1)} ${w}`] : [...l, w]), []).forEach((w, j, l) => label(b, [X0(i), y + 38 + 22 * (j - (l.length - 1) / 2)], w, "tag"));
        press(b, `${g.title}: ${t}`, () => ((k = i), pressed.add(i), draw()));
        return b;
      });
      X.lastRow.forEach((v, i) => {
        S("rect", { x: X0(i) - 58, y: y + 140, width: 116, height: 48, rx: 6, class: "low" }, svg);
        label(svg, [X0(i), y + 172], minus(v), "tag");
      });
      return { y, g, top, over: group(svg) };
    });
    const draw = () => {
      parts.forEach(({ y, g, top, over }) => {
        over.replaceChildren();
        top.forEach((b, i) => b.classList.toggle("on", i === k));
        g.back.forEach((to, i) => pressed.has(i) && S("path", { d: `M${X0(i)},${y + 64}L${X0(to) + 6 * (i - to)},${y + 137}`, class: `arrow${i === k ? " arrow--on" : ""}` }, over));
      });
      if (k === null) return say(says, "The lower boxes hold the entries of the last row. Press a kind.");
      const [a, b] = parts.map(({ g }) => X.lastRow[g.back[k]]);
      say(says, `$${X.eightSizes[k]}$ ${k < 2 ? "member" : "members"} in this column. The squares have the entry $${a}$ in the first group and $${b}$ in the second.${pressed.size === 5 ? " You have all five columns now." : ""}`);
    };
    box.append(says);
    draw();
  },
};
