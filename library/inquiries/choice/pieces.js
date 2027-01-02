// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group } from "../draw.js";
import * as X from "./math.js";

const names = "ABCDEF";
const list = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a.at(-1)}`);
/** An arrow head at (x, y) that points along the angle t. */
const head = (parent, x, y, t, r, cls) => S("polygon", { points: [0, 2.6, -2.6].map((d) => `${x + r * Math.cos(t + d)},${y + r * Math.sin(t + d)}`).join(" "), class: cls }, parent);

export const pieces = {
  votes(box) {
    let n = 4, T = X.vote(4, (i, j) => [[0, 1], [1, 2], [0, 3], [2, 3]].some(([a, b]) => a === i && b === j)), ask = false;
    const fig = el('<div class="votes"></div>'), svg = picture(fig, "-190 -172 380 344", "The things and the decisions between them"), says = line();
    const at = (i) => { const t = -Math.PI / 2 + (2 * Math.PI * i) / n; return [130 * Math.cos(t), 130 * Math.sin(t)]; };
    const draw = (focus) => {
      svg.replaceChildren();
      // Long lines first, so that a press where two lines cross goes to the shorter one.
      const lines = T.flatMap((_, i) => T.slice(i + 1).map((_, k) => [i, i + 1 + k])), far = ([i, j]) => Math.min(j - i, n - j + i);
      for (const [i, j] of lines.sort((a, b) => far(b) - far(a))) {
        const [w, l] = T[i][j] ? [i, j] : [j, i], [x, y] = at(w), [u, v] = at(l), t = Math.atan2(v - y, u - x);
        const g = group(svg, {}), a = [x + 25 * Math.cos(t), y + 25 * Math.sin(t)], b = [u - 34 * Math.cos(t), v - 34 * Math.sin(t)];
        S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "edge" }, g);
        head(g, b[0], b[1], t, 9, "head");
        S("line", { x1: x + (u - x) * 0.24, y1: y + (v - y) * 0.24, x2: x + (u - x) * 0.76, y2: y + (v - y) * 0.76, class: "far" }, g);
        press(g, `${names[w]} is taken before ${names[l]}. Turn round`, () => ((T[i][j] = !T[i][j]), (T[j][i] = !T[j][i]), draw(`${i}${j}`)));
        g.dataset.at = `${i}${j}`;
      }
      const v = X.score(T), all = X.symmetries(T), stay = X.still(T);
      const p = all.reduce((a, b) => (b.filter((x, i) => x !== i).length > a.filter((x, i) => x !== i).length ? b : a));
      if (ask) {
        p.forEach((to, i) => {
          if (to === i) return;
          let first = i;
          for (let k = to; k !== i; k = p[k]) first = Math.min(first, k);
          // Each round has its own circle, so that they do not cover each other.
          const R = first === p.findIndex((k, q) => k !== q) ? 153 : 165;
          const f = (k) => { const t = -Math.PI / 2 + (2 * Math.PI * k) / n; return [R * Math.cos(t), R * Math.sin(t), t]; };
          const [x, y, s] = f(i), [u, w, e] = f(to), turn = (((e - s) % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI), m = s + turn / 2;
          const a = 0.16, A = [R * Math.cos(s + a), R * Math.sin(s + a)], B = [R * Math.cos(e - a), R * Math.sin(e - a)];
          S("path", { d: `M${A[0]},${A[1]} A${R},${R} 0 ${turn - 2 * a > Math.PI ? 1 : 0} 1 ${B[0]},${B[1]}`, class: "move" }, svg);
          head(svg, B[0], B[1], e - a + Math.PI / 2, 8, "mhead");
        });
      }
      for (let i = 0; i < n; i++) {
        const [x, y] = at(i);
        S("circle", { cx: x, cy: y, r: 24, class: `thing${ask && stay.includes(i) && all.length > 1 ? " won" : ""}` }, svg);
        S("text", { x, y: y + 1 }, svg).textContent = `${names[i]} ${v[i]}`;
      }
      const round = p.map((to, i) => [i, to]).filter(([i, to]) => i !== to).map(([i, to]) => `${names[i]} to ${names[to]}`);
      says.textContent = !ask
        ? `Votes: ${list(v.map((x, i) => `${names[i]} has ${x}`))}.`
        : all.length === 1
          ? "Whatever one exchanges, some decision becomes wrong. No two things are alike here."
          : `Move ${list(round)}. All decisions remain right. ${stay.length ? `${list(stay.map((i) => names[i]))} ${stay.length > 1 ? "stay" : "stays"} in place.` : "Nobody stays in place."}`;
      askB.firstChild.setAttribute("aria-pressed", ask);
      if (focus) svg.querySelector(`[data-at="${focus}"]`)?.focus();
    };
    const askB = buttons([["Can one exchange things so that all decisions remain right?", () => ((ask = !ask), draw())]]);
    const size = choice([3, 4, 5, 6].map((k) => [k, `${k} things`]), 4, (k) => ((n = k), (T = X.table(k)), draw()));
    box.append(size, fig, says, askB, buttons([["Toss the coins again", () => ((T = X.vote(n, () => Math.random() < 0.5)), draw())]]));
    draw();
  },

  cube(box) {
    let on = [1, 0, 0, 0, 1, 0, 0, 1];
    const fig = el('<div class="cube"></div>'), svg = picture(fig, "-30 -30 420 390", "The eight positions of three switches"), says = line();
    const at = (p) => [40 + (p & 1 ? 190 : 0) + (p & 4 ? 110 : 0), 290 - (p & 2 ? 190 : 0) - (p & 4 ? 70 : 0)];
    const sides = X.edges(3).map(([a, b]) => { const [x1, y1] = at(a), [x2, y2] = at(b); return S("line", { x1, y1, x2, y2 }, svg); });
    const corners = on.map((_, p) => {
      const g = group(svg, {}), [cx, cy] = at(p);
      S("circle", { cx, cy, r: 28, class: "bulb" }, g);
      S("text", { x: cx, y: cy + 1 }, g).textContent = [1, 2, 4].map((k) => (p & k ? "↑" : "↓")).join("");
      press(g, "", () => ((on[p] = 1 - on[p]), draw()));
      return g;
    });
    const draw = () => {
      const bad = X.wrong(on);
      X.edges(3).forEach(([a, b], i) => sides[i].setAttribute("class", `edge${on[a] === on[b] ? " bad" : ""}`));
      corners.forEach((g, p) => {
        g.setAttribute("class", `press ${on[p] ? "on" : "off"}`);
        g.setAttribute("aria-label", `Switches ${[1, 2, 4].map((k) => (p & k ? "up" : "down")).join(", ")}: the lamp is ${on[p] ? "on" : "off"}`);
      });
      const up = (p) => [1, 2, 4].filter((k) => p & k).length % 2, same = on.every((v, p) => v === up(p)), other = on.every((v, p) => v === 1 - up(p));
      says.textContent = bad.length
        ? `On ${bad.length} of the 12 edges a switch is moved and the lamp does not change.`
        : `Every switch changes the lamp, in every position. ${same ? "With all switches down it is off." : other ? "With all switches down it is on." : ""} Can you wire it in another way?`;
    };
    box.append(fig, says, buttons([["Change the lamp everywhere", () => ((on = on.map((v) => 1 - v)), draw())]]));
    draw();
  },

  boards(box) {
    const most = 16;
    let plan = "counter", rows, mine, turn;
    const says = line(), names2 = ["The first board", "The second board"];
    const parts = names2.map((t) => {
      const b = el(`<div class="board"><h3>${t} <span></span></h3><div class="switches"></div></div>`);
      const cells = Array.from({ length: most }, () => b.lastChild.appendChild(el("<i></i>")));
      return { b, cells };
    });
    const add = (k, block, me) => block.forEach((x) => (rows[k].push(x), mine[k].push(me)));
    const start = () => {
      rows = [[], []];
      mine = [[], []];
      turn = 0;
      for (const k of [0, 1]) add(k, X.plans[plan](rows[k]), false);
      draw();
    };
    /** What the other board has further on, beyond the end of this one. */
    const ahead = (first) => {
      const me = rows[turn], other = rows[1 - turn];
      return first === undefined ? other.slice(me.length) : [first, ...other.slice(me.length + 1)];
    };
    const move = (block) => {
      if (!block.length) return;
      add(turn, block, true);
      add(turn, X.plans[plan](rows[turn]), false);
      turn = 1 - turn;
      draw();
    };
    const acts = buttons([
      ["One switch up", () => move([1])],
      ["One switch down", () => move([0])],
      ["Copy what the other board has further on", () => move(ahead())],
      ["The same, but with the first switch the other way", () => move(ahead(1 - rows[1 - turn][rows[turn].length]))],
    ]);
    const draw = () => {
      const d = X.differ(rows[0], rows[1]), full = rows.some((r) => r.length >= most), more = rows[1 - turn].length > rows[turn].length;
      parts.forEach(({ b, cells }, k) => {
        b.classList.toggle("now", k === turn && !full);
        b.querySelector("span").textContent = k === turn && !full ? "It is your move." : "";
        cells.forEach((c, i) => {
          const v = rows[k][i];
          c.className = v === undefined ? "" : `set${v ? " up" : ""}${mine[k][i] ? " mine" : ""}${d.includes(i) ? " differ" : ""}`;
          c.title = v === undefined ? "" : v ? "up" : "down";
        });
      });
      [...acts.children].forEach((b, i) => (b.disabled = full || (i > 1 && !more)));
      const same = Math.min(rows[0].length, rows[1].length);
      const how = !d.length ? `As far as both boards have come, ${same} ${same === 1 ? "switch" : "switches"}, they agree.` : d.length === 1 ? `As far as both boards have come they differ at exactly one switch, the one with the number ${d[0] + 1}.` : `They differ at ${d.length} switches.`;
      says.textContent = how + (full ? (d.length === 1 ? " Go on in this way for ever, and the lamp is on at the end of one of them and off at the end of the other." : " The row is full here. Try again.") : "");
    };
    box.append(
      el("<figcaption>Dark: the plan. Coloured: you. Each board shows the first 16 switches.</figcaption>"),
      choice([["counter", "One plan"], ["mirror", "Another"], ["steady", "A third"]], plan, (v) => ((plan = v), start())),
      ...parts.map((p) => p.b),
      acts,
      says,
      buttons([["Begin again", start]]),
    );
    start();
  },

  names(box) {
    const order = [0, 1, 2, 4, 3, 5, 6, 7], call = [2, 1, 3, 1, 3, 2, 1, 2];
    let show = false;
    const grid = el('<div class="names"></div>'), says = line();
    const part = (p) => (p ? `\\{${[1, 2, 3].filter((k) => p & (1 << (k - 1))).join(", ")}\\}` : "\\varnothing");
    const cells = order.map((p) => {
      const b = el(`<button type="button">${inline(`$${part(p)}$`)}<span class="word">is called</span><b></b></button>`);
      b.addEventListener("click", () => ((call[p] = (call[p] % 3) + 1), draw()));
      grid.append(b);
      return b;
    });
    const draw = () => {
      const c = X.climb((p) => call[p]);
      cells.forEach((b, i) => {
        const p = order[i];
        b.querySelector("b").textContent = call[p];
        b.className = !show ? "" : p === c.small || p === c.large ? "hit" : c.parts.includes(p) ? "path" : "";
      });
      says.innerHTML = inline(
        show
          ? `Both $${part(c.small)}$ and $${part(c.large)}$ are called $${c.x}$, and the number $${c.x}$ is only in the larger one.`
          : "Press a part to give it another name. Then look for two parts with the same name, one inside the other.",
      );
      ask.firstChild.setAttribute("aria-pressed", show);
    };
    const ask = buttons([["Show the two parts", () => ((show = !show), draw())]]);
    box.append(grid, ask, says);
    draw();
  },

  forecast(box) {
    const m = 12, all = X.histories(m);
    let past = [], errors = [];
    const grid = el('<div class="past"></div>'), says = line();
    const row = (label, tag = "i") => {
      grid.append(el(`<span>${label}</span>`));
      return Array.from({ length: m }, () => grid.appendChild(el(`<${tag}></${tag}>`)));
    };
    const truth = row("The lamp"), belief = row("Believed"), marks = row("Errors", "em");
    const go = (x) => {
      if (past.length === m) return;
      const h = all[X.believe(all, past)];
      if (h[past.length] !== x) errors.push(past.length);
      past.push(x);
      draw();
    };
    const acts = buttons([["The lamp is on", () => go(1)], ["The lamp is off", () => go(0)]]);
    const draw = () => {
      const k = X.believe(all, past), h = all[k], t = past.length, end = t === m;
      truth.forEach((c, i) => (c.className = i < t ? (past[i] ? "on" : "dark") : i === t ? "now" : ""));
      belief.forEach((c, i) => (c.className = `${h[i] ? "on" : "dark"}${i >= t ? " guess" : ""}`));
      marks.forEach((c, i) => (c.textContent = errors.includes(i) ? "×" : ""));
      [...acts.children].forEach((b) => (b.disabled = end));
      const wrong = `${errors.length} ${errors.length === 1 ? "error" : "errors"}`;
      says.textContent = end ? `The end, with ${wrong} at 12 moments. Your history has the number ${k + 1} on the list.` : `The forecaster believes in the history number ${k + 1} and says: now the lamp is ${h[t] ? "on" : "off"}. Until now ${wrong}.`;
    };
    box.append(grid, says, acts, buttons([["Begin again", () => ((past = []), (errors = []), draw())]]));
    draw();
  },

  railway(box) {
    const sizes = [2, 3, 2], all = X.railway(sizes), shut = new Set();
    const at = { c: [330, 40], 0: [90, 330], 1: [330, 330], 2: [570, 330], "0.0": [45, 190], "0.1": [145, 190], "1.0": [245, 190], "1.1": [334, 190], "1.2": [415, 190], "2.0": [515, 190], "2.1": [615, 190] };
    const fig = el('<div class="railway"></div>'), svg = picture(fig, "0 0 660 372", "The capital, seven stations and three towns"), says = line();
    const tracks = all.map((l, i) => {
      const g = group(svg, {}), [[x1, y1], [x2, y2]] = l.map((p) => at[p]);
      S("line", { x1, y1, x2, y2, class: "line" }, g);
      S("line", { x1: x1 + (x2 - x1) * 0.25, y1: y1 + (y2 - y1) * 0.25, x2: x1 + (x2 - x1) * 0.72, y2: y1 + (y2 - y1) * 0.72, class: "far" }, g);
      press(g, "", () => (shut.has(i) ? shut.delete(i) : shut.add(i), draw()));
      return g;
    });
    const dots = Object.entries(at).map(([p, [cx, cy]]) => {
      const big = !p.includes("."), c = S("circle", { cx, cy, r: big ? 27 : 13 }, svg);
      if (big) S("text", { x: cx, y: cy + 1 }, svg).textContent = p === "c" ? "C" : +p + 1;
      return [p, c];
    });
    const name = (p) => (p === "c" ? "the capital" : p.includes(".") ? `a station of town ${+p[0] + 1}` : `town ${+p + 1}`);
    const draw = () => {
      const open = all.filter((_, i) => !shut.has(i)), trips = X.onTrips(open), got = X.reach("c", open), done = !trips.length && got.size === dots.length;
      const taken = done ? X.chosen(open, sizes.length).flat() : [];
      tracks.forEach((g, i) => {
        g.setAttribute("class", `press${shut.has(i) ? " closed" : trips.includes(all[i]) ? " trip" : ""}`);
        g.setAttribute("aria-label", `The line from ${name(all[i][0])} to ${name(all[i][1])} is ${shut.has(i) ? "closed" : "open"}`);
      });
      for (const [p, c] of dots) c.setAttribute("class", `place${got.has(p) ? "" : " lost"}${taken.includes(p) ? " taken" : ""}`);
      const lost = dots.length - got.size;
      says.textContent = done
        ? "Every place can be reached, and there is no round trip. Look at the coloured stations."
        : lost
          ? `${lost} ${lost === 1 ? "place" : "places"} can no longer be reached from the capital.${trips.length ? " And there is still a round trip, on the coloured lines." : ""}`
          : "Every place can be reached, but there are round trips, on the coloured lines.";
    };
    box.append(el("<figcaption>Above the capital, below the towns 1, 2 and 3, between them their stations.</figcaption>"), fig, says, buttons([["Open all lines", () => (shut.clear(), draw())]]));
    draw();
  },

  arrows(box) {
    let row = [1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1], flip = false, show = false;
    const n = row.length, isA = (i) => i % 2 === (flip ? 1 : 0), w = 60;
    const fig = el('<div class="arrows"></div>'), svg = picture(fig, `0 0 ${n * w + 40} 210`, "Twelve people of an endless row, as arrows"), says = line();
    const draw = (focus) => {
      svg.replaceChildren();
      const r = X.decide(row, isA), x = (i) => 20 + (i + 0.5) * w;
      if (show) for (const [a, b] of r.pairs) S("path", { d: `M${x(a)},92 v${-14 - 9 * ((b - a - 1) / 2)} H${x(b)} V92`, class: "couple" }, svg);
      if (show) for (const i of r.rest) S("rect", { x: x(i) - 28, y: 98, width: 56, height: 46, rx: 5, class: "rest" }, svg);
      row.forEach((a, i) => {
        const g = group(svg, { "data-at": i });
        S("rect", { x: x(i) - 25, y: 100, width: 50, height: 42, class: "pad" }, g);
        S("line", { x1: x(i) - a * 17, y1: 121, x2: x(i) + a * 9, y2: 121, class: "who" }, g);
        head(g, x(i) + a * 11, 121, a > 0 ? 0 : Math.PI, 11, "tip");
        press(g, `Person ${i + 1}, of ${isA(i) ? "A" : "B"}, points to the ${a > 0 ? "right" : "left"}. Turn round`, () => ((row[i] = -a), draw(i)));
        if (!isA(i)) g.classList.add("b");
        S("text", { x: x(i), y: 166 }, svg).textContent = isA(i) ? "A" : "B";
      });
      if (show && r.way) {
        const [from, to] = r.way > 0 ? [x(0) - 10, x(n - 1) + 10] : [x(n - 1) + 10, x(0) - 10];
        S("line", { x1: from, y1: 190, x2: to, y2: 190, class: "to" }, svg);
        head(svg, to, 190, r.way > 0 ? 0 : Math.PI, 13, "toHead");
      }
      ask.firstChild.setAttribute("aria-pressed", show);
      says.textContent = !show
        ? "Who goes with whom? You can turn people round, or look from behind."
        : r.how === "couples"
          ? "Everybody has found a partner, always one of A and one of B."
          : r.how === "same"
            ? `${r.rest.length === 1 ? "One person remains and shows" : `${r.rest.length} people remain, and all of them point in the same direction. They show`} the way: everybody of A goes to the next one along the line below.`
            : `${r.rest.length} people remain, and they turn their backs on each other between ${isA(r.gap[0]) ? "an A" : "a B"} and ${isA(r.gap[1]) ? "an A" : "a B"}. The way leads from the A to the B, along the line below.`;
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`)?.focus();
    };
    const ask = buttons([["Show the rule from the next two tasks", () => ((show = !show), draw())]]);
    box.append(
      el("<figcaption>Twelve people of an endless row. Everybody further out, on both sides, has found a partner there.</figcaption>"),
      fig,
      says,
      ask,
      buttons([
        ["Look at the row from behind", () => ((row = row.map((a) => -a).reverse()), (flip = !flip), draw())],
        ["Another row", () => ((row = row.map(() => (Math.random() < 0.5 ? 1 : -1))), draw())],
      ]),
    );
    draw();
  },
};
