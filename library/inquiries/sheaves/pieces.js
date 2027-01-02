// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const word = (parent, x, y, text, cls = "small") => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const LAMPS = ["A", "B", "C"];

export const pieces = {
  evenings(box) {
    let rows = X.range(8).map(() => [0, 0, 0]);
    const says = line(), table = el('<div class="evenings__rows"></div>'), list = el('<ul class="evenings__list"></ul>');
    const keys = LAMPS.map((name, i) => {
      const row = el(`<div class="evenings__row"><b>${name}</b></div>`);
      const line = rows.map((_, k) => {
        const b = el('<button type="button"></button>');
        b.addEventListener("click", () => ((rows[k][i] ^= 1), draw()));
        row.append(b);
        return b;
      });
      table.append(row);
      return line;
    });
    const draw = () => {
      keys.forEach((r, i) => r.forEach((b, k) => (b.setAttribute("aria-pressed", !!rows[k][i]), b.setAttribute("aria-label", `lamp ${LAMPS[i]}, evening ${k + 1}: ${rows[k][i] ? "on" : "off"}`))));
      const d = X.differing(rows), on = X.lit(rows);
      list.replaceChildren(...X.PAIRS.map(([i, j], k) => {
        const ok = d[k] === 8 && on[i] === 4 && on[j] === 4;
        return el(`<li class="${ok ? "evenings__ok" : ""}"><span>${LAMPS[i]} and ${LAMPS[j]}: exactly one on for ${many(d[k], "evening", "evenings")}</span><b>${ok ? "fits" : "does not fit"}</b></li>`);
      }));
      says.textContent = `Each lamp should be on for 4 of the 8 evenings. So far: ${LAMPS.map((n, i) => `${n} ${on[i]}`).join(", ")}.`;
    };
    box.append(table, says, list, buttons([["All off", () => ((rows = rows.map(() => [0, 0, 0])), draw())]]));
    draw();
  },

  pattern(box) {
    let which = "row", left = [], note = "";
    const svg = picture(box, "0 0 760 370", "Things and the reports that see them"), says = line();
    svg.setAttribute("role", "group");
    const draw = () => {
      const [, at, all] = X.patterns[which], sets = left.map((k) => [...all[k]]);
      svg.replaceChildren();
      left.forEach((k, n) => {
        const g = S("g", { class: `pattern__set pattern__set--${k}` }, svg), pts = [...all[k]].map((x) => at[x]);
        // the sides of each region are drawn a little inwards, so that neighbours can be told apart
        S("path", { d: `M${pts.map((p) => p.join(" ")).join("L")}Z` }, g);
        press(g, `report on ${[...all[k]].join(", ")}`, () => {
          if (left.length === 1) return;
          const common = X.shares(sets, n);
          if (X.ear(sets, n)) (left = left.filter((x) => x !== k)), (note = `The report ${all[k]} is taken away. ${common.length ? `What it shared with the others, ${common.join(" and ")}, is seen by a single one of them.` : "It shares nothing with the others."}`);
          else note = `The report ${all[k]} shares ${common.join(" and ")} with the others, and no single other report sees all of that.`;
          const had = focused(svg);
          draw();
          if (had) svg.querySelector(".press")?.focus();
        });
      });
      for (const [name, [x, y]] of Object.entries(at)) S("circle", { cx: x, cy: y, r: 19, class: "pattern__thing" }, svg), word(svg, x, y + 8, name, "pattern__name");
      says.textContent = note || `${left.length} reports. Press one of them.`;
      if (left.length === 1) says.textContent += " Only one is left.";
    };
    const set = (v) => ((which = v), (left = X.patterns[v][2].map((_, i) => i)), (note = ""), draw());
    box.append(choice(Object.entries(X.patterns).map(([k, [t]]) => [k, t]), which, set), says, buttons([["Begin again", () => set(which)]]));
    set(which);
  },

  ridges(box) {
    let which = "loop", w = 0, t = 0;
    const svg = picture(box, "0 0 760 420", "Ridges, and a walk round one or more special points"), says = line(), walks = el('<div class="ridges__walks"></div>');
    const px = (x) => 380 + 76 * x, py = (y) => 210 - 76 * y;
    const field = S("path", { class: "ridges__field" }, svg), over = S("g", {}, svg);
    const ground = () => {
      const pic = X.pictures[which];
      let d = "";
      for (let j = 0; j < 20; j++) for (let i = 0; i < 36; i++) {
        let x = -4.9 + i * 0.28 + (j % 2) * 0.14, y = -2.66 + j * 0.28;
        const back = [[x, y]], on = [[x, y]];
        for (const [sign, list] of [[1, on], [-1, back]]) {
          let [u, v] = [x, y], a = X.direction(pic, x, y);
          for (let s = 0; s < 4; s++) {
            let b = X.direction(pic, u, v);
            while (b - a > Math.PI / 2) b -= Math.PI;
            while (a - b > Math.PI / 2) b += Math.PI;
            a = b;
            list.push([(u += sign * 0.045 * Math.cos(a)), (v += sign * 0.045 * Math.sin(a))]);
          }
        }
        if (pic[1].some(([a, b]) => Math.hypot(x - a, y - b) < 0.16)) continue;
        d += [...back.reverse(), ...on.slice(1)].map(([u, v], k) => `${k ? "L" : "M"}${px(u).toFixed(1)} ${py(v).toFixed(1)}`).join("");
      }
      field.setAttribute("d", d);
      const names = pic[3].map(([n], i) => [i, n]);
      walks.replaceChildren(...(names.length > 1 ? [choice(names, 0, (v) => ((w = v), draw()))] : []));
    };
    const draw = () => {
      const pic = X.pictures[which], walk = pic[3][w], T = t * 2 * Math.PI;
      over.replaceChildren();
      const at = (s) => X.onWalk(walk, s), P = ([x, y]) => `${px(x).toFixed(1)} ${py(y).toFixed(1)}`;
      const way = (to) => X.range(121).map((i) => `${i ? "L" : "M"}${P(at((to * i) / 120))}`).join("");
      S("path", { d: way(2 * Math.PI), class: "ridges__way" }, over);
      if (t) S("path", { d: way(T), class: "ridges__went" }, over);
      const turn = X.turned(pic, walk, T), a = X.direction(pic, ...at(0)) + turn, [x, y] = at(T), c = 30 * Math.cos(a), s = 30 * Math.sin(a);
      S("circle", { cx: px(x), cy: py(y), r: 17, class: "ridges__here" }, over);
      S("line", { x1: px(x) - c, y1: py(y) + s, x2: px(x) + c, y2: py(y) - s, class: "ridges__dir" }, over);
      const deg = Math.round(turn / X.DEG);
      says.textContent = !t ? "At the start." : `The direction has turned by ${String(Math.abs(deg))} degrees${deg ? (deg > 0 ? ", in the sense of the walk" : ", against the sense of the walk") : ""}.${t === 1 ? " The walk is complete." : ""}`;
    };
    const s = slider("Walk", 0, 360, 1, 0, (v) => ((t = v / 360), draw()));
    const set = (v) => ((which = v), (w = 0), (t = 0), (s.querySelector("input").value = 0), ground(), draw());
    box.append(choice(Object.entries(X.pictures).map(([k, [n]]) => [k, n]), which, set), walks, says, s);
    set(which);
  },

  roll(box) {
    const N = 5, home = [1, 1], Q = 64;
    let c, at, trail;
    const svg = picture(box, "0 0 760 350", "A cube on a board, seen from above, and the same cube from the side"), says = line();
    const px = (x) => 24 + x * Q, py = (y) => 15 + (N - 1 - y) * Q;
    const draw = () => {
      svg.replaceChildren();
      for (const x of X.range(N)) for (const y of X.range(N)) S("rect", { x: px(x), y: py(y), width: Q, height: Q, class: x === home[0] && y === home[1] ? "roll__home" : "roll__square" }, svg);
      if (trail.length > 1) S("path", { d: trail.map(([x, y], i) => `${i ? "L" : "M"}${px(x) + Q / 2} ${py(y) + Q / 2}`).join(""), class: "roll__trail" }, svg);
      S("rect", { x: px(at[0]) + 5, y: py(at[1]) + 5, width: Q - 10, height: Q - 10, rx: 5, class: "roll__cube" }, svg);
      word(svg, px(at[0]) + Q / 2, py(at[1]) + Q / 2 + 11, String(c.top), "roll__num roll__num--white");
      // the cube from the side: top, front (south) and right (east)
      const [x, y, a] = [570, 172, 92], u = [a * 0.87, -a * 0.5], v = [-a * 0.87, -a * 0.5];
      const face = (p, q, r, cls) => S("path", { d: `M${p[0]} ${p[1]}l${q[0]} ${q[1]}l${r[0]} ${r[1]}l${-q[0]} ${-q[1]}Z`, class: `roll__face ${cls}` }, svg);
      face([x, y], u, v, "roll__face--top");
      face([x, y], v, [0, a], "roll__face--front");
      face([x, y], u, [0, a], "roll__face--right");
      word(svg, x, y - a * 0.5 + 12, String(c.top), "roll__num");
      word(svg, x - a * 0.435, y + a * 0.25 + 12, String(c.south), "roll__num");
      word(svg, x + a * 0.435, y + a * 0.25 + 12, String(c.east), "roll__num");
      word(svg, x - 92, y + 138, "front", "roll__word");
      word(svg, x + 92, y + 138, "right", "roll__word");
      const back = at[0] === home[0] && at[1] === home[1], n = trail.length - 1;
      says.textContent = !n ? "The cube stands on its first square, with 1 on top." : back ? `After ${many(n, "step", "steps")} the cube is back. ${X.same(c, X.start) ? "It lies as at the beginning." : "It lies in another way than at the beginning."}` : `After ${many(n, "step", "steps")}: ${c.top} on top, ${c.south} in front, ${c.east} on the right.`;
    };
    const go = (way) => () => {
      const to = at.map((v, i) => v + X.STEP[way][i]);
      if (to.some((v) => v < 0 || v >= N)) return;
      (c = X.roll(c, way)), (at = to), trail.push(to), draw();
    };
    const again = () => ((c = X.start), (at = home), (trail = [home]), draw());
    box.append(says, buttons([["Left", go("left")], ["Right", go("right")], ["Up", go("up")], ["Down", go("down")], ["Begin again", again]]));
    again();
  },

  names(box) {
    const N = 12;
    let seed = 3, xs, rounds, who = 0;
    const svg = picture(box, "0 0 760 400", "Twelve people round a table, each with a number"), says = line(), look = el('<p class="names__look"></p>');
    svg.setAttribute("role", "group");
    const at = (i, r = 1) => [380 + 300 * r * Math.sin((i * 2 * Math.PI) / N), 200 - 155 * r * Math.cos((i * 2 * Math.PI) / N)];
    const draw = (keep) => {
      svg.replaceChildren();
      S("ellipse", { cx: 380, cy: 200, rx: 225, ry: 92, class: "names__table" }, svg);
      S("path", { d: "M300 170A130 52 0 0 1 455 168m-20 -14l21 15l-25 9", class: "names__arrow" }, svg);
      const small = xs.every((x) => x < 6);
      xs.forEach((x, i) => {
        const [u, v] = at(i), g = S("g", { class: `names__seat ${small ? `names__seat--${x}` : ""} ${i === who ? "names__seat--now" : ""}` }, svg);
        S("circle", { cx: u, cy: v, r: 33 }, g);
        word(g, u, v + 9, String(x), "names__num");
        press(g, `seat ${i + 1}, number ${x}`, () => ((who = i), draw(true)));
      });
      if (keep) svg.querySelectorAll(".press")[who].focus();
      const a = xs[who], b = xs[(who + 1) % N], k = Math.max(a, b, 1).toString(2).length, p = X.firstPlace(a, b);
      const bin = (n) => [...n.toString(2).padStart(k, "0")].map((d, i) => (k - 1 - i === p ? `<b>${d}</b>` : d)).join("");
      look.innerHTML = `<span>this person</span><span>${a}</span><code>${bin(a)}</code><span>the next one</span><span>${b}</span><code>${bin(b)}</code>`;
      says.textContent = `${many(rounds, "round", "rounds")} so far. The largest number is ${Math.max(...xs)}.`;
    };
    const fresh = () => ((xs = X.seats(N, 1000, X.dice(seed++))), (rounds = 0), draw());
    box.append(says, look, buttons([["One round", () => (rounds < 9 && ((xs = X.round(xs)), rounds++), draw())], ["New numbers", fresh]]));
    fresh();
  },

  pairs(box) {
    let n = 3, c = {};
    const says = line(), grid = el('<div class="pairs__grid"></div>');
    const colour = (x, y) => c[`${x} ${y}`] ?? 0;
    const draw = (focus) => {
      const bad = X.clashes(n, colour), hit = new Set(bad.flatMap(([x, y, z]) => [`${x} ${y}`, `${y} ${z}`]));
      grid.style.setProperty("--n", n + 1);
      grid.replaceChildren(el("<i></i>"), ...X.range(n, 1).map((y) => el(`<i>${y}</i>`)), ...X.range(n, 1).flatMap((x) => [el(`<i>${x}</i>`), ...X.range(n, 1).map((y) => {
        if (y <= x) return el("<span></span>");
        const k = `${x} ${y}`, b = el(`<button type="button" class="${colour(x, y) ? "pairs__dark" : "pairs__light"} ${hit.has(k) ? "pairs__bad" : ""}" aria-label="the pair ${x}, ${y}: ${colour(x, y) ? "dark" : "light"}${hit.has(k) ? ", in conflict" : ""}">${x} ${y}</button>`);
        b.addEventListener("click", () => ((c[k] = 1 - colour(x, y)), draw(k)));
        b.dataset.k = k;
        return b;
      })]));
      if (focus) grid.querySelector(`[data-k="${focus}"]`).focus();
      const [x, y, z] = bad[0] ?? [];
      says.textContent = bad.length ? `${many(bad.length, "conflict", "conflicts")}. For example (${x}, ${y}) and (${y}, ${z}) have the same colour.` : "No conflict. The rule works.";
    };
    box.append(choice([[3, "Numbers to 3"], [4, "Numbers to 4"], [5, "Numbers to 5"]], 3, (v) => ((n = v), draw())), grid, says, buttons([["Begin again", () => ((c = {}), draw())]]));
    draw();
  },
};
