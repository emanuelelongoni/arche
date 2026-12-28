// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const round = (x) => +x.toFixed(2);
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const working = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const lines = (svg, at, list, cls = "way") => list.forEach(([a, b]) => S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: cls }, svg));

/** One thing for each place, which can be pressed. What comes back shows a position. */
function places(svg, at, act, name, { square, r = 26 } = {}) {
  const nodes = at.map(([x, y], i) => {
    const g = group(svg, { class: "tile" });
    square ? S("rect", { x: x - 36, y: y - 36, width: 72, height: 72, rx: 6 }, g) : S("circle", { cx: x, cy: y, r }, g);
    const text = S("text", { x, y: y + 8 }, g);
    press(g, "", () => act(i));
    return { g, text };
  });
  return (pos, extra = () => "") =>
    nodes.forEach(({ g, text }, i) => {
      text.textContent = pos[i] ? name(pos[i]) : "";
      g.setAttribute("class", `press tile${pos[i] ? "" : " tile--hole"} ${extra(i)}`);
      g.setAttribute("aria-label", pos[i] ? `Tile ${name(pos[i])}` : "The hole");
    });
}
const cells = (rows, cols) => Array.from({ length: rows * cols }, (_, i) => [40 + 78 * (i % cols), 40 + 78 * Math.floor(i / cols)]);

/** A board of pegs. `after` is told of each change; `mark` says which places are marked. */
function pegBoard(box, after, mark = () => false) {
  const at = X.board();
  let pegs, from = null, back = [];
  const svg = working(box, "-3.7 -3.7 7.4 7.4", "The board with its pegs");
  const nodes = at.map(([x, y]) => {
    const g = group(svg, { class: "peg" });
    S("rect", { x: x - 0.5, y: -y - 0.5, width: 1, height: 1 }, g);
    S("circle", { cx: x, cy: -y, r: 0.3 }, g);
    press(g, "", () => tap(`${x},${y}`));
    return g;
  });
  const goals = () => (from ? X.jumps(at, pegs).filter((j) => j[0] === from) : []);
  const tap = (k) => {
    const j = goals().find((g) => g[2] === k);
    if (j) make(j);
    else (from = pegs.has(k) && k !== from ? k : null), draw();
  };
  const make = (j) => {
    back.push(pegs);
    pegs = X.jump(pegs, j);
    from = null;
    draw();
  };
  const draw = () => {
    const to = goals().map((j) => j[2]);
    at.forEach(([x, y], i) => {
      const k = `${x},${y}`, on = pegs.has(k);
      nodes[i].setAttribute("class", `press peg${on ? " peg--on" : ""}${k === from ? " peg--from" : ""}${to.includes(k) ? " peg--to" : ""}${mark(x, y) ? " peg--mark" : ""}`);
      nodes[i].setAttribute("aria-label", `${on ? "Peg" : "Empty place"}, column ${x + 4}, row ${4 - y}`);
    });
    after({ pegs, from, to, stuck: !X.jumps(at, pegs).length });
  };
  return {
    make,
    draw,
    undo: () => back.length && ((pegs = back.pop()), (from = null), draw()),
    fresh: () => ((pegs = new Set(at.map(String).filter((k) => k !== "0,0"))), (from = null), (back = []), draw()),
  };
}

export const pieces = {
  frame(box) {
    const near = X.net(16, X.frameLines(4, 4)), start = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 0];
    let pos = start, count = 0;
    box.append(caption("Press a tile beside the empty place."));
    const says = line();
    box.append(says);
    const svg = working(box, "0 0 314 314", "A frame with fifteen tiles");
    const show = places(svg, cells(4, 4), (i) => {
      const next = X.slide(pos, near, i);
      if (next) (pos = next), count++, draw();
    }, String, { square: true });
    const draw = () => {
      const right = pos.filter((t, i) => t === i + 1).length;
      show(pos, (i) => (pos[i] === i + 1 ? "tile--right" : ""));
      says.textContent = right === 15 ? "All in order." : `${count} ${count === 1 ? "slide" : "slides"}. ${right} of the 15 tiles lie where they belong.`;
    };
    box.append(buttons([["Begin again", () => ((pos = start), (count = 0), draw())]]));
    draw();
  },

  rings(box) {
    const start = [1, 2, 0, 4, 3, 6, 7, 5], at = start.map((_, i) => [70 + 153 * (i % 4), i < 4 ? 75 : 245]);
    let goal = [...start], first = -1, last = "";
    box.append(caption("Press two places to swap the things on them. An arrow leads from each place to where its thing belongs."));
    const says = line();
    box.append(says);
    const svg = working(box, "0 0 600 320", "Eight places with arrows");
    const under = group(svg);
    const tint = (n) => `ring ring--${n % 8}`;
    const nodes = at.map(([x, y], i) => {
      const g = group(svg);
      S("circle", { cx: x, cy: y, r: 25 }, g);
      S("text", { x, y: y + 8 }, g).textContent = String.fromCharCode(97 + i);
      press(g, `Place ${String.fromCharCode(97 + i)}`, () => tap(i));
      return g;
    });
    const tap = (i) => {
      if (first < 0) first = i;
      else if (first === i) first = -1;
      else {
        const before = X.rings(goal), same = before.some((r) => r.includes(i) && r.includes(first));
        [goal[i], goal[first]] = [goal[first], goal[i]];
        last = `They were in ${same ? "the same ring" : "different rings"}. Before there ${before.length === 1 ? "was 1 ring" : `were ${before.length} rings`}, now `;
        first = -1;
      }
      draw();
    };
    const draw = () => {
      under.replaceChildren();
      const all = X.rings(goal);
      goal.forEach((g, i) => {
        const cls = tint(Math.min(...all.find((r) => r.includes(i)))), [x, y] = at[i], [u, v] = at[g];
        if (g === i) return S("circle", { cx: x, cy: y + (y < 150 ? -34 : 34), r: 17, class: cls }, under);
        const d = Math.hypot(u - x, v - y), nx = -(v - y) / d, ny = (u - x) / d, bend = 0.17 * d + 10;
        const mx = (x + u) / 2 + nx * bend, my = (y + v) / 2 + ny * bend, e = Math.hypot(u - mx, v - my);
        const ex = u - ((u - mx) / e) * 30, ey = v - ((v - my) / e) * 30, ax = (u - mx) / e, ay = (v - my) / e;
        S("path", { d: `M${round(x)} ${round(y)}Q${round(mx)} ${round(my)} ${round(ex)} ${round(ey)}`, class: cls }, under);
        S("path", { d: `M${round(ex - ax * 14 - ay * 9)} ${round(ey - ay * 14 + ax * 9)}L${round(ex)} ${round(ey)}L${round(ex - ax * 14 + ay * 9)} ${round(ey - ay * 14 - ax * 9)}`, class: cls }, under);
      });
      nodes.forEach((n, i) => n.setAttribute("class", `press place${first === i ? " place--now" : ""}`));
      says.textContent = `${last || "There are "}${all.length}${last ? "." : " rings."}`;
    };
    box.append(buttons([["Begin again", () => ((goal = [...start]), (first = -1), (last = ""), draw())]]));
    draw();
  },

  pegs(box) {
    let step = -1;
    box.append(caption("Press a peg, then the empty place to which it shall jump."));
    const says = line();
    box.append(says);
    const it = pegBoard(box, ({ pegs, from, to, stuck }) => {
      const n = pegs.size;
      says.textContent = n === 1 ? `One peg is left, ${pegs.has("0,0") ? "in the middle" : "in the middle of an outer edge"}.` : stuck ? `No jump is possible. ${n} pegs are left.` : `${n} pegs.${from ? (to.length ? " It can jump to a dotted place." : " This one cannot jump.") : ""}`;
    });
    const next = el('<button type="button">Show me a game that ends in the middle</button>');
    next.addEventListener("click", () => {
      if (step < 0 || step >= X.GAME.length) it.fresh(), (step = 0);
      else it.make(X.GAME[step++]);
      next.textContent = step < X.GAME.length ? `Its jump number ${step + 1}` : "Show it once more";
    });
    const stop = () => ((step = -1), (next.textContent = "Show me a game that ends in the middle"));
    const row = buttons([["Take back", () => (stop(), it.undo())], ["Begin again", () => (stop(), it.fresh())]]);
    row.append(next);
    box.append(row);
    it.fresh();
  },

  marks(box) {
    const free = [1, 0, 0, 1];
    let pat = X.pattern(free), last = null;
    box.append(caption("The four framed places of the small square are free. The rest follows."));
    const says = line();
    box.append(says);
    const small = working(box, "-1.6 -1.6 3.2 3.2", "The small square with its marks");
    small.classList.add("small-square");
    const nodes = [];
    for (let i = 0; i < 9; i++) {
      const x = (i % 3) - 1, y = 1 - Math.floor(i / 3), g = group(small), k = i === 0 ? 0 : i === 1 ? 1 : i === 3 ? 2 : i === 4 ? 3 : -1;
      S("rect", { x: x - 0.47, y: -y - 0.47, width: 0.94, height: 0.94 }, g);
      if (k >= 0)
        press(g, "", () => {
          free[k] ^= 1;
          pat = X.pattern(free);
          last = null;
          draw();
          it.draw();
        });
      nodes.push([g, x, y, k]);
    }
    const draw = () =>
      nodes.forEach(([g, x, y, k]) => {
        g.setAttribute("class", `${k >= 0 ? "press mark mark--free" : "mark"}${pat(x, y) ? " mark--on" : ""}`);
        if (k >= 0) g.setAttribute("aria-label", `Row ${2 - y}, column ${x + 2}: ${pat(x, y) ? "marked" : "not marked"}`);
      });
    const it = pegBoard(
      box,
      ({ pegs, stuck }) => {
        const n = X.marked(pat, pegs);
        says.textContent = `${n} ${n === 1 ? "peg" : "pegs"} on marked places, ${n % 2 ? "an odd" : "an even"} number.${last !== null && last !== n ? ` Before the last change it was ${last}.` : ""}${stuck ? " No jump is possible any more." : ""}`;
        if (pegs.size !== it?.size) last = n;
        if (it) it.size = pegs.size;
      },
      (x, y) => pat(x, y),
    );
    box.append(buttons([["Take back", () => it.undo()], ["Begin again", () => ((last = null), it.fresh())]]));
    draw();
    it.fresh();
  },

  small(box) {
    let rows = 2, cols = 3, near, far, pos;
    const holder = el("<div></div>"), says = line();
    let show;
    const order = () => Array.from({ length: rows * cols }, (_, i) => (i + 1) % (rows * cols));
    const load = (c) => {
      cols = c;
      near = X.net(rows * cols, X.frameLines(rows, cols));
      far = X.reach(near, order());
      pos = [...far].findLast(([, d]) => d <= 12)[0].split(",").map(Number);
      const svg = working(holder, "0 0 238 158", "A small frame");
      holder.replaceChildren(svg);
      show = places(svg, cells(rows, cols), (i) => {
        const next = X.slide(pos, near, i);
        if (next) (pos = next), draw();
      }, String, { square: true });
      draw();
    };
    const draw = () => {
      show(pos, (i) => (pos[i] === i + 1 ? "tile--right" : ""));
      const d = far.get(pos.join());
      says.textContent = d === undefined ? "From here no way leads to the order 1, 2, 3 …" : d ? `The nearest way to the order 1, 2, 3 … has ${d} ${d === 1 ? "slide" : "slides"}.` : "All in order.";
    };
    const mix = () => {
      for (let k = 0; k < 60 + Math.floor(Math.random() * 2); k++) {
        const may = near[X.holeAt(pos)];
        pos = X.slide(pos, near, may[Math.floor(Math.random() * may.length)]);
      }
      draw();
    };
    const lift = () => {
      const a = pos.indexOf(1), b = pos.indexOf(2);
      pos = [...pos];
      [pos[a], pos[b]] = [2, 1];
      draw();
    };
    box.append(caption("Put the tiles in order, with the hole in the last corner."), choice([[3, "Six places"], [2, "Four places"]], 3, load), says, holder, buttons([["Mix by sliding", mix], ["Lift 1 and 2 and swap them", lift]]));
    load(3);
  },

  ringnet(box) {
    const at = Array.from({ length: 6 }, (_, i) => [round(300 + 190 * Math.cos(((i - 1.5) * Math.PI) / 3)), round(230 + 190 * Math.sin(((i - 1.5) * Math.PI) / 3))]);
    const ring = at.map((_, i) => [i, (i + 1) % 6]);
    let more = [], first = -1;
    box.append(caption("Press two places to draw a line between them, or to take it away again. The ring stays."));
    const says = line();
    box.append(says);
    const svg = working(box, "0 0 600 460", "A ring of six places with five tiles");
    lines(svg, at, ring);
    const extra = group(svg);
    const show = places(svg, at, (i) => {
      if (first < 0) first = i;
      else {
        const [a, b] = [Math.min(first, i), Math.max(first, i)];
        if (a !== b && b - a !== 1 && b - a !== 5) {
          const k = more.findIndex(([u, v]) => u === a && v === b);
          k < 0 ? more.push([a, b]) : more.splice(k, 1);
        }
        first = -1;
      }
      draw();
    }, String);
    const draw = () => {
      extra.replaceChildren();
      lines(extra, at, more, "way way--new");
      show([0, 1, 2, 3, 4, 5], (i) => (i === first ? "tile--now" : ""));
      const n = X.home(X.reach(X.net(6, [...ring, ...more]), [0, 1, 2, 3, 4, 5]), 0);
      says.textContent = `${more.length ? `${more.length} more ${more.length === 1 ? "line" : "lines"}` : "Only the ring"}. With the hole at home ${n} of the 120 orders can be reached.`;
    };
    box.append(buttons([["Only the ring", () => ((more = []), (first = -1), draw())]]));
    draw();
  },

  rounds(box) {
    // 0 is the hole x and 1 is y; 2 to 5 lie on the left ring, 6 to 9 on the right one, each from x round to y
    const at = [[300, 130], [300, 290], [170, 60], [50, 130], [50, 290], [170, 360], [430, 60], [550, 130], [550, 290], [430, 360]];
    const near = X.net(10, [[0, 1], [0, 2], [2, 3], [3, 4], [4, 5], [5, 1], [0, 6], [6, 7], [7, 8], [8, 9], [9, 1]]);
    const ways = { L: [1, 5, 4, 3, 2, 0], l: [2, 3, 4, 5, 1, 0], R: [1, 9, 8, 7, 6, 0], r: [6, 7, 8, 9, 1, 0] };
    const names = { L: "left", l: "left backwards", R: "right", r: "right backwards" };
    const start = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
    let pos = start, done = [];
    box.append(caption("Each button sends the hole once round one ring."));
    const says = line();
    box.append(says);
    const svg = working(box, "0 0 600 420", "Two rings of six places with a common line");
    lines(svg, at, [[0, 2], [2, 3], [3, 4], [4, 5], [5, 1], [0, 1], [0, 6], [6, 7], [7, 8], [8, 9], [9, 1]]);
    const show = places(svg, at, () => {}, String);
    svg.querySelectorAll("[role=button]").forEach((g) => (g.removeAttribute("role"), g.removeAttribute("tabindex"), g.classList.remove("press")));
    const go = (k) => () => ((pos = X.walk(pos, near, ways[k])), done.push(k), draw());
    const draw = () => {
      const away = pos.filter((t, i) => t !== start[i]).length;
      show(pos, (i) => (pos[i] === start[i] ? "" : away <= 3 ? "tile--few" : "tile--away"));
      svg.querySelectorAll(".tile").forEach((g) => g.classList.remove("press"));
      says.textContent = done.length ? `${done.length > 6 ? `${done.length} rounds, the last ones: ` : ""}${done.slice(-6).map((k) => names[k]).join(", ")}. ${away ? `${away} tiles are not at home.` : "All tiles are at home."}` : "All tiles are at home.";
    };
    box.append(buttons([["Left", go("L")], ["Right", go("R")], ["Left backwards", go("l")], ["Right backwards", go("r")], ["Begin again", () => ((pos = start), (done = []), draw())]]));
    draw();
  },

  seven(box) {
    const at = [[300, 50], [300, 215], [120, 150], [120, 280], [300, 380], [480, 280], [480, 150]];
    const near = X.net(7, X.SEVEN.lines), start = [0, 1, 2, 3, 4, 5, 6], letter = (t) => " ABCDEF"[t];
    let pos = start, goal = [0, 3, 6, 1];
    box.append(caption("Press a tile beside the hole. The small letters say where $A$, $B$ and $C$ shall go. The hole shall be at the top again."));
    const says = line();
    box.append(says);
    const svg = working(box, "0 0 600 430", "Seven places joined by three ways");
    lines(svg, at, X.SEVEN.lines);
    const small = group(svg);
    const there = (p) => p[0] === 0 && [1, 2, 3].every((t) => p[goal[t]] === t);
    const show = places(svg, at, (i) => {
      const next = X.slide(pos, near, i);
      if (next) (pos = next), draw();
    }, letter);
    const draw = () => {
      small.replaceChildren();
      [1, 2, 3].forEach((t) => (S("text", { x: at[goal[t]][0] + 42, y: at[goal[t]][1] - 18, class: "wish" }, small).textContent = letter(t)));
      show(pos, (i) => (pos[i] && pos[i] <= 3 ? (pos[i] && goal[pos[i]] === i ? "tile--right" : "tile--free") : ""));
      const rest = pos.slice(1).filter((t) => t > 3).map(letter).join(", ");
      says.textContent = there(pos) ? `There they are, and the hole is home. The three others lie, in the order of the places, as ${rest}. Come here again by another way, and look at them.` : `${[1, 2, 3].filter((t) => pos[goal[t]] === t).length} of the three are where they shall be.`;
    };
    const towards = () => {
      if (there(pos)) return;
      const from = new Map([[pos.join(), null]]);
      for (const p of [pos]) {
        const list = [p];
        for (let i = 0; i < list.length; i++) {
          if (there(list[i])) {
            let q = list[i];
            while (from.get(q.join()) !== null && from.get(q.join()).join() !== pos.join()) q = from.get(q.join());
            pos = q;
            return draw();
          }
          for (const v of near[X.holeAt(list[i])]) {
            const n = X.slide(list[i], near, v);
            if (!from.has(n.join())) from.set(n.join(), list[i]), list.push(n);
          }
        }
      }
    };
    const other = () => {
      const old = goal.join();
      while (goal.join() === old) goal = [0, ...[1, 2, 3, 4, 5, 6].sort(() => Math.random() - 0.5).slice(0, 3)];
      draw();
    };
    const mix = () => {
      for (let k = 0; k < 41; k++) {
        const may = near[X.holeAt(pos)];
        pos = X.slide(pos, near, may[Math.floor(Math.random() * may.length)]);
      }
      draw();
    };
    box.append(buttons([["One slide towards it", towards], ["Mix by sliding", mix], ["Other places for them", other], ["Begin again", () => ((pos = start), draw())]]));
    draw();
  },

  fifths(box) {
    let extra = 0, wave = 0, time = 0.2;
    box.append(caption("On the left the point $z$, on the right the point $F(z)$. The strong part of its way is the first fifth, and only this is yours. The way is drawn a little further out as time goes on, so that one can see its rounds."));
    const says = line();
    box.append(says);
    box.append(buttons([["One round more in the first fifth", () => extra < 2 && (extra++, draw())], ["One round less", () => extra > -2 && (extra--, draw())]]));
    box.append(slider("Detour", -0.5, 0.5, 0.01, wave, (v) => ((wave = v), draw())), slider("Time", 0, 1, 0.01, time, (v) => ((time = v), draw())));
    const svg = picture(box, "0 0 640 330", "A point on a circle and its image");
    S("circle", { cx: 125, cy: 165, r: 90, class: "rim" }, svg);
    for (let j = 0; j < 5; j++) S("line", { x1: round(125 + 80 * Math.cos(0.4 * Math.PI * j)), y1: round(165 - 80 * Math.sin(0.4 * Math.PI * j)), x2: round(125 + 100 * Math.cos(0.4 * Math.PI * j)), y2: round(165 - 100 * Math.sin(0.4 * Math.PI * j)), class: "rim" }, svg);
    S("circle", { cx: 465, cy: 165, r: 4, class: "centre" }, svg);
    const rest = S("polyline", { class: "trace" }, svg), first = S("polyline", { class: "trace trace--first" }, svg);
    const dot = S("circle", { r: 11, class: "dot" }, svg), image = S("circle", { r: 11, class: "dot" }, svg);
    const place = (t) => {
      const a = 2 * Math.PI * X.angle(extra, wave, t), r = 62 + 88 * t;
      return [round(465 + r * Math.cos(a)), round(165 - r * Math.sin(a))];
    };
    const part = (from, to) => Array.from({ length: 401 }, (_, i) => place(from + ((to - from) * i) / 400).join()).join(" ");
    const draw = () => {
      rest.setAttribute("points", part(0.2, 1));
      first.setAttribute("points", part(0, 0.2));
      dot.setAttribute("cx", round(125 + 90 * Math.cos(2 * Math.PI * time)));
      dot.setAttribute("cy", round(165 - 90 * Math.sin(2 * Math.PI * time)));
      const [x, y] = place(time);
      image.setAttribute("cx", x);
      image.setAttribute("cy", y);
      const d = X.degree(extra);
      says.textContent = `In all it goes round ${d < 0 ? `${-d} times backwards` : d === 1 ? "once" : `${d} times`}.${Math.abs(extra) === 2 ? " Further than this the drawing does not go." : ""}`;
    };
    draw();
  },

  zeros(box) {
    let s = 0.2;
    const says = line();
    box.append(caption("On the left $z$ runs round its circle, and the gold points are the zeros of $H_s$ in the plane. On the right is the way of $H_s(z)$ about the point $0$."), says, slider("$s$", 0, 1, 0.01, s, (v) => ((s = v), draw())));
    const svg = picture(box, "0 0 640 320", "The zeros and the way of the image");
    const left = group(svg, { transform: "translate(160 160)" }), right = group(svg, { transform: "translate(480 160)" });
    S("circle", { r: 90, class: "rim" }, left);
    const zeros = group(left);
    S("polyline", { class: "trace trace--first" }, right);
    S("circle", { r: 6, class: "zero" }, right);
    const draw = () => {
      zeros.replaceChildren();
      const all = [[0, 0], ...X.zerosAt(s)], seen = all.filter(([x, y]) => Math.hypot(x, y) < 1.72);
      seen.forEach(([x, y]) => S("circle", { cx: round(90 * x), cy: round(-90 * y), r: 9, class: "zero" }, zeros));
      right.firstChild.setAttribute("points", Array.from({ length: 361 }, (_, i) => X.between(s, i / 360)).map(([x, y]) => `${round(130 * x)},${round(-130 * y)}`).join(" "));
      const at = Math.abs(s - 0.5) < 0.001;
      says.innerHTML = inline(`$s = ${s.toFixed(2)}$. ${at ? "The way passes through $0$, and the number of rounds has no meaning." : `The image makes ${X.roundsAt(s)} ${X.roundsAt(s) === 1 ? "round" : "rounds"} about $0$.`}${seen.length < all.length ? " Five zeros lie further out than the drawing." : ""}`);
    };
    draw();
  },

  hours(box) {
    let p = 5, q = 1;
    const says = line(), svg = working(box, "0 0 600 440", "The numbers of the lens spaces");
    const load = (v) => ((p = v), (q = 1), build());
    box.prepend(caption("Unbroken lines: minus. Dashed lines: exchange."), choice([5, 7, 8, 9, 11, 12, 15].map((v) => [v, `$p = ${v}$`]), p, load), says);
    let nodes = [];
    const place = (x) => [round(300 + 170 * Math.sin((2 * Math.PI * x) / p)), round(220 - 170 * Math.cos((2 * Math.PI * x) / p))];
    const build = () => {
      svg.replaceChildren();
      const all = X.units(p);
      for (const x of all) {
        const [a, b] = place(x), m = p - x, r = X.reciprocal(x, p);
        if (x < m) S("line", { x1: a, y1: b, x2: place(m)[0], y2: place(m)[1], class: "way" }, svg);
        const [c, d] = place(r), long = Math.hypot(c - a, d - b);
        if (x < r) S("path", { d: `M${a} ${b}Q${round((a + c) / 2 + ((d - b) / long) * 60)} ${round((b + d) / 2 - ((c - a) / long) * 60)} ${c} ${d}`, class: "way way--dash" }, svg);
      }
      nodes = all.map((x) => {
        const [a, b] = place(x), g = group(svg);
        S("circle", { cx: a, cy: b, r: 25 }, g);
        S("text", { x: a, y: b + 8 }, g).textContent = x;
        press(g, `The number ${x}`, () => ((q = x), draw()));
        return [x, g];
      });
      draw();
    };
    const draw = () => {
      nodes.forEach(([x, g]) => g.setAttribute("class", `press place${X.excluded(x, q, p) ? "" : " place--square"}${x === q ? " place--now" : ""}`));
      const joined = X.family(q, p).filter((x) => x !== q), out = X.units(p).filter((x) => X.excluded(x, q, p));
      const open = X.units(p).filter((x) => x !== q && !joined.includes(x) && !out.includes(x));
      const list = (a, name = String) => a.map((x, i) => `${i ? (i === a.length - 1 ? " and " : ", ") : ""}$${name(x)}$`).join("");
      says.innerHTML = inline(`$L(${p}, ${q})$ is the same space as ${list(joined, (x) => `L(${p}, ${x})`)}. The squares exclude ${out.length ? list(out) : "nothing"}.${open.length ? ` For ${list(open)} neither says anything.` : ""}`);
    };
    build();
  },

  knot(box) {
    const { crossings, arcs } = X.drawing();
    let n = 3, value = [0, 0, 0, 0];
    const says = line();
    box.append(caption("Press the number of an arc to change it. A crossing turns gold if twice its upper number is the sum of its two lower ones, modulo $n$."), choice([3, 4, 5, 6, 7].map((v) => [v, `$n = ${v}$`]), n, (v) => ((n = v), (value = value.map((x) => x % n)), draw())), says);
    const svg = working(box, "-3.5 -3.4 7 6.8", "A knot with four crossings");
    const marks = crossings.map(({ at: [x, y] }) => S("circle", { cx: round(x), cy: round(-y), r: 0.42 }, svg));
    const way = (list) => list.map(([x, y]) => `${x.toFixed(3)},${(-y).toFixed(3)}`).join(" ");
    arcs.forEach((a, i) => S("polyline", { points: way(a.points), class: `arc arc--${i}` }, svg));
    const nodes = arcs.map((a, i) => {
      const g = group(svg);
      S("circle", { cx: round(a.label[0]), cy: round(-a.label[1]), r: 0.34 }, g);
      const text = S("text", { x: round(a.label[0]), y: round(-a.label[1] + 0.13) }, g);
      press(g, "", () => ((value[i] = (value[i] + 1) % n), draw()));
      return [g, text];
    });
    const draw = () => {
      const good = crossings.map((c) => X.fits(value, n, [c.upper, ...c.lower])), same = value.every((v) => v === value[0]);
      marks.forEach((m, i) => m.setAttribute("class", `spot${good[i] ? " spot--good" : ""}`));
      nodes.forEach(([g, text], i) => {
        text.textContent = value[i];
        g.setAttribute("class", `press value value--${i}`);
        g.setAttribute("aria-label", `Arc ${"abcd"[i]}: ${value[i]}`);
      });
      const k = good.filter(Boolean).length;
      says.textContent = k < 4 ? `${k} of the four crossings ${k === 1 ? "fits" : "fit"}.` : same ? "All four fit, but only because all numbers are the same. That works for every drawing." : "All four fit, and the numbers are not all the same.";
    };
    draw();
  },
};
