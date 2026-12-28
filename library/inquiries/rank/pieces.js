// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, line, buttons, choice, slider, focused } from "../draw.js";
import * as X from "./math.js";

const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;
const words = ["no", "one", "two", "three", "four", "five", "six"];
/** Draw again, and give the focus back to the button in the same place. */
const keep = (box, redraw) => {
  const all = () => [...box.querySelectorAll("button")], at = all().indexOf(focused(box));
  redraw();
  if (at >= 0) all()[at]?.focus({ preventScroll: true });
};
/** A table of buttons with `n` columns. `cells` are [text, name, class, action or null]. */
const grid = (n, cls, cells) => {
  const g = el(`<div class="rk-grid ${cls}" style="--n:${n}"></div>`);
  for (const [text, name, c, act, pressed] of cells) {
    const b = el(act ? '<button type="button"></button>' : "<span></span>");
    b.className = `rk-cell ${c}`;
    b.innerHTML = inline(text);
    if (act) {
      b.setAttribute("aria-label", name);
      if (pressed != null) b.setAttribute("aria-pressed", pressed);
      b.addEventListener("click", act);
    }
    g.append(b);
  }
  return g;
};
const show = ([a, b]) => (b === 1 ? String(a).replace("-", "−") : `$${a < 0 ? "-" : ""}\\frac{${Math.abs(a)}}{${b}}$`);

export const pieces = {
  coffee(box) {
    const { u, v } = X.coffee, says = line(), place = el('<div class="rk-place"></div>');
    let seen = [], wasted = 0;
    const look = (i, j) => {
      if (X.known(seen, i, j)) wasted++;
      seen.push(`${i} ${j}`);
      keep(box, draw);
    };
    const draw = () => {
      let all = 0;
      const cells = u.flatMap((a, i) => v.map((b, j) => {
        const s = seen.includes(`${i} ${j}`), k = X.known(seen, i, j);
        all += k;
        return [k ? String(a * b) : "", `Row ${i + 1}, column ${j + 1}${k ? `: ${a * b}` : ""}`, s ? "rk-seen" : k ? "rk-known" : "rk-stain", s ? null : () => look(i, j)];
      }));
      place.replaceChildren(grid(5, "rk-coffee", cells));
      const n = seen.length;
      says.textContent = n === 0 ? "Nothing is known." : all === 20 ? `All twenty places are known, and you have looked at ${n}.${wasted ? ` ${wasted === 1 ? "One look was" : `${wasted} looks were`} wasted.` : " None was wasted."}` : `You have looked at ${many(n, "place", "places")}, and ${all} of the 20 ${all === 1 ? "is" : "are"} known.${wasted ? ` ${wasted === 1 ? "One look was" : `${wasted} looks were`} wasted.` : ""}`;
    };
    box.append(says, place, buttons([["Begin again", () => ((seen = []), (wasted = 0), draw())]]));
    draw();
  },

  strip(box) {
    let key = "sum", rows = X.tables.sum.rows, n = 0;
    const says = line(), place = el('<div class="rk-place"></div>');
    const draw = () => {
      const done = X.empty(rows);
      place.replaceChildren(grid(4, "rk-strip", rows.flatMap((r, i) => r.map((x, j) => [show(x), `Row ${i + 1}, column ${j + 1}: ${x[0]}${x[1] === 1 ? "" : ` over ${x[1]}`}`, x[0] ? "" : "rk-zero", x[0] ? () => ((rows = X.strip(rows, i, j)), n++, keep(box, draw)) : null]))));
      says.textContent = done ? `Only zeros are left, after ${many(n, "press", "presses")}.` : n ? `${many(n, "press", "presses")} so far.` : "Press a number that is not 0.";
    };
    const load = (k) => ((key = k), (rows = X.tables[k].rows), (n = 0), draw());
    box.append(says, place, buttons([["Begin again", () => load(key)]]), choice(Object.entries(X.tables).map(([k, t]) => [k, t.name]), key, load));
    draw();
  },

  clubs(box) {
    const P = ["Ann", "Bo", "Cy", "Di", "Ed", "Flo"], MOST = 8;
    let clubs = [[1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 1, 0]];
    const says = line(), place = el('<div class="rk-place"></div>');
    const draw = () => {
      const bad = X.broken(clubs), wrong = new Set(bad ? (bad.pair ?? [bad.size]) : []);
      const cells = [["", "", "rk-head", null], ...P.map((p) => [p, p, "rk-head", null])];
      for (let i = 0; i < MOST; i++) {
        const c = clubs[i];
        cells.push([c ? `Club ${i + 1}` : "", "", `rk-head${wrong.has(i) ? " rk-wrong" : ""}`, null]);
        P.forEach((p, j) => cells.push(c ? ["", `${p} in club ${i + 1}`, c[j] ? "rk-in" : "", () => ((c[j] ^= 1), keep(box, draw)), !!c[j]] : ["", "", "rk-none", null]));
      }
      place.replaceChildren(grid(7, "rk-clubs", cells));
      const n = clubs.length;
      says.textContent = bad ? (bad.pair ? `Clubs ${bad.pair[0] + 1} and ${bad.pair[1] + 1} share ${many(X.shared(clubs[bad.pair[0]], clubs[bad.pair[1]]), "member", "members")}. That is odd.` : `Club ${bad.size + 1} has ${many(X.shared(clubs[bad.size], clubs[bad.size]), "member", "members")}. That is even.`) : `${many(n, "club keeps", "clubs keep")} the rules.`;
      row.children[0].disabled = n === MOST;
      row.children[1].disabled = n === 0;
    };
    const row = buttons([["One more club", () => (clubs.push([0, 0, 0, 0, 0, 0]), draw())], ["Close the last one", () => (clubs.pop(), draw())]]);
    box.append(says, row, place);
    draw();
  },

  lamps(box) {
    let n = 5, pressed, goal, drawing = false, mark = null, note = "";
    const says = line(), place = el('<div class="rk-place"></div>');
    const all = () => Array(n * n).fill(1);
    const same = (a, b) => a.every((x, i) => x === b[i]);
    const reset = (g) => ((pressed = Array(n * n).fill(0)), (goal = g), (mark = null), (note = ""), draw());
    const press = (k) => {
      if (drawing) goal[k] ^= 1;
      else pressed[k] ^= 1;
      mark = null;
      note = "";
      keep(box, draw);
    };
    const draw = () => {
      const on = X.light(n, pressed), left = on.filter((x, i) => x !== goal[i]).length;
      place.replaceChildren(grid(n, `rk-lamps${n > 5 ? " rk-lamps--many" : ""}`, (drawing ? goal : on).map((x, k) => ["", `Lamp ${k + 1}, ${x ? "on" : "off"}`, `${x ? "rk-on" : "rk-off"}${mark?.[k] ? " rk-mark" : ""}${!drawing && x !== goal[k] ? " rk-want" : ""}`, () => press(k)])));
      says.textContent = note || (drawing ? "Draw the pattern that you want. Then press “Draw” again and try to reach it." : left ? `${many(left, "lamp is", "lamps are")} not yet as ${same(goal, all()) ? "you want them, all on" : "in your pattern"}. A dot marks each of them.` : "Reached.");
      tools.children[0].setAttribute("aria-pressed", drawing);
    };
    let turn = 0;
    const silent = () => {
      const { silent: s } = X.solve(n, all());
      if (!s.length) return (mark = null), (note = "In this square only the empty choice is silent. So every pattern can be reached."), draw();
      // go through all mixtures except the empty one
      const total = 2 ** s.length - 1;
      turn = (turn % total) + 1;
      mark = Array(n * n).fill(0);
      s.forEach((q, i) => (turn >> i) & 1 && q.forEach((x, k) => (mark[k] ^= x)));
      note = `The rings are silent choice ${turn} of ${total}. It has ${mark.filter(Boolean).length} buttons, and ${mark.filter((x, k) => x && goal[k]).length} of them are lamps that you want on.`;
      draw();
    };
    const help = () => {
      const { x } = X.solve(n, goal);
      drawing = false;
      mark = x && x.map((v, k) => v ^ pressed[k]);
      note = x ? (mark.some(Boolean) ? "Press each lamp with a ring once." : "Reached.") : "This pattern cannot be reached.";
      draw();
    };
    const tools = buttons([["Draw", () => ((drawing = !drawing), drawing ? ((goal = Array(n * n).fill(0)), (pressed = Array(n * n).fill(0))) : 0, (mark = null), (note = ""), draw())], ["A silent choice", () => ((drawing = false), silent())], ["Is it possible?", help], ["All dark, all wanted", () => ((drawing = false), reset(all()))]]);
    box.append(says, place, tools, choice([[3, "3 by 3"], [4, "4 by 4"], [5, "5 by 5"], [6, "6 by 6"]], n, (k) => ((n = k), (drawing = false), (turn = 0), reset(all()))));
    reset(all());
  },

  picture(box) {
    const A = X.scene(), P = X.parts(A), n = X.SIDE, says = line(), bars = el('<div class="rk-bars" aria-hidden="true"></div>');
    let k = 1;
    const cv = el(`<canvas width="${n}" height="${n}" class="rk-canvas" role="img" aria-label="The picture made of the first product tables"></canvas>`), ctx = cv.getContext("2d"), img = ctx.createImageData(n, n);
    P.forEach((p) => bars.append(el(`<i style="height:${(100 * p.size) / P[0].size}%"></i>`)));
    const draw = () => {
      let worst = 0;
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
        let x = 0;
        for (let t = 0; t < k; t++) x += P[t].left[i] * P[t].right[j];
        worst = Math.max(worst, Math.abs(x - A[i][j]));
        const g = Math.round(255 * Math.max(0, Math.min(1, x)));
        img.data.set([g, g, g, 255], 4 * (i * n + j));
      }
      ctx.putImageData(img, 0, 0);
      [...bars.children].forEach((b, i) => b.classList.toggle("rk-used", i < k));
      const next = k < n ? P[k].size : 0;
      says.textContent = `${many(k, "product table", "product tables")}, that is ${(2 * n * k).toLocaleString("en")} numbers for ${(n * n).toLocaleString("en")} spots. The stretch of what is missing is about ${next < 5e-4 ? "0" : next.toPrecision(2)}, and the worst spot is wrong by about ${worst < 5e-4 ? "0" : worst.toFixed(2)}, where black is 0 and white is 1.`;
    };
    const side = el("<div></div>");
    side.append(slider("Terms", 1, n, 1, k, (v) => ((k = v), draw())), says, bars, el('<p class="quiet">The bars show the sizes of all terms, the largest first. Those in use are dark.</p>'));
    box.append(cv, side);
    draw();
  },

  talk(box) {
    let key = "equal", tree, at, yes;
    const says = line(), place = el('<div class="rk-place"></div>');
    const leaves = (t) => (t.kids ? t.kids.flatMap(leaves) : [t]);
    const q = () => X.questions[key];
    const next = () => leaves(tree).find((b) => !X.plain(q().f, b)) ?? null;
    const load = (k) => {
      key = k;
      const all = [...Array(q().size).keys()];
      tree = { rows: all, cols: all, depth: 0 };
      at = tree;
      yes = { side: "rows", set: new Set() };
      draw();
    };
    const pick = (side, v) => {
      if (yes.side !== side) yes = { side, set: new Set() };
      yes.set.has(v) ? yes.set.delete(v) : yes.set.add(v);
      keep(box, draw);
    };
    const say = () => {
      const { side, set } = yes, a = at[side].filter((v) => set.has(v)), b = at[side].filter((v) => !set.has(v));
      at.kids = [a, b].map((l) => ({ ...at, kids: null, [side]: l, depth: at.depth + 1 }));
      at = next();
      yes = { side: "rows", set: new Set() };
      draw();
    };
    const label = (v) => (key === "common" ? ["∅", "{1}", "{2}", "{1,2}"][v] : String(v + 1));
    const draw = () => {
      const n = q().size, all = [...Array(n).keys()], L = leaves(tree), of = (x, y) => L.findIndex((b) => b.rows.includes(x) && b.cols.includes(y));
      const cells = [["", "", "rk-head", null]];
      const head = (side, v) => [label(v), `${side === "rows" ? "Row" : "Column"} ${label(v)}, yes`, `rk-name${at && at[side].includes(v) ? "" : " rk-out"}`, at && at[side].includes(v) ? () => pick(side, v) : null, yes.side === side && yes.set.has(v)];
      all.forEach((y) => cells.push(head("cols", y)));
      all.forEach((x) => {
        cells.push(head("rows", x));
        all.forEach((y) => cells.push([String(q().f(x, y)), "", `rk-ans rk-block${of(x, y) % 6}${at && at.rows.includes(x) && at.cols.includes(y) ? " rk-now" : ""}`, null]));
      });
      place.replaceChildren(grid(n + 1, "rk-talk", cells));
      const worst = Math.max(...L.map((b) => b.depth)), can = at && yes.set.size && yes.set.size < at[yes.side].length;
      tools.children[0].disabled = !can;
      says.textContent = at ? `${many(worst, "bit", "bits")} so far in the longest conversation. The block with the frame still has both answers. ${can ? `${yes.side === "rows" ? "You say" : "I say"} yes for ${[...yes.set].sort().map(label).join(" and ")}, and no for the rest of the block.` : "Choose some of its rows or some of its columns, but not all."}` : `Every block has one answer. The longest conversation has ${many(worst, "bit", "bits")}, and there are ${L.length} blocks.`;
    };
    const tools = buttons([["Say it", say], ["Begin again", () => load(key)]]);
    box.append(says, place, tools, choice(Object.entries(X.questions).map(([k, v]) => [k, v.name]), key, load));
    load(key);
  },

  multiply(box) {
    let key = "complex", lines;
    const says = line(), place = el("<div></div>");
    const STEPS = [0, 1, -1], usual = () => [[1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 0, 1], [0, 1, 1, 0]];
    const sign = (x) => (x < 0 ? "−1" : String(x));
    const draw = () => {
      place.replaceChildren(...lines.map((l, i) => {
        const row = el('<div class="rk-line"></div>');
        ["a", "b", "c", "d"].forEach((c, j) => {
          const b = el(`<button type="button" class="rk-coef">${sign(l[j])}</button>`);
          b.setAttribute("aria-label", `Line ${i + 1}, multiple of ${c}: ${sign(l[j])}`);
          b.addEventListener("click", () => ((l[j] = STEPS[(STEPS.indexOf(l[j]) + 1) % 3]), keep(box, draw)));
          row.append(...(j === 0 || j === 2 ? [el('<span class="rk-par">(</span>')] : [el("<span>+</span>")]), b, el(`<i>${c}</i>`), ...(j === 1 || j === 3 ? [el('<span class="rk-par">)</span>')] : []));
        });
        return row;
      }));
      const P = lines.map(X.product), w = X.wanted[key];
      says.innerHTML = w.results.map((r, k) => {
        const m = X.mix(P, r);
        if (!m) return `${w.says[k]} cannot be put together from ${lines.length === 1 ? "this line" : "these lines"}.`;
        const t = m.map(([a, b], i) => (a ? `${a < 0 ? "−" : "+"} ${Math.abs(a) === b ? "" : b === 1 ? `${Math.abs(a)} times ` : `${Math.abs(a)}/${b} times `}line ${i + 1}` : "")).filter(Boolean).join(" ").replace(/^\+ /, "");
        return `${w.says[k]} is ${t}.`;
      }).map(inline).join("<br>");
      tools.children[0].disabled = lines.length === 1;
      tools.children[1].disabled = lines.length === 4;
    };
    const tools = buttons([["One line less", () => (lines.pop(), draw())], ["One line more", () => (lines.push([0, 0, 0, 0]), draw())], ["The usual way", () => ((lines = usual()), draw())]]);
    const load = (k) => ((key = k), (lines = usual()), draw());
    place.className = "rk-lines";
    box.append(says, place, tools, choice(Object.entries(X.wanted).map(([k, v]) => [k, v.name]), key, load));
    load(key);
  },
};
