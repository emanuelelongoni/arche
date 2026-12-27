// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const RED = 1, BLUE = 2;
const name = (c) => (c === RED ? "red" : "blue");
const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const say = (list) => (list.length < 2 ? list.join("") : `${list.slice(0, -1).join(", ")} and ${list[list.length - 1]}`);

export const pieces = {
  six(box) {
    const places = { 5: [[300, 40], [540, 205], [450, 470], [150, 470], [60, 205]], 6: [[200, 40], [420, 55], [555, 250], [410, 470], [165, 455], [45, 235]] };
    let n = 5, pen = RED, on = {};
    const svg = picture(box, "0 0 600 510", "Points with lines between them");
    svg.removeAttribute("role");
    const fills = group(svg), seen = group(svg), dots = group(svg);
    const says = line();
    const of = (i, j) => on[`${i}-${j}`] ?? 0;
    let hits = [];
    const load = () => {
      on = {};
      hits = [];
      seen.replaceChildren();
      dots.replaceChildren();
      const at = places[n];
      for (const [i, j] of X.pairs(n)) {
        const g = group(seen), ends = { x1: at[i][0], y1: at[i][1], x2: at[j][0], y2: at[j][1] };
        S("line", { ...ends, class: "reach" }, g);
        const l = S("line", { ...ends, class: "tie" }, g);
        press(g, "", () => {
          const k = `${i}-${j}`;
          on[k] = on[k] === pen ? 0 : pen;
          if (turns.querySelector("input").checked && on[k]) pick.set(pen = 3 - pen, true);
          draw();
        });
        hits.push([g, l, i, j]);
      }
      at.forEach(([x, y], i) => {
        S("circle", { cx: x, cy: y, r: 17, class: "town" }, dots);
        S("text", { x, y: y + 6, class: "town__n" }, dots).textContent = i + 1;
      });
      draw();
    };
    const draw = () => {
      for (const [g, l, i, j] of hits) {
        const c = of(i, j);
        l.setAttribute("class", `tie${c ? ` tie--${name(c)}` : ""}`);
        g.setAttribute("aria-label", `Line from ${i + 1} to ${j + 1}, ${c ? name(c) : "not drawn"}`);
      }
      const bad = X.oneColoured(n, of);
      fills.replaceChildren();
      for (const t of bad) S("polygon", { points: t.map((i) => places[n][i].join()).join(" "), class: `hit hit--${name(of(t[0], t[1]))}` }, fills);
      const left = X.pairs(n).filter(([i, j]) => !of(i, j)).length;
      const list = [RED, BLUE].map((c) => [c, bad.filter((t) => of(t[0], t[1]) === c).length]).filter(([, k]) => k).map(([c, k]) => many(k, `${name(c)} triangle`));
      says.textContent = left
        ? `${many(left, "line")} to go. ${bad.length ? `There ${bad.length === 1 ? "is" : "are"} ${say(list)}.` : "No triangle of one colour yet."}`
        : bad.length ? `All lines are drawn, with ${say(list)}. At ${X.mixed(n, of)} corners two colours meet.` : `A draw. All lines are drawn, and no triangle has one colour. At ${X.mixed(n, of)} corners two colours meet.`;
    };
    const pick = choice([[RED, "Red pen"], [BLUE, "Blue pen"]], pen, (c) => (pen = c));
    const turns = el('<label class="turns"><input type="checkbox" checked> Take turns</label>');
    box.append(
      el("<figcaption>Press between two points to draw a line. With the same pen once more it is rubbed out.</figcaption>"),
      says,
      choice([[5, "Five points"], [6, "Six points"]], n, (v) => ((n = v), load())),
      pick,
      turns,
      buttons([
        ["Let coins draw the rest", () => (X.pairs(n).forEach(([i, j]) => (on[`${i}-${j}`] ||= Math.random() < 0.5 ? RED : BLUE)), draw())],
        ["Begin again", load],
      ]),
    );
    load();
  },

  circle(box) {
    let n = 8, near = [1], show = 0;
    const svg = picture(box, "-250 -250 500 500", "People on a circle, with lines between friends");
    const side = el("<div></div>"), says = line(), row = el('<div class="buttons near" role="group" aria-label="Distances between friends"></div>');
    const at = (i) => [Math.sin((2 * Math.PI * i) / n) * 215, -Math.cos((2 * Math.PI * i) / n) * 215];
    const draw = () => {
      const got = X.circle(n, near);
      svg.replaceChildren();
      const lit = got[show];
      for (const [i, j] of X.pairs(n)) {
        const red = near.includes(X.round(n, i, j)), [a, b] = [at(i), at(j)], both = lit.includes(i) && lit.includes(j);
        if (red || both) S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: `chord chord--${red ? "red" : "blue"}${both ? " chord--lit" : ""}` }, svg);
      }
      for (let i = 0; i < n; i++) S("circle", { cx: at(i)[0], cy: at(i)[1], r: lit.includes(i) ? 15 : 11, class: `town${lit.includes(i) ? " town--lit" : ""}` }, svg);
      says.textContent = `The largest group of friends has ${got[0].length}, the largest group of strangers has ${got[1].length}. Thick lines join the group that is shown.`;
      const old = document.activeElement?.dataset?.d;
      row.replaceChildren(
        ...Array.from({ length: Math.floor(n / 2) }, (_, k) => k + 1).map((d) => {
          const b = el(`<button type="button" data-d="${d}" aria-pressed="${near.includes(d)}">${d}</button>`);
          b.addEventListener("click", () => ((near = near.includes(d) ? near.filter((x) => x !== d) : [...near, d]), draw()));
          return b;
        }),
      );
      if (old) row.querySelector(`[data-d="${old}"]`)?.focus();
      count.textContent = `${n} people`;
    };
    const count = el('<p class="count"></p>');
    side.append(
      count,
      slider("Fewer or more", 5, 18, 1, n, (v) => ((n = v), (near = near.filter((d) => d <= n / 2)), draw())),
      el('<p class="quiet">Friends are at a distance of</p>'),
      row,
      says,
      choice([[0, "Show friends"], [1, "Show strangers"]], show, (v) => ((show = v), draw())),
    );
    box.append(side);
    draw();
  },

  crowd(box) {
    const N = 255, all = Array.from({ length: N }, (_, i) => i + 1);
    let rule = "coins", rest, row, now;
    const svg = picture(box, "0 0 680 600", "A crowd of 255 people");
    const at = (v) => [20 + ((v - 1) % 17) * 40, 20 + Math.floor((v - 1) / 17) * 40];
    const dots = all.map((v) => {
      const g = group(svg);
      S("rect", { x: at(v)[0] - 20, y: at(v)[1] - 20, width: 40, height: 40, fill: "transparent" }, g);
      S("circle", { cx: at(v)[0], cy: at(v)[1], r: 13 }, g);
      S("text", { x: at(v)[0], y: at(v)[1] + 5, class: "who" }, g).textContent = v;
      g.addEventListener("click", () => !now && rest.includes(v) && take(v));
      return g;
    });
    const side = el("<div></div>"), says = line(), keep = el('<div class="buttons"></div>'), chain = el('<ol class="chain"></ol>');
    const parts = () => [rest.filter((v) => X.rules[rule](now, v)), rest.filter((v) => !X.rules[rule](now, v))];
    const take = (v) => {
      rest = rest.filter((u) => u !== v);
      now = v;
      if (!rest.length) row.push([v, 0]), (now = 0);
      draw();
    };
    const hold = (c) => {
      row.push([now, c]);
      rest = parts()[c - 1];
      now = 0;
      draw();
    };
    const draw = () => {
      const over = !now && !rest.length, reds = row.filter(([, c]) => c === RED), blues = row.filter(([, c]) => c === BLUE);
      const best = over ? [...(reds.length >= blues.length ? reds : blues), row[row.length - 1]].map(([v]) => v) : [];
      const [a] = now ? parts() : [[]];
      dots.forEach((g, i) => {
        const v = i + 1, mine = row.find(([u]) => u === v);
        g.setAttribute("class", `man${v === now ? " man--now" : best.includes(v) ? " man--best" : mine ? " man--done" : !rest.includes(v) ? " man--gone" : now ? (a.includes(v) ? " man--red" : " man--blue") : " man--in"}`);
      });
      keep.replaceChildren();
      if (now) {
        const [f, s] = parts();
        const make = (list, c, text) => {
          const b = el(`<button type="button" class="is-${name(c)}">Keep the ${list.length} ${text}</button>`);
          b.disabled = !list.length;
          b.addEventListener("click", () => (hold(c), keep.querySelector("button:not(:disabled)")?.focus()));
          keep.append(b);
        };
        make(f, RED, "friends");
        make(s, BLUE, "strangers");
      } else if (!over) {
        const b = el('<button type="button">Choose the first of them</button>');
        b.addEventListener("click", () => (take(rest[0]), keep.querySelector("button:not(:disabled)")?.focus()));
        keep.append(b);
      }
      says.textContent = now
        ? `You have chosen ${now}. Which part do you keep?`
        : over ? `Nobody is left. ${row.length > 1 ? `${say(best.map(String))} are all ${reds.length >= blues.length ? "friends" : "strangers"}. That makes ${best.length}.` : ""}`
        : `${many(rest.length, "person remains", "people remain")}. Press one of them.`;
      chain.replaceChildren(...row.map(([v, c]) => el(`<li class="${c ? `is-${name(c)}` : "is-last"}">${v}<span>${c === RED ? "friend of all later ones" : c === BLUE ? "stranger to all later ones" : "the last one"}</span></li>`)));
    };
    const fresh = () => ((rest = [...all]), (row = []), (now = 0), draw());
    side.append(
      el('<p class="quiet">Who are friends?</p>'),
      choice([["coins", "A coin has decided"], ["factor", "Numbers with a common factor"], ["tables", "Tables of 1, 2, 3, … people"]], rule, (r) => ((rule = r), fresh())),
      says,
      keep,
      chain,
      buttons([["Begin again", fresh]]),
    );
    box.append(side);
    fresh();
  },

  dots(box) {
    const W = 24, H = 16;
    let pts = [], cur = null;
    const svg = picture(box, `-1 -1 ${W + 2} ${H + 2}`, "A sheet for points. Move the mark with the arrow keys, and press Enter to place a point or take it away.");
    svg.setAttribute("tabindex", "0");
    svg.setAttribute("role", "application");
    svg.classList.add("sheet");
    const says = line();
    const act = (x, y) => {
      const i = pts.findIndex(([a, b]) => Math.hypot(a - x, b - y) < 0.9);
      if (i >= 0) pts.splice(i, 1);
      else if (pts.length < 14) pts.push([Math.round(x), Math.round(y)]);
      draw();
    };
    svg.addEventListener("click", (e) => {
      const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse());
      if (p.x < -0.5 || p.y < -0.5 || p.x > W + 0.5 || p.y > H + 0.5) return;
      cur = null;
      act(p.x, p.y);
    });
    svg.addEventListener("keydown", (e) => {
      const d = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
      if (!d && e.key !== "Enter" && e.key !== " ") return;
      e.preventDefault();
      cur ??= [W / 2, H / 2];
      if (d) cur = [Math.max(0, Math.min(W, cur[0] + d[0])), Math.max(0, Math.min(H, cur[1] + d[1]))];
      else act(...cur);
      draw();
    });
    const draw = () => {
      svg.replaceChildren();
      for (let x = 0; x <= W; x++) for (let y = 0; y <= H; y++) S("circle", { cx: x, cy: y, r: 0.05, class: "grain" }, svg);
      const row = X.inLine(pts), best = pts.length > 2 && !row ? X.convex(pts) : [];
      if (best.length > 2) S("polygon", { points: best.map((i) => pts[i].join()).join(" "), class: "fence" }, svg);
      if (row) {
        const [a, b] = row.map((i) => pts[i]).sort((p, q) => p[0] - q[0] || p[1] - q[1]).filter((_, i) => i !== 1);
        S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: "wrong" }, svg);
      }
      pts.forEach(([x, y], i) => S("circle", { cx: x, cy: y, r: 0.38, class: `spot${best.includes(i) ? " spot--on" : ""}` }, svg));
      if (cur) S("rect", { x: cur[0] - 0.6, y: cur[1] - 0.6, width: 1.2, height: 1.2, class: "cursor" }, svg);
      says.textContent = row ? "Three points lie on a line. Move one of them." : pts.length < 3 ? `${many(pts.length, "point")}.` : `${pts.length} points. The largest convex polygon has ${best.length} corners.`;
    };
    box.append(
      el("<figcaption>Press on the sheet to place a point, and press a point to take it away.</figcaption>"),
      says,
      buttons([
        ["Clear the sheet", () => ((pts = []), draw())],
        ["Show eight points without a pentagon", () => ((pts = [[1, 0], [0, 1], [-1, 0], [0, -1], [3, -1], [1, 3], [-3, 1], [-1, -3]].map(([x, y]) => [12 + 2 * x, 8 + 2 * y])), draw())],
      ]),
    );
    draw();
  },

  lists(box) {
    let c = 2, put = [], why = "";
    const show = el('<div class="lists"></div>'), says = line(), row = el('<div class="buttons"></div>');
    const list = (i) => put.map((k, x) => [k, x + 1]).filter(([k]) => k === i).map(([, x]) => x);
    const draw = () => {
      const n = put.length + 1, stop = Array.from({ length: c }, (_, i) => X.sum(list(i), n));
      show.replaceChildren(...stop.map((_, i) => el(`<div class="list"><b>List ${i + 1}</b><p>${list(i).map((x) => `<i${why && why.includes(x) && why[2] === i ? ' class="on"' : ""}>${x}</i>`).join("")}</p></div>`)));
      const end = stop.every(Boolean);
      says.textContent = why
        ? `${why[0]} + ${why[1]} = ${n}, and ${why[0] === why[1] ? `${why[0]} stands` : "both stand"} in list ${why[2] + 1}.${end ? ` There is no place for ${n} in any list. You have got to ${put.length}.` : ""}`
        : end ? `There is no place for ${n} in any list. You have got to ${put.length}.` : `Where does ${n} go?`;
      const back = document.activeElement?.parentElement === row ? [...row.children].indexOf(document.activeElement) : -1;
      row.replaceChildren(
        ...stop.map((s, i) => {
          const b = el(`<button type="button">${n} in list ${i + 1}</button>`);
          b.addEventListener("click", () => (s ? (why = [...s, i]) : (put.push(i), (why = "")), draw()));
          return b;
        }),
      );
      const b = el('<button type="button">Take one back</button>');
      b.disabled = !put.length;
      b.addEventListener("click", () => (put.pop(), (why = ""), draw()));
      row.append(b);
      if (back >= 0) row.children[Math.min(back, row.children.length - 1)].focus();
    };
    box.append(choice([[2, "Two lists"], [3, "Three lists"]], c, (v) => ((c = v), (put = []), (why = ""), draw())), show, says, row);
    draw();
  },

  aim(box) {
    let p = [RED, BLUE, BLUE, RED, RED], g = 11, last = 0;
    const svg = picture(box, "0 0 620 330", "Three blocks of five numbers below one another");
    svg.removeAttribute("role");
    const says = line(), row = el('<div class="buttons"></div>');
    const at = (b, i) => [190 + i * 88, 55 + b * 110], num = (b, i) => 5 * g * b + i + 1;
    const draw = (focus) => {
      const { u, v, w, done } = X.aim(p);
      svg.replaceChildren();
      const ray = (a, b, cls) => S("line", { x1: a[0], y1: a[1], x2: b[0], y2: b[1], class: `ray ray--${cls}` }, svg);
      if (done) ray(at(0, u), at(0, w), name(p[u]));
      else {
        if (last !== 3 - p[u]) ray(at(0, u), at(2, w), name(p[u]));
        if (last !== p[u]) ray(at(0, w), at(2, w), name(p[w]));
      }
      for (let b = 0; b < 3; b++) {
        S("text", { x: 4, y: at(b, 0)[1] + 6, class: "label" }, svg).textContent = `Block ${1 + b * g}`;
        for (let i = 0; i < 5; i++) {
          const goal = b === 2 && i === w && !done, c = b < 2 ? p[i] : goal ? last : 0;
          const n = group(svg, { class: `num${c ? ` num--${name(c)}` : goal ? " num--goal" : " num--open"}` });
          S("circle", { cx: at(b, i)[0], cy: at(b, i)[1], r: 32 }, n);
          S("text", { x: at(b, i)[0], y: at(b, i)[1] + 7 }, n).textContent = num(b, i);
          if (b < 2)
            press(n, `Place ${i + 1} of the pattern, ${name(p[i])}. Change it.`, () => {
              p[i] = 3 - p[i];
              last = 0;
              draw(b * 5 + i);
            });
        }
      }
      if (focus != null) svg.querySelectorAll(".press")[focus]?.focus();
      row.replaceChildren();
      if (!done)
        for (const c of [RED, BLUE]) {
          const b = el(`<button type="button" class="is-${name(c)}" aria-pressed="${last === c}">Make ${num(2, w)} ${name(c)}</button>`);
          b.addEventListener("click", () => ((last = last === c ? 0 : c), draw(), row.children[c - 1].focus()));
          row.append(b);
        }
      const list = (c) => (c === p[u] ? [num(0, u), num(1, v), num(2, w)] : [num(0, w), num(1, w), num(2, w)]);
      says.textContent = done
        ? `${num(0, u)}, ${num(0, v)} and ${num(0, w)} are ${name(p[u])}, with the step ${v - u}. The row is finished within the block.`
        : last ? `${say(list(last).map(String))} are ${name(last)}, with the step ${list(last)[1] - list(last)[0]}.`
        : `A red pair and a blue pair aim at ${num(2, w)}. Which colour do you give it?`;
    };
    box.append(el("<figcaption>Press a number in the first or second block to change the pattern. Both have the same one.</figcaption>"), slider("The gap", 1, 32, 1, g, (v) => ((g = v), (last = 0), draw())), says, row);
    draw();
  },

  board(box) {
    let n = 2, on;
    const field = el('<div class="boards"></div>'), says = line();
    const sign = { 0: "", 1: "×", 2: "○" }, word = { 0: "empty", 1: "a cross", 2: "a nought" };
    const draw = (focus) => {
      const hits = X.lines(n, true).filter((l) => on[l[0]] && l.every((c) => on[c] === on[l[0]]));
      const lit = new Set(hits.flat());
      field.replaceChildren(
        ...Array.from({ length: 3 ** (n - 2) }, (_, k) => {
          const b = el('<div class="nine"></div>');
          for (let i = 0; i < 9; i++) {
            const c = k * 9 + i;
            const s = el(`<button type="button" class="cell${lit.has(c) ? " cell--lit" : ""} cell--${on[c]}" aria-label="${n === 3 ? `Board ${k + 1}, ` : ""}row ${Math.floor(i / 3) + 1}, column ${(i % 3) + 1}, ${word[on[c]]}">${sign[on[c]]}</button>`);
            s.addEventListener("click", () => ((on[c] = (on[c] + 1) % 3), draw(c)));
            b.append(s);
          }
          return b;
        }),
      );
      if (focus != null) field.querySelectorAll(".cell")[focus].focus();
      const left = on.filter((v) => !v).length;
      says.textContent = `${left ? `${many(left, "cell is", "cells are")} empty. ` : ""}${hits.length ? `${many(hits.length, "line has", "lines have")} three equal signs.` : left ? "No line has three equal signs." : "A draw: the board is full, and no line has three equal signs."}`;
    };
    const load = () => ((on = Array(3 ** n).fill(0)), draw());
    box.append(
      el("<figcaption>Press a cell for a cross, again for a nought, and again to empty it. In the cube the three boards lie one above the other.</figcaption>"),
      choice([[2, "One board"], [3, "The cube"]], n, (v) => ((n = v), load())),
      field,
      says,
      buttons([["Let coins fill the rest", () => (on = on.map((v) => v || 1 + Math.floor(Math.random() * 2)), draw())], ["Begin again", load]]),
    );
    load();
  },

  digits(box) {
    const TOP = 70;
    let eq = [1, 1, 3], p = 3;
    const field = el('<div class="counts"></div>'), says = line(), key = el('<p class="key"></p>');
    const pick = el('<div class="pick eq"></div>');
    const term = (k, from, letter, label) => {
      const s = el(`<label><select aria-label="${label}">${Array.from({ length: 7 - from }, (_, i) => `<option${i + from === eq[k] ? " selected" : ""}>${i + from}</option>`).join("")}</select>${inline(`$${letter}$`)}</label>`);
      s.querySelector("select").addEventListener("change", (e) => ((eq[k] = +e.target.value), draw()));
      return s;
    };
    pick.append(term(0, 1, "x", "Coefficient of x"), el("<span>+</span>"), term(1, 0, "y", "Coefficient of y"), el("<span>=</span>"), term(2, 1, "z", "Coefficient of z"));
    const draw = () => {
      const colour = (x) => X.digit(x, p), got = X.solution(eq, colour, TOP) ?? (X.free(eq) ? X.solution(eq, colour, 1500) : null);
      key.innerHTML = `Last digit that is not 0: ${Array.from({ length: p - 1 }, (_, i) => `<i class="d${i + 1}">${i + 1}</i>`).join(" ")}`;
      field.replaceChildren(...Array.from({ length: TOP }, (_, i) => el(`<i class="d${colour(i + 1)}${got?.includes(i + 1) && (eq[1] || i + 1 !== got[1]) ? " on" : ""}">${i + 1}</i>`)));
      const [a, b, c] = eq, t = (k, v) => `${k === 1 ? "" : `${k} \\cdot `}${v}`;
      says.innerHTML = inline(
        got
          ? `$${t(a, got[0])}${b ? ` + ${t(b, got[1])}` : ""} = ${t(c, got[2])}$, and ${b ? "all three" : "both"} have the colour of the digit $${colour(got[0])}$.${X.free(eq) ? " Try the other bases too." : ""}`
          : `Among the numbers up to $${TOP}$ there is no solution of one colour.`,
      );
    };
    box.append(el("<figcaption>Choose an equation and a base.</figcaption>"), pick, choice([2, 3, 5, 7].map((v) => [v, `Base ${v}`]), p, (v) => ((p = v), draw())), key, field, says);
    draw();
  },
};
