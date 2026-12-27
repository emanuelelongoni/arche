// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const names = "ABCDEFGHIJ";
const list = (a) => (a.length < 2 ? a.join("") : `${a.slice(0, -1).join(", ")} and ${a.at(-1)}`);
const wish = (w) => `${names[Math.abs(w) - 1]} ${w > 0 ? "comes" : "stays away"}`;
/** An arrow head at (x, y) that points along the angle t. */
const head = (parent, x, y, t, r, cls) => S("polygon", { points: [0, 2.6, -2.6].map((d) => `${x + r * Math.cos(t + d)},${y + r * Math.sin(t + d)}`).join(" "), class: cls }, parent);

export const pieces = {
  dominoes(box) {
    let key = "one", row = [], used = [], count = false;
    const strip = el('<div class="domino-row"></div>'), hand = el('<div class="domino-box"></div>'), says = line();
    const face = ([a, b]) => `<b>${a}</b><b>${b}</b>`;
    const start = () => ((row = []), (used = []), (count = false), draw());
    const draw = (why) => {
      const all = X.boxes[key];
      strip.replaceChildren(...all.map((_, i) => el(row[i] ? `<span class="domino">${face(row[i])}</span>` : '<span class="domino gap"></span>')));
      [...hand.children].forEach((b, i) => {
        b.innerHTML = face(all[i]);
        b.disabled = used.some((u) => u.i === i);
        b.setAttribute("aria-label", `Domino ${all[i][0]}, ${all[i][1]}`);
      });
      const left = all.length - used.length;
      says.textContent = count
        ? `How often each number occurs in the box: ${Object.entries(X.halves(all)).map(([x, n]) => `${x} occurs ${n} times`).join(", ")}.`
        : why ?? (left ? `${left} ${left === 1 ? "domino is" : "dominoes are"} still in the box.` : "All dominoes lie in one row.");
      tools.children[0].disabled = !used.length;
    };
    for (let i = 0; i < X.boxes.one.length; i++) {
      const b = el('<button type="button" class="domino"></button>');
      b.addEventListener("click", () => {
        count = false;
        const d = X.boxes[key][i], next = X.put(row, d);
        if (!next) return draw(`This one fits at neither end. The row begins with ${row[0][0]} and ends with ${row.at(-1)[1]}.`);
        used.push({ i, before: row });
        row = next;
        draw();
      });
      hand.append(b);
    }
    const tools = buttons([["Take back the last one", () => ((count = false), (row = used.pop()?.before ?? []), draw())], ["Begin again", start], ["Count the numbers", () => ((count = !count), draw())]]);
    box.append(choice([["one", "First box"], ["two", "Second box"], ["three", "Third box"]], key, (k) => ((key = k), start())), strip, hand, says, tools);
    draw();
  },

  guests(box) {
    const ring = (order) => order.reduce((at, p, i) => ((at[p] = [170 * Math.sin((i * Math.PI) / 5), -170 * Math.cos((i * Math.PI) / 5)]), at), []);
    const star = Array.from({ length: 10 }, (_, i) => { const r = i < 5 ? 172 : 86, t = ((i % 5) * 2 * Math.PI) / 5; return [r * Math.sin(t), -r * Math.cos(t)]; });
    const where = {
      one: star,
      two: ring([4, 0, 5, 1, 7, 2, 8, 3, 6, 9]),
      three: [[-175, -105], [-120, 0], [-175, 105], [-62, 85], [-52, -70], [22, 95], [35, -20], [105, 20], [175, -75], [175, 105]],
    };
    let key = "one", way = [];
    const fig = el('<div class="guests"></div>'), svg = picture(fig, "-200 -198 400 396", "Ten guests, with a line between two who know each other"), says = line();
    const draw = (why, focus) => {
      const p = X.parties[key], at = where[key], k = X.know(p);
      svg.replaceChildren();
      for (const [a, b] of p.lines) S("line", { x1: at[a][0], y1: at[a][1], x2: at[b][0], y2: at[b][1], class: "knows" }, svg);
      for (let i = 1; i < way.length; i++) S("line", { x1: at[way[i - 1]][0], y1: at[way[i - 1]][1], x2: at[way[i]][0], y2: at[way[i]][1], class: "stands" }, svg);
      at.forEach(([x, y], i) => {
        const n = way.indexOf(i), g = group(svg, { "data-at": i });
        S("circle", { cx: x, cy: y, r: 21, class: n < 0 ? "who" : n === way.length - 1 ? "who last" : "who in" }, g);
        S("text", { x, y: y + 1 }, g).textContent = n < 0 ? names[i] : n + 1;
        press(g, n < 0 ? `Guest ${names[i]}` : `Guest ${names[i]}, place ${n + 1}`, () => {
          const last = way.at(-1);
          if (n >= 0 && n === way.length - 1) return way.pop(), draw(undefined, i);
          if (n >= 0) return draw(`${names[i]} already stands in the row.`, i);
          if (last !== undefined && !k[last][i]) return draw(`${names[last]} and ${names[i]} do not know each other.`, i);
          way.push(i);
          draw(undefined, i);
        });
      });
      const last = way.at(-1), stuck = way.length && way.length < 10 && !k[last].some((v, y) => v && !way.includes(y));
      says.textContent = why ?? (way.length === 10 ? `All stand in one row: ${way.map((i) => names[i]).join(" ")}.` : stuck ? `${names[last]} knows nobody among the ${10 - way.length} who are left over.` : way.length ? `${way.map((i) => names[i]).join(" ")}, and ${10 - way.length} are left.` : "Who stands at the left end?");
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`)?.focus();
    };
    const start = () => ((way = []), draw());
    box.append(choice([["one", "First party"], ["two", "Second party"], ["three", "Third party"]], key, (k) => ((key = k), start())), fig, says, buttons([["Take back the last one", () => (way.pop(), draw())], ["Begin again", start]]));
    draw();
  },

  party(box) {
    let key = "two", mine = [];
    const row = el('<div class="invite"></div>'), sheet = el('<div class="wishes"></div>'), says = line();
    const start = () => ((mine = []), draw());
    const draw = () => {
      const all = X.cards[key], first = X.follow(all, Object.fromEntries(mine)), { is, failed } = first;
      [...row.children].forEach((b, i) => {
        const g = i + 1, own = mine.some(([x]) => x === g);
        b.className = is[g] === undefined ? "" : own ? "own" : "must";
        b.querySelector("span").textContent = is[g] === undefined ? "open" : is[g] ? "comes" : "stays away";
      });
      sheet.className = `wishes ${key}`;
      sheet.replaceChildren(...all.map((c) => {
        const glad = c.some((w) => is[Math.abs(w)] === w > 0);
        return el(`<div class="${glad ? "glad" : c.every((w) => is[Math.abs(w)] === w < 0) ? "sad" : ""}">${c.map((w) => `<span class="${is[Math.abs(w)] === undefined ? "" : is[Math.abs(w)] === w > 0 ? "yes" : "no"}">${wish(w)}</span>`).join("")}</div>`);
      }));
      const n = all.filter((c) => c.some((w) => is[Math.abs(w)] === w > 0)).length, forced = Object.keys(is).filter((g) => !mine.some(([x]) => x === +g));
      says.textContent = failed
        ? `Somebody is unhappy with all wishes. Take something back.`
        : n === all.length
          ? "All are content."
          : `${n} of ${all.length} friends are content.${forced.length ? ` ${list(forced.map((g) => `${names[g - 1]} ${is[g] ? "must come" : "must stay away"}`))}.` : mine.length ? " Nothing more follows." : ""}`;
    };
    for (let g = 1; g <= 6; g++) {
      const b = el(`<button type="button">${names[g - 1]} <span></span></button>`);
      b.addEventListener("click", () => {
        const m = mine.find(([x]) => x === g);
        if (!m) {
          // what has followed cannot be decided otherwise
          if (X.follow(X.cards[key], Object.fromEntries(mine)).is[g] === undefined) mine.push([g, true]);
        } else if (m[1]) m[1] = false;
        else mine = mine.filter((x) => x !== m);
        draw();
      });
      row.append(b);
    }
    box.append(choice([["two", "Two wishes"], ["three", "Three wishes"]], key, (k) => ((key = k), start())), row, says, sheet, buttons([["Take back the last decision", () => (mine.pop(), draw())], ["Begin again", start]]));
    draw();
  },

  jigsaw(box) {
    let a = 3, b = 2, want = 0;
    const fig = el('<div class="jigsaw"></div>'), svg = picture(fig, "0 0 640 372", "A frame with three rows of six tiles"), says = line(), Z = 90, X0 = 8, Y0 = 46;
    const dot = (x, y, v, cls, r = 6) => S("circle", { cx: x, cy: y, r, class: `${cls} ${v ? "full" : "empty"}` }, svg);
    const draw = (focus) => {
      const sheet = X.lay(a, b), n = X.below(sheet);
      svg.replaceChildren();
      sheet.forEach((row, j) => row.forEach((t, w) => {
        const x = X0 + (5 - w) * Z, y = Y0 + j * Z, m = x + Z / 2, h = y + Z / 2;
        S("rect", { x, y, width: Z, height: Z, class: "tile" }, svg);
        S("path", { d: `M${x},${y} l${Z},${Z} M${x + Z},${y} l${-Z},${Z}`, class: "seam" }, svg);
        for (const [yy, [p, q]] of [[y + 13, [t.s, t.a]], [y + Z - 13, t.down]]) dot(m - 9, yy, p, "sum"), dot(m + 9, yy, q, "one");
        for (const [xx, [p, q, r]] of [[x + Z - 13, [t.c, t.b, t.a2]], [x + 13, t.left]]) dot(xx, h - 17, p, "sum"), dot(xx, h, q, "two"), dot(xx, h + 17, r, "one");
      }));
      const turn = (i, up, x, y, v, cls, act, what) => {
        const g = group(svg, { "data-at": i });
        S("circle", { cx: x, cy: y, r: 21, class: "far" }, g);
        S("circle", { cx: x, cy: y, r: 13, class: `${cls} ${v ? "full" : "empty"}` }, g);
        press(g, `${what}, now ${v}. Change it`, () => (act(), draw(i)));
      };
      for (let i = 0; i < 3; i++) {
        turn(`a${i}`, true, X0 + (5 - i) * Z + Z / 2, 23, (a >> i) & 1, "one", () => (a ^= 1 << i), `The digit of a for ${2 ** i}`);
        turn(`b${i}`, false, X0 + 6 * Z + 28, Y0 + i * Z + Z / 2, (b >> i) & 1, "two", () => (b ^= 1 << i), `The digit of b for ${2 ** i}`);
      }
      for (let w = 0; w < 6; w++) {
        const has = (n >> w) & 1, right = !want || has === ((want >> w) & 1);
        S("text", { x: X0 + (5 - w) * Z + Z / 2, y: Y0 + 3 * Z + 28, class: right ? "digit" : "digit wrong" }, svg).textContent = want ? (want >> w) & 1 : has;
      }
      const off = [0, 1, 2, 3, 4, 5].filter((w) => ((n ^ want) >> w) & 1).length;
      says.innerHTML = inline(`Above stands $a = ${a}$, to the right $b = ${b}$, and the lowest tiles show $${n}$.${want ? (off ? ` Wanted is $${want}$. It does not fit at ${off} of the $6$ places.` : ` That is what was wanted.`) : ""}`);
      if (focus) svg.querySelector(`[data-at="${focus}"]`)?.focus();
    };
    box.append(el("<figcaption>The digits on the right side of each rim count least. The first row belongs to the last digit of b.</figcaption>"), fig, says, choice([[0, "Play freely"], [35, "35 below"], [21, "21 below"], [37, "37 below"]], want, (v) => ((want = v), draw())));
    draw();
  },

  streets(box) {
    const right = [true, true, true], cards = X.street;
    const fig = el('<div class="streets"></div>'), svgBox = el("<div></div>"), says = line();
    const top = el('<div class="street-cards"></div>'), svg = picture(svgBox, "0 0 640 404", "Three streets, one below the other, and three points above them for the cards");
    const px = (j) => 122 + 180 * j, qx = (j) => px(j) + 76, kx = (j) => px(j) + 38, sy = (g) => 128 + 104 * g, KY = 26, L = 44, R = 596;
    const draw = (focus) => {
      const got = X.reached(cards, right);
      top.replaceChildren(...cards.map((c, j) => el(`<div class="${got[j] ? "glad" : ""}">${c.map((w) => `<span class="${right[Math.abs(w) - 1] === w > 0 ? "yes" : "no"}">${wish(w)}</span>`).join("")}</div>`)));
      svg.replaceChildren();
      cards.forEach((c, j) => c.forEach((w) => {
        const g = Math.abs(w) - 1;
        for (const x of [px(j), qx(j)]) S("line", { x1: x, y1: sy(g), x2: kx(j), y2: KY, class: "maybe" }, svg);
      }));
      for (let g = 0; g < 3; g++) S("line", { x1: L, y1: sy(g), x2: R, y2: sy(g), class: "road" }, svg);
      // the walk
      const way = [];
      for (let g = 0; g < 3; g++) {
        const one = [[L, sy(g)]];
        cards.forEach((_, j) => {
          one.push([px(j), sy(g)]);
          if (got[j] && Math.abs(got[j]) - 1 === g) one.push([kx(j), KY]);
          one.push([qx(j), sy(g)]);
        });
        one.push([R, sy(g)]);
        way.push(...(right[g] ? one : one.reverse()));
      }
      S("polyline", { points: way.map((p) => p.join(",")).join(" "), class: "walk" }, svg);
      for (let g = 0; g < 3; g++) {
        const s = right[g] ? 1 : -1;
        for (const x of [83, 287 - 39, 467 - 39 + 0, 562]) head(svg, x + 7 * s, sy(g), s > 0 ? 0 : Math.PI, 12, "walkhead");
        for (const x of [L, R, ...cards.flatMap((_, j) => [px(j), qx(j)])]) S("circle", { cx: x, cy: sy(g), r: 6.5, class: "spot" }, svg);
        const b = group(svg, { "data-at": g });
        S("line", { x1: L, y1: sy(g), x2: R, y2: sy(g), class: "far" }, b);
        S("text", { x: 14, y: sy(g) + 1 }, b).textContent = names[g];
        press(b, `The street of ${names[g]}, now to the ${right[g] ? "right" : "left"}. Turn round`, () => ((right[g] = !right[g]), draw(g)));
      }
      cards.forEach((_, j) => S("circle", { cx: kx(j), cy: KY, r: 12, class: got[j] ? "card met" : "card" }, svg));
      const miss = got.filter((x) => !x).length;
      says.textContent = `${right.map((r, g) => `${names[g]} ${r ? "comes" : "stays away"}`).join(", ")}. ${miss ? `The walk cannot visit ${miss === 1 ? "one of the cards" : `${miss} of the cards`}.` : "The walk visits everything."}`;
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`)?.focus();
    };
    fig.append(top, svgBox);
    box.append(fig, says);
    draw();
  },

  guards(box) {
    const at = [[40, 150], [150, 50], [175, 160], [130, 280], [300, 45], [320, 185], [285, 305], [450, 95], [440, 255], [570, 60], [590, 210]], m = X.museum;
    let k = 6, on = new Set();
    const fig = el('<div class="guards"></div>'), svg = picture(fig, "0 0 640 350", "Eleven rooms and sixteen corridors"), says = line();
    const draw = (why, focus) => {
      svg.replaceChildren();
      const dark = m.lines.filter(([a, b]) => !on.has(a) && !on.has(b));
      for (const l of m.lines) S("line", { x1: at[l[0]][0], y1: at[l[0]][1], x2: at[l[1]][0], y2: at[l[1]][1], class: dark.includes(l) ? "corridor" : "corridor safe" }, svg);
      at.forEach(([x, y], i) => {
        const g = group(svg, { "data-at": i });
        S("circle", { cx: x, cy: y, r: 26, class: "far" }, g);
        S("circle", { cx: x, cy: y, r: 18, class: on.has(i) ? "room on" : "room" }, g);
        press(g, `Room ${i + 1}, ${on.has(i) ? "with a guard" : "empty"}`, () => {
          if (!on.delete(i)) {
            if (on.size === k) return draw(`All ${k} guards are at their posts. Press one to call them back.`, i);
            on.add(i);
          }
          draw(undefined, i);
        });
      });
      says.textContent = why ?? (dark.length ? `${on.size} of ${k} guards are posted. ${dark.length} ${dark.length === 1 ? "corridor is" : "corridors are"} not guarded.` : `All corridors are guarded, with ${on.size} guards.`);
      if (focus !== undefined) svg.querySelector(`[data-at="${focus}"]`)?.focus();
    };
    box.append(
      choice([[7, "7 guards"], [6, "6 guards"], [5, "5 guards"]], k, (v) => ((k = v), (on = new Set()), draw())),
      fig,
      says,
      buttons([
        ["Go through the cases", () => {
          const r = X.post(m.lines, k);
          on = new Set(r.at ?? []);
          draw(`${r.cases} ${r.cases === 1 ? "case was" : "cases were"} looked at. ${r.at ? "This one guards everything." : `All of them fail, so ${k} guards are not enough.`}`);
        }],
        ["Begin again", () => ((on = new Set()), draw())],
      ]),
    );
    draw();
  },

  crowd(box) {
    const n = 30, chance = X.dice(2026), seen = {};
    let r = 2;
    const fig = el('<div class="crowd"></div>'), svg = picture(fig, "0 0 640 330", "How many parties succeed and how much work they are, for each number of cards"), says = line();
    const px = (r) => 50 + ((r - 1) / 7) * 560, run = () => {
      const s = (seen[r] ??= { all: 0, good: 0, back: 0 });
      for (let i = 0; i < 60; i++) {
        const q = X.search(X.drawn(n, Math.round(n * r), chance), n);
        s.all++, (s.good += !!q.is), (s.back += q.back);
      }
    };
    const draw = () => {
      if (!seen[r]) run();
      svg.replaceChildren();
      const known = Object.keys(seen).map(Number).sort((a, b) => a - b), good = (x) => 280 - 240 * (seen[x].good / seen[x].all), work = (x) => 280 - 240 * Math.min(1, seen[x].back / seen[x].all / 30);
      S("line", { x1: 50, y1: 280, x2: 610, y2: 280, class: "axis" }, svg);
      S("line", { x1: 50, y1: 40, x2: 610, y2: 40, class: "axis" }, svg);
      S("line", { x1: px(r), y1: 40, x2: px(r), y2: 280, class: "here" }, svg);
      for (let x = 1; x <= 8; x++) S("text", { x: px(x), y: 306, class: "num" }, svg).textContent = x;
      for (const [f, cls] of [[good, "glad"], [work, "work"]]) {
        S("polyline", { points: known.map((x) => `${px(x)},${f(x)}`).join(" "), class: cls }, svg);
        for (const x of known) S("circle", { cx: px(x), cy: f(x), r: 6, class: cls }, svg);
      }
      const s = seen[r];
      says.textContent = `${r} cards for each guest: ${s.good} of ${s.all} parties succeed. On average the method had to go back ${(s.back / s.all).toFixed(1)} times.`;
    };
    box.append(el('<figcaption>Below: cards for each guest. <b class="key glad">How many parties succeed</b>, <b class="key work">how often one had to go back</b>.</figcaption>'), fig, slider("Cards for each guest", 1, 8, 0.5, r, (v) => ((r = v), draw())), says, buttons([["Sixty more parties", () => (run(), draw())]]));
    draw();
  },

  doors(box) {
    const N = 32;
    let open = new Set(), told = null, star = -1;
    const grid = el('<div class="doors"></div>'), says = line();
    const word = (i) => [16, 8, 4, 2, 1].map((k) => (i & k ? "b" : "a")).join("");
    const cells = Array.from({ length: N }, (_, i) => {
      const b = el(`<button type="button">${word(i)}</button>`);
      b.addEventListener("click", () => told === null && (open.add(i), draw()));
      grid.append(b);
      return b;
    });
    const tell = (yes) => {
      told = yes;
      const shut = cells.map((_, i) => i).filter((i) => !open.has(i));
      star = !yes && shut.length ? shut[Math.floor(shut.length / 2)] : -1;
      draw();
    };
    const draw = () => {
      const left = N - open.size;
      cells.forEach((b, i) => {
        const shown = open.has(i) || told !== null;
        b.className = i === star ? "star" : shown ? "bare" : "";
        b.textContent = i === star ? "★" : shown ? "" : word(i);
        b.setAttribute("aria-label", `Door ${word(i)}${i === star ? ", a star" : shown ? ", nothing behind it" : ""}`);
      });
      [...say.children].forEach((b) => (b.disabled = told !== null));
      says.textContent =
        told === null
          ? left === N ? "32 doors are closed." : left ? `Nothing here. ${left} ${left === 1 ? "door is" : "doors are"} still closed.` : "Behind none of the doors was there a star."
          : told ? "All doors open, and there is no star." : star >= 0 ? `But there was one, behind the door ${word(star)}.` : "Right. Now you could be sure.";
    };
    const say = buttons([["I am sure: there is a star", () => tell(true)], ["I am sure: there is none", () => tell(false)]]);
    box.append(grid, says, say, buttons([["Begin again", () => ((open = new Set()), (told = null), (star = -1), draw())]]));
    draw();
  },
};
