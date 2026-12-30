// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
/** Words with powers: what stands between two ^ is written higher and smaller. */
const powers = (parent, [x, y], cls, words) => {
  const t = S("text", { x, y, class: cls }, parent);
  words.split("^").forEach((w, i) => w && (S("tspan", i % 2 ? { dy: -8, class: "up" } : i ? { dy: 8 } : {}, t).textContent = w));
};
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
const keep = (svg, draw) => {
  const f = svg.contains(focused(svg)) && focused(svg).dataset.at;
  draw();
  if (f) (svg.querySelector(`[data-at="${f}"]`) ?? svg.querySelector(".press"))?.focus({ preventScroll: true });
};
const times = (k, one, more = `${one}s`) => `${k} ${k === 1 ? one : more}`;
const log = () => el('<p class="log" aria-live="polite"></p>');
const ring = (n, [x, y], r) => Array.from({ length: n }, (_, i) => [x + r * Math.sin((2 * Math.PI * i) / n), y - r * Math.cos((2 * Math.PI * i) / n)].map((v) => +v.toFixed(1)));
/** A bar for each entry [name, number], the number written at its end. */
const bars = (svg, list, y, wide, show) => {
  const most = Math.max(1, ...list.map((l) => l[1]));
  list.forEach(([name, k], i) => {
    text(svg, [0, y + 28 + i * 46], "bar__name", name);
    S("rect", { x: 170, y: y + 4 + i * 46, width: ((wide - 290) * k) / most, height: 32, rx: 5, class: "bar" }, svg);
    text(svg, [180 + ((wide - 290) * k) / most, y + 29 + i * 46], "bar__num", show(k));
  });
};

export const pieces = {
  towns(box) {
    const svg = picture(box, "0 0 640 440", "Five towns and four roads, and how often each shape has come"), says = line(), at = ring(5, [320, 145], 118);
    let roads, count;
    const start = () => ((roads = X.network(5)), (count = { star: 0, chain: 0, fork: 0 }), count[X.shapeOf5(roads)]++);
    const more = (k) => () => {
      for (let i = 0; i < k; i++) count[X.shapeOf5((roads = X.network(5)))]++;
      draw();
    };
    const draw = () => {
      svg.replaceChildren();
      for (const [a, b] of roads) seg(svg, at[a], at[b], "road");
      at.forEach((p, i) => (S("circle", { cx: p[0], cy: p[1], r: 21, class: "town" }, svg), text(svg, [p[0], p[1] + 8], "town__name", "ABCDE"[i])));
      bars(svg, Object.entries(count), 296, 640, (k) => k);
      says.textContent = `This network is a ${X.shapeOf5(roads)}. ${times(count.star + count.chain + count.fork, "network has", "networks have")} come.`;
    };
    box.append(side(says, buttons([["One more", more(1)], ["A hundred more", more(100)], ["Begin again", () => (start(), draw())]])));
    start(), draw();
  },

  names(box) {
    const svg = picture(box, "0 0 640 300", "Five points joined by four lines, with a name on each"), says = line(), l = log();
    let kind = "fork", names, held, seen, last;
    const start = () => ((names = [0, 1, 2, 3, 4]), (held = -1), (last = ""), (seen = new Set([net()])));
    const net = () => X.named(X.shapes5[kind].roads, names.map((i) => i + 1));
    const draw = () => {
      svg.replaceChildren();
      const { roads, at } = X.shapes5[kind];
      for (const [a, b] of roads) seg(svg, at[a], at[b], "road");
      at.forEach((p, i) => {
        const g = S("g", { "data-at": i }, svg);
        S("circle", { cx: p[0], cy: p[1], r: 32, class: `tag ${held === i ? "tag--held" : ""}` }, g);
        text(g, [p[0], p[1] + 11], `tag__name ${held === i ? "tag__name--held" : ""}`, names[i] + 1);
        press(g, `Name ${names[i] + 1}`, () => {
          if (held < 0) held = i;
          else if (held === i) held = -1;
          else {
            const before = net();
            [names[held], names[i]] = [names[i], names[held]];
            last = net() === before ? "The roads are the same as before." : "This is another network.";
            seen.add(net());
            held = -1;
          }
          keep(svg, draw);
        });
      });
      says.textContent = held >= 0 ? `${names[held] + 1} changes places with which name?` : last || "Press two names, one after the other.";
      l.textContent = `Roads: ${net()}. ${times(seen.size, "network", "different networks")} so far.`;
    };
    box.append(side(says, l, choice([["fork", "Fork"], ["chain", "Chain"], ["star", "Star"]], kind, (k) => ((kind = k), start(), draw()))));
    start(), draw();
  },

  shapes(box) {
    const svg = picture(box, "0 0 640 420", "Four points with lines between them, and the shapes that are on the scales"), says = line(), l = log();
    const at = [[150, 40], [40, 235], [260, 235], [150, 160]], pairs = X.pairs(4);
    const ten = X.ten;
    let on = [], found = [...ten], word = "";
    const small = (lines, i) => {
      const x = 330 + (i % 4) * 78, y = 14 + Math.floor(i / 4) * 134, p = at.map(([a, b]) => [x + a * 0.24, y + b * 0.24]);
      for (const [a, b] of lines) seg(svg, p[a], p[b], "thin");
      p.forEach(([a, b]) => S("circle", { cx: a, cy: b, r: 5, class: "dot" }, svg));
      text(svg, [x + 36, y + 92], "weight", `1/${X.symmetries(4, lines)}`);
    };
    const draw = () => {
      svg.replaceChildren();
      pairs.forEach((q, i) => {
        const g = S("g", { "data-at": i }, svg), has = on.includes(i);
        seg(g, at[q[0]], at[q[1]], "hit"), S("circle", { cx: (at[q[0]][0] + at[q[1]][0]) / 2, cy: (at[q[0]][1] + at[q[1]][1]) / 2, r: 20, class: "spot" }, g), seg(g, at[q[0]], at[q[1]], has ? "road" : "gone");
        press(g, `${has ? "Take away" : "Draw"} the line ${q[0] + 1}–${q[1] + 1}`, () => ((on = has ? on.filter((j) => j !== i) : [...on, i]), (word = ""), keep(svg, draw)));
      });
      at.forEach(([x, y]) => S("circle", { cx: x, cy: y, r: 13, class: "dot" }, svg));
      found.forEach(small);
      const sum = found.reduce((s, f) => s + 24 / X.symmetries(4, f), 0);
      says.textContent = word || "Press the lines to draw or to take them away. Then weigh the shape.";
      l.textContent = `${times(found.length, "shape")} on the scales. They weigh ${sum}/24, and 64/24 are needed.`;
    };
    const weigh = () => {
      const lines = on.map((i) => pairs[i]), k = X.shapeOf4(lines);
      if (found.some((f) => X.shapeOf4(f) === k)) word = "This shape lies on the scales already.";
      else found.push(lines), (word = `A new shape. It has ${times(X.symmetries(4, lines), "symmetry", "symmetries")}.`);
      draw();
    };
    box.append(side(says, l, buttons([["Weigh this shape", weigh], ["No lines", () => ((on = []), (word = ""), draw())], ["The ten again", () => ((found = [...ten]), (word = ""), draw())], ["Empty the scales", () => ((found = []), (word = ""), draw())]])));
    draw();
  },

  coin(box) {
    const svg = picture(box, "0 0 640 310", "A drawing made by tossing coins"), says = line(), l = log();
    let n = 4, lines, all, none, sum;
    const one = () => {
      const s = X.symmetries(n, (lines = X.tossed(n)));
      all++, (sum += s), (none += s === 1);
      return s;
    };
    const draw = (s) => {
      svg.replaceChildren();
      const at = ring(n, [320, 155], 130);
      for (const [a, b] of lines) seg(svg, at[a], at[b], "road");
      at.forEach(([x, y]) => S("circle", { cx: x, cy: y, r: 12, class: "dot" }, svg));
      says.textContent = `${n} points. This drawing has ${times(s, "symmetry", "symmetries")}, to change nothing included.`;
      l.textContent = `${times(all, "drawing")}. Without another symmetry: ${none}. Symmetries on average: ${(sum / all).toFixed(2)}.`;
    };
    const start = () => ((all = none = sum = 0), draw(one()));
    const many = () => {
      let s;
      for (let i = 0; i < 100; i++) s = one();
      draw(s);
    };
    box.append(side(says, l, slider("points", 2, 14, 1, n, (v) => ((n = v), start())), buttons([["One more", () => draw(one())], ["A hundred more", many]])));
    start();
  },

  tables(box) {
    const svg = picture(box, "0 0 660 440", "Twenty-four small tables, each with sixteen coloured squares"), says = line(), all = X.orders([0, 1, 2, 3]);
    let kind = "clock", lit = -1;
    const draw = () => {
      svg.replaceChildren();
      const t = all.map((o) => X.tableOf(kind, o)), same = (i) => lit >= 0 && t[i].join() === t[lit].join();
      t.forEach((table, i) => {
        const x = 11 + (i % 6) * 110, y = 11 + Math.floor(i / 6) * 110, g = S("g", { "data-at": i }, svg);
        S("rect", { x: x - 7, y: y - 7, width: 102, height: 102, rx: 6, class: `frame ${same(i) ? "frame--lit" : ""}` }, g);
        table.forEach((c, j) => S("rect", { x: x + (j % 4) * 22, y: y + Math.floor(j / 4) * 22, width: 21, height: 21, class: `ink${c}` }, g));
        press(g, `Table ${i + 1}${lit >= 0 && lit !== i && same(i) ? ", the same as the one pressed" : ""}`, () => ((lit = lit === i ? -1 : i), keep(svg, draw)));
      });
      says.textContent = lit < 0 ? "Press a table." : `This table occurs ${times(t.filter((_, i) => same(i)).length, "time")} among the 24.`;
    };
    box.append(side(says, choice([["clock", "$\\mathbb Z/4$"], ["rectangle", "$\\mathbb Z/2 \\times \\mathbb Z/2$"]], kind, (k) => ((kind = k), (lit = -1), draw()))));
    draw();
  },

  paper(box) {
    const w = 13, h = 9, svg = picture(box, `0 0 ${w * 50} ${h * 50}`, "Squared paper in which each square has a colour"), says = line(), l = log(), pick = el("<div></div>"), finds = el('<div class="finds" role="img"></div>');
    let kind = "3", a = [1], b = [0], bare = false, found = {};
    const label = (e) => e.join("");
    const draw = () => {
      svg.replaceChildren();
      const mods = X.papers[kind], list = X.elements(mods), used = X.allUsed(mods, a, b);
      let middle;
      for (let i = 0; i < w * h; i++) {
        const x = (i % w) - (w - 1) / 2, y = (h - 1) / 2 - Math.floor(i / w), c = X.colour(mods, a, b, x, y);
        S("rect", { x: (i % w) * 50, y: Math.floor(i / w) * 50, width: 49, height: 49, class: bare ? (c ? "plain" : "ink0") : `ink${c}` }, svg);
        if (x === 0 && y === 0) middle = i;
        if (!bare) text(svg, [(i % w) * 50 + 25, Math.floor(i / w) * 50 + 34], `ink__name ${c === 0 || c === 3 ? "ink__name--light" : ""}`, label(list[c]));
      }
      S("rect", { x: (middle % w) * 50 + 2, y: Math.floor(middle / w) * 50 + 2, width: 45, height: 45, class: "middle" }, svg);
      const n = list.length, set = (found[n] ??= new Set()), now = X.pattern(mods, a, b), fresh = used && !set.has(now);
      if (used) set.add(now);
      says.textContent = used ? `All ${n} colours are used, and this pattern ${fresh ? "is new" : "was there before"}.${bare ? " Marked are the squares that have the colour of the middle." : ""}` : `Not all ${n} colours occur.`;
      l.textContent = `Different patterns with ${n} colours so far: ${set.size}.`;
      finds.setAttribute("aria-label", l.textContent);
      finds.replaceChildren(...[...set].map((f) => el(`<svg viewBox="0 0 80 80" style="width:56px;height:56px;margin:0" class="${f === now ? "now" : ""}">${Array.from({ length: 64 }, (_, i) => (f[(Math.floor(i / 8) % n) * n + ((i % 8) % n)] === "1" ? `<rect x="${(i % 8) * 10}" y="${70 - 10 * Math.floor(i / 8)}" width="10" height="10"/>` : "")).join("")}</svg>`)));
    };
    const ask = () => {
      const list = X.elements(X.papers[kind]).map((e) => [label(e), label(e)]), row = (word, now, act) => {
        const d = el(`<div><p class="which">${word}</p></div>`);
        d.append(choice(list, label(now), (v) => (act([...v].map(Number)), draw())));
        return d;
      };
      pick.replaceChildren(row("One step to the right adds", a, (v) => (a = v)), row("One step up adds", b, (v) => (b = v)));
    };
    const show = buttons([["Only the middle colour", () => ((bare = !bare), show.firstChild.setAttribute("aria-pressed", bare), draw())]]);
    show.firstChild.setAttribute("aria-pressed", false);
    box.append(side(says, l, finds, choice([["2", "$\\mathbb Z/2$"], ["3", "$\\mathbb Z/3$"], ["4", "$\\mathbb Z/4$"], ["2×2", "$\\mathbb Z/2 \\times \\mathbb Z/2$"], ["5", "$\\mathbb Z/5$"]], kind, (k) => ((kind = k), (a = X.papers[k].map((_, i) => +(i === 0))), (b = X.papers[k].map(() => 0)), ask(), draw())), pick, show));
    ask(), draw();
  },

  rows(box) {
    const w = 13, h = 9, size = 50, svg = picture(box, `0 0 ${w * size} ${h * size}`, "Squared paper with the squares of a subgroup, and a rectangle of d columns and h rows"), says = line(), pick = el("<div></div>");
    let d = 3, t = 1, up = 2;
    const draw = () => {
      svg.replaceChildren();
      for (let i = 0; i < w * h; i++) {
        const x = (i % w) - 4, y = 6 - Math.floor(i / w), row = Math.floor(y / up), inside = (((x - row * t) % d) + d) % d === 0 && y % up === 0;
        S("rect", { x: (i % w) * size, y: Math.floor(i / w) * size, width: size - 1, height: size - 1, class: inside ? "ink0" : (Math.floor((x - row * t) / d) + row) % 2 ? "plain" : "plain2" }, svg);
      }
      for (let row = -8; row < 8; row++) for (let j = -16; j < 16; j++) S("rect", { x: (4 + row * t + j * d) * size - 0.5, y: (7 - (row + 1) * up) * size - 0.5, width: d * size, height: up * size, class: "edge" }, svg);
      S("rect", { x: 4 * size, y: (7 - up) * size, width: d * size - 1, height: up * size - 1, class: "middle" }, svg);
      const mark = (x, y, name) => text(svg, [(x + 4) * size + 24, (6 - y) * size + 32], "ink__name ink__name--light ink__name--small", name);
      mark(0, 0, "0,0"), mark(d, 0, "d,0"), mark(t, up, "t,h");
      says.textContent = `(d, 0) = (${d}, 0) and (t, h) = (${t}, ${up}). The rectangle has ${times(d * up, "square")}.`;
    };
    const ask = () => pick.replaceChildren(slider("$d$", 1, 5, 1, d, (v) => ((d = v), t >= d && (t = d - 1), ask2(), draw())), slider("$h$", 1, 4, 1, up, (v) => ((up = v), draw())), third);
    const third = el("<div></div>"), ask2 = () => third.replaceChildren(d > 1 ? slider("$t$", 0, d - 1, 1, t, (v) => ((t = v), draw())) : el('<p class="which which--slider">For d = 1 only t = 0 is possible.</p>'));
    box.append(side(says, pick));
    ask(), ask2(), draw();
  },

  rules(box) {
    const svg = picture(box, "0 0 640 600", "The numbers in the rules, and how often each group has come"), says = line();
    let p = 2, n = 2, given, count, all;
    const one = () => {
      given = X.rules(p, n);
      const name = X.nameOf(p, X.left(p, given));
      (count[name] = (count[name] ?? 0) + 1), all++;
      return name;
    };
    const start = () => ((count = {}), (all = 0), draw(one()));
    const draw = (name) => {
      svg.replaceChildren();
      const list = Object.entries(count).sort((x, y) => y[1] - x[1]);
      given.forEach((r, i) => r.forEach((v, j) => text(svg, [320 + (j - (n - 1) / 2) * 92, 150 + (i - (n - 1) / 2) * 42], "entry", v)));
      bars(svg, list.slice(0, 6), 310, 640, (k) => `${((100 * k) / all).toFixed(1)} %`);
      says.textContent = `${n === 1 ? "One element and one rule" : `${n} elements and ${n} rules`}. This group is ${name === "only 0" ? "trivial, only 0 is left" : name}. ${times(all, "group has", "groups have")} come${list.length > 6 ? ", and the six most frequent are shown" : ""}.`;
    };
    const many = (k) => () => {
      let name;
      for (let i = 0; i < k; i++) name = one();
      draw(name);
    };
    box.append(side(says, choice([[2, "$p = 2$"], [3, "$p = 3$"]], p, (v) => ((p = v), start())), slider("elements and rules", 1, 6, 1, n, (v) => ((n = v), start())), buttons([["One more", many(1)], ["A thousand more", many(1000)]])));
    start();
  },

  balance(box) {
    const svg = picture(box, "0 0 640 420", "On the left the groups with a given number of elements, on the right the groups with a given number of cyclic pieces"), says = line();
    let p = 2, m = 2, k = 0;
    const draw = () => {
      svg.replaceChildren();
      const power = (e) => p + (e > 1 ? `^${e}^` : ""), name = (e) => e.map((x) => `ℤ/${power(x)}`).join(" × "), size = (e) => e.reduce((a, b) => a + b, 0);
      const left = X.partitions(m).map((e) => [name(e), X.symmetriesOf(p, e), X.symmetriesOf(p, e)]), right = X.madeOf(m, k).map((e) => [name(e), p ** size(e), power(size(e))]);
      const cut = (v) => (Math.abs(v * 1e5 - Math.round(v * 1e5)) < 1e-9 && v === all ? `${+v.toFixed(5)}` : `${(Math.floor(v * 1e5) / 1e5).toFixed(5)}…`);
      const sum = (list) => list.reduce((a, [, v]) => a + 1 / v, 0), all = sum(left), got = sum(right);
      text(svg, [0, 24], "col col--head", `with ${p ** m} elements`), text(svg, [325, 24], "col col--head", `made of ${times(m, "piece")}`);
      const rows = (x, list) => list.forEach(([name, , v], i) => (powers(svg, [x, 62 + i * 34], "col", name), powers(svg, [x + 300, 62 + i * 34], "col col--num", `1/${v}`)));
      rows(0, left), rows(325, right.slice(-6));
      const bar = (x, list) => {
        let at = x;
        S("rect", { x, y: 290, width: 290, height: 40, class: "rest" }, svg);
        for (const [, v] of list) S("rect", { x: at, y: 290, width: 290 / v / all, height: 40, class: "bar bar--part" }, svg), (at += 290 / v / all);
      };
      bar(0, left), bar(325, right);
      text(svg, [0, 368], "col", `together ${cut(all)}`), text(svg, [325, 368], "col", k ? `together ${cut(got)}` : "");
      text(svg, [0, 402], "col col--soft", "1/symmetries"), text(svg, [325, 402], "col col--soft", "1/elements");
      says.textContent = k ? `${times(k, "group stands", "groups stand")} on the right.${k > 6 ? " The last six are shown." : ""} They reach ${(Math.floor((1000 * got) / all) / 10).toFixed(1)} % of the left side.${k === top() ? " This is the end here, but there are infinitely many more." : ""}` : "The right side is still empty. The smallest groups come first.";
    };
    const top = () => (m === 1 ? 40 : 100), more = (j) => () => ((k = Math.min(top(), k + j)), draw());
    box.append(side(says, buttons([["The next group", more(1)], ["Twenty more", more(20)], ["Begin again", () => ((k = 0), draw())]]), choice([[2, "$p = 2$"], [3, "$p = 3$"]], p, (v) => ((p = v), (k = 0), draw())), choice([[1, "$m = 1$"], [2, "$m = 2$"], [3, "$m = 3$"]], m, (v) => ((m = v), (k = 0), draw()))));
    draw();
  },
};
