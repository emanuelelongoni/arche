// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const names = ["no", "green", "yellow", "blue", "red"];
const sign = (x) => (x > 0 ? "+" : x < 0 ? "−" : "0");
const text = (parent, x, y, says, cls) => (S("text", { x, y, class: cls }, parent).textContent = says);
/** A line that stops before its ends, with a tip. */
const arrow = (parent, a, b, gap, cls, size = 11) => {
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d];
  const p = [a[0] + u[0] * gap, a[1] + u[1] * gap], q = [b[0] - u[0] * gap, b[1] - u[1] * gap], m = [q[0] - u[0] * size, q[1] - u[1] * size];
  S("path", { d: `M${p[0]} ${p[1]}L${m[0]} ${m[1]}`, class: `arrow ${cls}` }, parent);
  S("path", { d: `M${q[0]} ${q[1]}L${m[0] - u[1] * size * 0.55} ${m[1] + u[0] * size * 0.55}L${m[0] + u[1] * size * 0.55} ${m[1] - u[0] * size * 0.55}Z`, class: `arrow__tip ${cls}` }, parent);
};
/** Points to paint: a press gives the next colour. */
function paint(box, { view, label, graph, r, q: [q0, list], point, done, word, kind = "colour", fault = "the same colour" }) {
  let q = q0, c = Array(graph.n).fill(0);
  const svg = picture(box, view, label), under = group(svg), says = line();
  const dots = X.range(graph.n).map((i) => {
    const g = group(svg, { transform: `translate(${graph.at[i][0]} ${graph.at[i][1]})` });
    S("circle", { r }, g);
    text(g, 0, r * 0.3, "", "paint__number");
    if (point) text(g, 0, r + 17, point(i), "paint__name");
    press(g, "", () => ((c[i] = (c[i] + 1) % (q + 1)), draw()));
    return g;
  });
  const draw = () => {
    const bad = X.wrong(graph, c), hurt = new Set(bad.flat()), left = c.filter((x) => !x).length;
    under.replaceChildren();
    for (const [u, v] of graph.lines) {
      const [[x1, y1], [x2, y2]] = [graph.at[u], graph.at[v]];
      S("line", { x1, y1, x2, y2, class: c[u] && c[u] === c[v] ? "bond bond--bad" : "bond" }, under);
    }
    dots.forEach((g, i) => {
      g.setAttribute("class", `press paint paint--${c[i]}${hurt.has(i) ? " paint--bad" : ""}`);
      g.setAttribute("aria-label", `${point ? point(i) : `${word} ${i + 1}`}, ${kind === "box" ? (c[i] ? `box ${c[i]}` : "no box") : `${names[c[i]]}${c[i] ? "" : " colour"}`}`);
      g.children[1].textContent = c[i] || "";
    });
    says.textContent = bad.length ? `${kind === "box" ? many(bad.length, "red line has", "red lines have") : many(bad.length, `pair of neighbours has`, `pairs of neighbours have`)} ${fault}.` : left ? `No fault so far. ${many(left, word)} without a ${kind}.` : done(q, new Set(c).size);
  };
  box.append(says, choice(list.map((k) => [k, `${k} ${kind === "box" ? "boxes" : "colours"}`]), q, (v) => ((q = v), (c = c.map((x) => (x > q ? 0 : x))), draw())), buttons([["Clear", () => (c.fill(0), draw())]]));
  draw();
}

export const pieces = {
  coins(box) {
    const g = X.coins(), U = 62;
    paint(box, {
      view: "-160 -40 320 330", label: "Nineteen coins in a ring", r: U / 2 - 1, word: "coin", q: [3, [3, 4]],
      graph: { ...g, at: g.at.map(([x, y]) => [x * U, 250 - y * U]) },
      done: (q, used) => `All nineteen are painted, with ${used} colours, and no two that touch are alike.`,
    });
  },

  streets(box) {
    let name = "four", lines;
    const svg = picture(box, "-150 -125 300 250", "A town with one-way streets"), says = line();
    const draw = () => {
      const { at, n } = X.towns[name], best = X.longest({ n, lines }), on = new Set(best.slice(1).map((v, i) => `${best[i]},${v}`));
      const old = document.activeElement?.closest?.(".piece--streets") === box ? document.activeElement.dataset?.k : null;
      svg.replaceChildren();
      lines.forEach(([u, v], k) => {
        const g = group(svg, { "data-k": k }), gold = on.has(`${u},${v}`);
        if (gold) S("line", { x1: at[u][0], y1: at[u][1], x2: at[v][0], y2: at[v][1], class: "streets__gold" }, g);
        S("line", { x1: at[u][0], y1: at[u][1], x2: at[v][0], y2: at[v][1], class: "wide" }, g);
        arrow(g, at[u], at[v], 13, gold ? "arrow--on" : "");
        press(g, `Street from ${u + 1} to ${v + 1}`, () => ((lines = lines.map((l, i) => (i === k ? [l[1], l[0]] : l))), draw()));
        if (old === String(k)) g.focus();
      });
      at.forEach(([cx, cy], i) => S("circle", { cx, cy, r: 10, class: best.includes(i) ? "corner corner--on" : "corner" }, svg));
      const least = name === "net" ? 3 : 4;
      says.textContent = `The longest drive passes ${best.length} crossings.${best.length === least ? (least === 3 ? " Shorter is impossible here." : " Can you do better?") : ""}`;
    };
    const go = (v) => ((name = v), (lines = X.towns[v].lines.map((l) => [...l])), draw());
    box.append(says, choice([["four", "Four crossings"], ["net", "A net of triangles"], ["wheel", "A wheel"]], name, go));
    go(name);
  },

  fourteen(box) {
    let at = [0.25, 0.4];
    const U = 58, svg = picture(box, "-200 -200 400 400", "Four circles that divide the plane into fourteen fields");
    X.circles.forEach(([x, y, r]) => S("circle", { cx: x * U, cy: y * U, r: r * U, class: "fourteen__circle" }, svg));
    const side = el("<div></div>"), town = picture(side, "-130 -120 260 240", "The square, with water running down its sides"), says = line();
    const corners = [[-70, -70], [70, -70], [70, 70], [-70, 70]], seen = new Set();
    const hand = grip(svg, {
      cls: "grip--you", step: 12, at: () => [at[0] * U, at[1] * U],
      label: () => `Heights ${X.heights(at).map((h) => h.toFixed(1)).join(", ")}`,
      to: ([x, y]) => ((at = [Math.max(-190, Math.min(190, x)) / U, Math.max(-190, Math.min(190, y)) / U]), draw()),
    });
    const draw = () => {
      const d = X.differences(at), h = X.heights(at), flat = d.map((x) => Math.abs(x) < 0.012);
      hand.draw();
      town.replaceChildren();
      corners.forEach((p, i) => {
        const q = corners[(i + 1) % 4];
        if (flat[i]) S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: "bond" }, town);
        else arrow(town, d[i] < 0 ? p : q, d[i] < 0 ? q : p, 27, "", 13);
      });
      corners.forEach(([cx, cy], i) => {
        S("circle", { cx, cy, r: 24, class: "fourteen__corner", "fill-opacity": 0.08 + 0.3 * h[i] }, town);
        text(town, cx, cy + 6, h[i].toFixed(1), "middle");
      });
      if (!flat.some((x) => x)) seen.add(d.map(Math.sign).join());
      says.textContent = flat.some((x) => x) ? "Two neighbours are level: you stand on a circle." : `The water runs without a round trip. You have been in ${many(seen.size, "field")} so far.`;
    };
    side.append(says);
    box.append(side);
    draw();
  },

  tickets(box) {
    let n = 4, q = 2, c = {};
    const svg = picture(box, "-6 -6 412 412", "A field for each ticket, in the row of the station where it begins and the column of the station where it ends"), side = el("<div></div>"), says = line(), sets = el('<p class="tickets__sets"></p>');
    const colour = (i, j) => c[`${i},${j}`] ?? 0;
    let fields;
    const build = () => {
      const U = 400 / n;
      svg.replaceChildren();
      fields = [];
      for (let i = 0; i < n; i++) {
        S("rect", { x: i * U + 3, y: i * U + 3, width: U - 6, height: U - 6, class: "tickets__station" }, svg);
        text(svg, i * U + U / 2, i * U + U / 2 + 11, i + 1, "tickets__name");
        for (let j = i + 1; j < n; j++) {
          const g = group(svg);
          S("rect", { x: j * U + 3, y: i * U + 3, width: U - 6, height: U - 6, rx: 5 }, g);
          text(g, j * U + U / 2, i * U + U / 2 + 9, "", "paint__number");
          press(g, "", () => ((c[`${i},${j}`] = (colour(i, j) + 1) % (q + 1)), draw()));
          fields.push([g, i, j]);
        }
      }
      draw();
    };
    const draw = () => {
      const bad = X.clashes(n, colour), hurt = new Set(bad.flatMap(([i, j, k]) => [`${i},${j}`, `${j},${k}`]));
      for (const [g, i, j] of fields) {
        const v = colour(i, j);
        g.setAttribute("class", `press paint paint--${v}${hurt.has(`${i},${j}`) ? " paint--bad" : ""}`);
        g.setAttribute("aria-label", `Ticket from ${i + 1} to ${j + 1}, ${names[v]}${v ? "" : " colour"}`);
        g.children[1].textContent = v || "";
      }
      const left = fields.filter(([, i, j]) => !colour(i, j)).length;
      if (bad.length) says.textContent = `At station ${bad[0][1] + 1} a ticket ends and another of the same colour begins.`;
      else says.textContent = left ? `No fault so far. ${many(left, "ticket")} without a colour.` : `All ${fields.length} tickets are coloured, and nobody is confused.`;
      sets.innerHTML = `Colours that begin at each station:<br>${X.range(n).map((i) => `<span>${i + 1}: {${[...new Set(X.range(n).map((j) => (j > i ? colour(i, j) : 0)).filter((v) => v))].sort().join(", ")}}</span>`).join(" ")}`;
    };
    const colours = choice([[2, "2 colours"], [3, "3 colours"]], q, (v) => ((q = v), (c = Object.fromEntries(Object.entries(c).filter(([, x]) => x <= q))), draw()));
    side.append(says, sets, choice([[4, "4 stations"], [5, "5 stations"], [8, "8 stations"]], n, (v) => ((n = v), (c = {}), build())), colours, buttons([["Clear", () => ((c = {}), draw())], ["Let the digits choose", () => {
      const places = Math.ceil(Math.log2(n));
      if (places > q) (q = places), colours.set(q, true);
      for (const [, i, j] of fields) c[`${i},${j}`] = X.digit(i, j, places);
      draw();
    }]]));
    box.append(side);
    build();
  },

  turns(box) {
    let k = 2, walk;
    const kinds = ["", "station", "ticket", "journey with one change", "journey with two changes"], plural = ["", "stations", "tickets", "journeys with one change", "journeys with two changes"];
    const svg = picture(box, "-222 -205 444 410", "A closed walk, drawn as a ring"), side = el("<div></div>"), says = line();
    const draw = () => {
      const L = walk.length, level = walk[0].length, s = X.senses(walk), t = X.turns(walk), R = 176;
      const at = X.range(L).map((i) => [Math.sin((2 * Math.PI * i) / L) * R, -Math.cos((2 * Math.PI * i) / L) * R]);
      svg.replaceChildren();
      at.forEach((p, i) => {
        const v = at[(i + 1) % L];
        const d = Math.hypot(v[0] - p[0], v[1] - p[1]), gap = Math.min(((level > 3 ? 42 : 36) * d) / (Math.abs(v[0] - p[0]) + 0.01), (17 * d) / (Math.abs(v[1] - p[1]) + 0.01)) + 5;
        arrow(svg, s[i] > 0 ? p : v, s[i] > 0 ? v : p, gap, s[i] > 0 ? "" : "arrow--back", 12);
      });
      at.forEach(([x, y], i) => {
        S("rect", { x: x - (level > 3 ? 42 : 36), y: y - 17, width: level > 3 ? 84 : 72, height: 34, rx: 17, class: t[i] ? "turns__point turns__point--turn" : "turns__point" }, svg);
        text(svg, x, y + 7, walk[i].map((a) => a + 1).join("·"), "turns__name");
      });
      text(svg, 0, -4, `${L} steps`, "turns__middle");
      const on = s.filter((x) => x > 0).length, bend = t.filter((x) => x).length;
      text(svg, 0, 24, `${bend} turns`, "turns__middle");
      says.textContent = level > 1
        ? `Round the ring there are ${many(on, "step")} forward and ${L - on} back. Without its ${bend} turns it becomes a ring of ${L - bend} ${plural[level - 1]}.`
        : `These are the stations themselves. A closed walk of odd length has at least three steps here, and this one has ${L}.`;
      act.children[0].disabled = level === 1;
    };
    const fresh = () => {
      walk = X.oddWalk(k, k + 6, k > 3 ? 9 : 2 * k + 3);
      draw();
    };
    const act = buttons([["Strike out the turns", () => ((walk = X.strike(walk)), draw())], ["Another ring", fresh]]);
    side.append(el('<p class="turns__key"><span>Green arrows</span> go forward round the ring, <span class="turns__back">orange ones</span> go back. Yellow points are turns.</p>'), says, act, choice([2, 3, 4].map((v) => [v, plural[v][0].toUpperCase() + plural[v].slice(1)]), k, (v) => ((k = v), fresh())));
    box.append(side);
    fresh();
  },

  boxes(box) {
    const pairs = [], people = "ABCDE", turn = (i, r) => [Math.sin((2 * Math.PI * i) / 5) * r, -Math.cos((2 * Math.PI * i) / 5) * r];
    // outside the five pairs AB, CD, EA, BC, DE, each beside the two that it does not meet
    for (let i = 0; i < 5; i++) pairs.push([[(2 * i) % 5, (2 * i + 1) % 5], turn(i, 150)]);
    for (let i = 0; i < 5; i++) pairs.push([[(2 * i + 2) % 5, (2 * i + 4) % 5], turn(i, 78)]);
    const lines = [];
    pairs.forEach(([a], i) => pairs.forEach(([b], j) => i < j && !a.some((x) => b.includes(x)) && lines.push([i, j])));
    paint(box, {
      view: "-190 -185 380 375", label: "The ten pairs among five people", r: 21, word: "pair", kind: "box", fault: "both ends in the same box", q: [2, [2, 3]],
      graph: { n: 10, at: pairs.map((p) => p[1]), lines }, point: (i) => [...pairs[i][0]].sort().map((x) => people[x]).join(""),
      done: (q, used) => `All ten pairs are sorted into ${used} boxes.`,
    });
  },

  disc(box) {
    const list = X.words(3).filter((w) => w[2] >= 0), key = (w) => w.join(), label = {}, three = X.ladders(3, list);
    const place = ([a, b, c]) => (c ? [a * 92, -b * 92] : [a * 178, -b * 178]);
    let m = 3;
    const svg = picture(box, "-215 -212 430 424", "Seventeen words with three letters, and the triangles between them"), side = el("<div></div>"), says = line();
    const set = (w, v) => {
      label[key(w)] = v;
      if (!w[2]) label[key(X.opposite(w))] = -v;
    };
    const start = () => list.forEach((w) => set(w, w.find((x) => x) > 0 ? 1 : -1));
    const shapes = three.map((r) => S("path", { d: `M${r.map((w) => place(w).join(" ")).join("L")}Z` }, svg));
    const pairs = [];
    list.forEach((v) => list.forEach((w) => X.grows(v, w) && pairs.push([v, w, S("line", { x1: place(v)[0], y1: place(v)[1], x2: place(w)[0], y2: place(w)[1] }, svg)])));
    const dots = list.map((w) => {
      const [x, y] = place(w), g = group(svg, { transform: `translate(${x} ${y})` });
      S("rect", { x: -27, y: -23, width: 54, height: 46, rx: 9 }, g);
      text(g, 0, -4, w.map(sign).join(""), "disc__word");
      text(g, 0, 17, "", "disc__label");
      press(g, "", () => {
        const all = X.range(m).flatMap((i) => [i + 1, -i - 1]);
        set(w, all[(all.indexOf(label[key(w)]) + 1) % all.length]);
        draw();
      });
      return [g, w];
    });
    const draw = () => {
      let red = 0, count = 0;
      three.forEach((r, i) => {
        const mix = X.mixed(r.map((w) => label[key(w)]));
        if (mix) count++;
        shapes[i].setAttribute("class", mix ? "disc__field disc__field--mixed" : "disc__field");
      });
      for (const [v, w, l] of pairs) {
        const bad = label[key(v)] === -label[key(w)];
        if (bad) red++;
        l.setAttribute("class", bad ? "bond bond--bad" : "bond");
      }
      for (const [g, w] of dots) {
        const v = label[key(w)];
        g.setAttribute("class", `press disc__point disc__point--${v > 0 ? "plus" : "minus"}`);
        g.children[2].textContent = `${sign(v)}${Math.abs(v)}`;
        g.setAttribute("aria-label", `Word ${w.map((x) => ["minus", "zero", "plus"][x + 1]).join(" ")}, label ${v}`);
      }
      says.textContent = `${red ? `${many(red, "red line")}.` : "No red line."} ${count ? `${many(count, "mixed triangle")}, in yellow.` : "No mixed triangle."}`;
    };
    side.append(says, choice([[2, "Labels ±1, ±2"], [3, "Labels ±1, ±2, ±3"]], m, (v) => {
      m = v;
      for (const w of list) if (Math.abs(label[key(w)]) > m) set(w, Math.sign(label[key(w)]) * m);
      draw();
    }), buttons([["Label by the first player", () => (start(), draw())], ["Label by size", () => (list.forEach((w) => set(w, w.filter((x) => x).length * w.find((x) => x))), fit(), draw())]]));
    const fit = () => list.forEach((w) => Math.abs(label[key(w)]) > m && set(w, Math.sign(label[key(w)]) * m));
    box.append(side);
    start();
    draw();
  },

  rules(box) {
    let g = X.block(), past = [], first = null, said = "";
    const svg = picture(box, "-210 -168 420 336", "A graph that was built from blocks"), says = line();
    const step = (next, what) => (past.push(g), (g = X.relax(next)), (first = null), (said = what), draw());
    const draw = () => {
      svg.replaceChildren();
      g.lines.forEach(([u, v], k) => {
        const h = group(svg), at = { x1: g.at[u][0], y1: g.at[u][1], x2: g.at[v][0], y2: g.at[v][1] };
        S("line", { ...at, class: "wide wide--slim" }, h);
        S("line", { ...at, class: "rules__line" }, h);
        press(h, `Line between ${u + 1} and ${v + 1}: couple here`, () => (g.n > 13 ? ((said = "That is as large as the picture allows."), draw()) : step(X.couple(g, k), "Coupled with a new block.")));
      });
      g.at.forEach(([cx, cy], i) => {
        const h = group(svg);
        S("circle", { cx, cy, r: 17, class: "grip__far" }, h);
        S("circle", { cx, cy, r: 9, class: i === first ? "rules__point rules__point--on" : "rules__point" }, h);
        press(h, `Point ${i + 1}`, () => {
          if (first === null) (first = i), (said = "Now press a point that is not joined with it.");
          else if (first === i) (first = null), (said = "");
          else if (X.joined(g, first, i)) (first = i), (said = "These two are joined, so they stay apart.");
          else return step(X.unite(g, first, i), "United.");
          draw();
        });
      });
      const size = `${g.n} points, ${g.lines.length} lines.`;
      says.textContent = `${said ? `${said} ` : ""}${X.isWheel(g) ? `This is the wheel: ${size}` : `${size} Three colours are not enough.`}`;
      act.children[0].disabled = !past.length;
    };
    const act = buttons([["One step back", () => ((g = past.pop()), (first = null), (said = ""), draw())], ["Begin again", () => ((g = X.block()), (past = []), (first = null), (said = ""), draw())]]);
    box.append(says, act);
    draw();
  },
};
