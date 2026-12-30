// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press } from "../draw.js";
import * as X from "./math.js";

const say = (node, words) => (node.innerHTML = inline(words));
const text = (parent, x, y, t, cls = "ch-t") => Object.assign(S("text", { x, y, class: cls }, parent), { textContent: t });
const short = (v) => (Number.isInteger(v) ? String(v) : v.toFixed(v < 0.01 ? 3 : 2));
const curve = (parent, pts, cls) => S("path", { d: "M" + pts.map((p) => p.map((v) => v.toFixed(1)).join(" ")).join("L"), class: cls }, parent);
/** A glass at x, w wide and h high, standing on y. `set(part, words, picked)`; words below it. */
function glass(svg, x, y, w, h) {
  const g = S("g", {}, svg), water = S("rect", { x, width: w, class: "ch-water" }, g), t = text(g, x + w / 2, y + 24, "");
  S("rect", { x: x - 4, y: y - h - 4, width: w + 8, height: h + 34, class: "ch-far" }, g);
  const rim = S("path", { d: `M${x} ${y - h}V${y}H${x + w}V${y - h}` }, g);
  g.set = (part, words, on) => { water.setAttribute("y", y - h * part); water.setAttribute("height", h * part); t.textContent = words; rim.setAttribute("class", `ch-rim ${on ? "on" : ""}`); };
  return g;
}
/** Two things are chosen one after the other. `act(i, j)` gets both; pressing the same one again gives it back. */
const pair = (act) => {
  const p = { at: -1, press: (i) => { const a = p.at; if (a < 0) { p.at = i; act(); } else { p.at = -1; a === i ? act() : act(a, i); } } };
  return p;
};
/** An arrowhead with its own name. */
function head(svg, id) {
  const m = S("marker", { id, viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 6, markerHeight: 6, orient: "auto" }, S("defs", {}, svg));
  S("path", { d: "M0 0L10 5L0 10z", class: "ch-tip" }, m);
}

export const pieces = {
  glasses(box) {
    const svg = picture(box, "-270 -110 540 220", "Glasses with water"), says = line();
    let n = 3, x, exact, moves, all;
    const p = pair((i, j) => { if (i !== undefined && exact[i] !== exact[j]) { x = X.share(x, i, j); exact = X.pour(exact, i, j); moves++; } show(); });
    const begin = () => {
      x = Array.from({ length: n }, (_, i) => +(i === 0)); exact = x.map(BigInt); moves = 0; p.at = -1; svg.replaceChildren();
      const w = 44, gap = 62;
      all = x.map((_, i) => { const g = glass(svg, gap * (i - (n - 1) / 2) - w / 2, 70, w, 150); press(g, "", () => p.press(i)); return g; });
      show();
    };
    const show = () => { all.forEach((g, i) => { g.set(x[i], short(x[i]), p.at === i); g.setAttribute("aria-label", `Glass ${i + 1}: ${short(x[i])}`); }); say(says, X.sayGlasses(x, moves, p.at, exact.every((v) => v === exact[0]))); };
    box.append(says, choice([3, 4, 5, 6, 8].map((k) => [k, `${k} glasses`]), n, (v) => ((n = v), begin())), buttons([["Begin again", begin]]));
    begin();
  },

  stairs(box) {
    const svg = picture(box, "-270 -125 540 250", "Four glasses, and beside them their stairs with the line of the goal"), says = line();
    let goal = 0, x, moves;
    const p = pair((i, j) => { if (i !== undefined && x[i] !== x[j]) { x = X.flow(x, i, j); moves++; } show(); });
    const all = X.START.map((_, i) => { const g = glass(svg, -258 + 58 * i, 80, 42, 170); press(g, "", () => p.press(i)); return g; });
    const steps = S("g", {}, svg), at = (k, v) => [10 + 60 * k, 80 - 14 * v];
    const show = () => {
      all.forEach((g, i) => { g.set(x[i] / 8, String(x[i]), p.at === i); g.setAttribute("aria-label", `Glass ${i + 1}: ${x[i]}`); });
      steps.replaceChildren();
      const s = X.stairs(x), z = X.stairs(X.GOALS[goal]);
      s.forEach((v, k) => { const [a, b] = at(k, v); S("rect", { x: a + 4, y: b, width: 52, height: 14 * v, class: v < z[k] ? "ch-step ch-step--low" : "ch-step" }, steps); text(steps, a + 30, 104, String(v)); });
      z.forEach((v, k) => { const [a, b] = at(k, v); S("line", { x1: a, x2: a + 60, y1: b, y2: b, class: "ch-goal" }, steps); });
      say(says, X.sayStairs(x, X.GOALS[goal], p.at, moves));
    };
    const begin = () => { x = [...X.START]; moves = 0; p.at = -1; show(); };
    box.append(says, choice(X.GOALS.map((g, i) => [i, `Goal ${g.join(", ")}`]), goal, (v) => ((goal = v), begin())), buttons([["Begin again", begin]]));
    begin();
  },

  heat(box) {
    const svg = picture(box, "-270 -115 540 230", "The parts of the hot litre above and of the cold litre below, with their temperatures"), says = line();
    let n = 1, t, meetings, all;
    const p = pair((i, j) => { if (i !== undefined && t[i] !== t[j]) { t = X.share(t, i, j); meetings++; } show(); });
    const begin = () => {
      t = [...Array(n).fill(100), ...Array(n).fill(0)]; meetings = 0; p.at = -1; svg.replaceChildren();
      text(svg, -262, -52, "was hot", "ch-name"); text(svg, -262, 62, "was cold", "ch-name");
      const w = 330 / n;
      all = t.map((_, i) => {
        const g = S("g", {}, svg), x = -160 + w * (i % n) * 1.02, y = i < n ? -100 : 14, r = S("rect", { x, y, width: w - 6, height: 86, rx: 6, class: "ch-part" }, g), d = text(g, x + w / 2 - 3, y + 50, "", "ch-t ch-halo");
        g.set = () => { r.style.fill = `color-mix(in srgb, #c2410c ${t[i]}%, #1d5fa8)`; r.setAttribute("class", `ch-part ${p.at === i ? "on" : ""}`); d.textContent = `${short(t[i])}°`; g.setAttribute("aria-label", `${i < n ? "Hot" : "Cold"} part ${(i % n) + 1}: ${short(t[i])} degrees`); };
        press(g, "", () => p.press(i));
        return g;
      });
      show();
    };
    const show = () => { all.forEach((g) => g.set()); say(says, X.sayHeat(t.slice(0, n), t.slice(n), p.at >= 0, meetings)); };
    box.append(says, choice([[1, "Whole litres"], [2, "Halves"], [3, "Thirds"], [4, "Quarters"]], n, (v) => ((n = v), begin())), buttons([["Begin again", begin]]));
    begin();
  },

  villages(box) {
    const svg = picture(box, "-270 -130 540 260", "Two villages of five people each and the streets between them"), says = line(), m = 5, n = 10, first = X.villages(m);
    let streets = first;
    const at = Array.from({ length: n }, (_, i) => { const right = i >= m, a = (2 * Math.PI * ((i % m) + (right ? 2.5 : 1))) / m; return [(right ? 140 : -140) + 92 * Math.cos(a), 96 * Math.sin(a)]; });
    const p = pair((i, j) => { if (i !== undefined) streets = X.toggle(streets, [i, j]); show(); });
    const ways = S("g", {}, svg);
    const all = at.map(([x, y], i) => { const g = S("g", {}, svg), c = S("circle", { cx: x, cy: y, r: 21 }, g), t = text(g, x, y + 6, "", "ch-t ch-halo"); g.set = (v) => { c.setAttribute("class", `ch-person ${p.at === i ? "on" : ""}`); c.style.fill = `color-mix(in srgb, ${v > 0 ? "#c2410c" : "#1d5fa8"} ${Math.round(100 * Math.abs(v))}%, #fff)`; t.textContent = String(i + 1); }; press(g, `Person ${i + 1}`, () => p.press(i)); return g; });
    const show = () => {
      ways.replaceChildren();
      streets.forEach(([i, j]) => S("line", { x1: at[i][0], y1: at[i][1], x2: at[j][0], y2: at[j][1], class: "ch-street" }, ways));
      const { vector: v } = X.slowest(n, streets), top = Math.max(...v.map(Math.abs)), sign = v.slice(0, m).reduce((s, a) => s + a, 0) < 0 ? -1 : 1;
      all.forEach((g, i) => g.set((sign * v[i]) / top));
      say(says, X.sayVillages(n, streets, first, p.at));
    };
    box.append(says, buttons([["As at first", () => ((streets = first), (p.at = -1), show())]]));
    show();
  },

  crowd(box) {
    const svg = picture(box, "-270 -130 540 260", "The part in the wrong hands after each round of meetings"), says = line(), most = 10;
    const at = (r, w) => [-208 + 45 * r, 90 - 200 * w], kept = {}; let n = 100, seed = 11;
    S("line", { x1: -208, y1: 90, x2: 245, y2: 90, class: "ch-axis" }, svg); S("line", { x1: -208, y1: 90, x2: -208, y2: -115, class: "ch-axis" }, svg);
    [0, 0.5, 1].forEach((w) => { S("line", { x1: -208, x2: 245, y1: at(0, w)[1], y2: at(0, w)[1], class: "ch-hair" }, svg); text(svg, -214, at(0, w)[1] + 5, `${100 * w}%`, "ch-name ch-end"); });
    [0, 2, 4, 6, 8, 10].forEach((r) => text(svg, at(r, 0)[0], 110, String(r), "ch-small")); text(svg, 10, 127, "rounds", "ch-small");
    const g = S("g", {}, svg), get = () => (kept[n] ??= { round: 0, curve: X.evening(n, seed, most) });
    const show = () => {
      g.replaceChildren();
      for (const k of Object.keys(kept)) curve(g, kept[k].curve.slice(0, 10 * kept[k].round + 1).map((w, i) => at(i / 10, w)), +k === n ? "ch-curve on" : "ch-curve");
      const c = get(), [x, y] = at(c.round, c.curve[10 * c.round]); S("circle", { cx: x, cy: y, r: 7, class: "ch-dot" }, g);
      say(says, X.sayCrowd(n, c.curve, c.round) + (c.round === most ? " This is the last round here." : ""));
    };
    get();
    box.append(says, choice([[100, "100 people"], [1000, "1000 people"], [10000, "10 000 people"]], n, (v) => ((n = v), get(), show())), buttons([["One more round", () => { const c = get(); if (c.round < most) c.round++; show(); }], ["Another evening", () => { seed = (seed * 31 + 17) % 99991; kept[n] = { round: 0, curve: X.evening(n, seed, most) }; show(); }]]));
    show();
  },

  listen(box) {
    const svg = picture(box, "-270 -150 540 300", "Five people with their numbers, and arrows to those whom they ask"), says = line(), n = 5;
    head(svg, "ch-tip");
    let asks = X.ASKS.map((a) => [...a]), x = [...X.FIRST], evenings = 0, refused = false;
    const at = X.names.map((_, i) => { const a = (2 * Math.PI * i) / n - Math.PI / 2; return [170 * Math.cos(a), 6 + 104 * Math.sin(a)]; });
    const ways = S("g", {}, svg);
    const p = pair((i, j) => {
      refused = false;
      if (i !== undefined || again >= 0) {
        if (i === undefined) i = j = again;
        if (asks[i].length === 1 && asks[i][0] === j) { refused = true; p.at = i; show(); p.at = -1; return; }
        asks[i] = asks[i].includes(j) ? asks[i].filter((k) => k !== j) : [...asks[i], j].sort(); start();
      }
      show();
    });
    let again = -1;
    const start = () => { x = [...X.FIRST]; evenings = 0; };
    const all = at.map(([a, b], i) => { const g = S("g", {}, svg), c = S("circle", { cx: a, cy: b, r: 25 }, g), t = text(g, a, b + 6, ""); text(svg, a + (i === 0 ? 0 : i < 3 ? 34 : -34), i === 0 ? b - 32 : b + 6, X.names[i], `ch-name ${i === 0 ? "ch-mid" : i < 3 ? "" : "ch-end"}`); g.set = () => { c.setAttribute("class", `ch-person ${p.at === i ? "on" : ""}`); c.style.fill = `color-mix(in srgb, #7f1d4f ${Math.round(x[i] * 0.55)}%, #fff)`; t.textContent = short(Math.round(x[i] * 10) / 10).replace(/0$/, (z) => (x[i] % 1 && Math.round(x[i] * 10) % 10 ? "" : z)); g.setAttribute("aria-label", `${X.names[i]}: ${t.textContent}, asks ${asks[i].map((j) => X.names[j]).join(", ")}`); }; press(g, "", () => { again = p.at === i ? i : -1; p.press(i); }); return g; });
    const show = () => {
      ways.replaceChildren();
      asks.forEach((l, i) => l.forEach((j) => {
        const [a, b] = at[i], [c, d] = at[j];
        if (i === j) { const s = i === 0 ? 1 : i < 3 ? -1 : 1; S("path", { d: `M${a + s * 20} ${b - 15}C${a + s * 52} ${b - 46} ${a + s * 62} ${b + 14} ${a + s * 28} ${b + 6}`, class: "ch-arrow", "marker-end": "url(#ch-tip)" }, ways); return; }
        const u = Math.hypot(c - a, d - b), e = [(c - a) / u, (d - b) / u], o = [-e[1] * 7, e[0] * 7];
        S("path", { d: `M${a + 25 * e[0] + o[0]} ${b + 25 * e[1] + o[1]}L${c - 28 * e[0] + o[0]} ${d - 28 * e[1] + o[1]}`, class: "ch-arrow", "marker-end": "url(#ch-tip)" }, ways);
      }));
      all.forEach((g) => g.set());
      say(says, X.sayListen(asks, x, evenings, p.at, refused));
    };
    const go = (k) => { p.at = -1; refused = false; for (; k; k--) { x = X.listen(asks, x); evenings++; } show(); };
    box.append(says, buttons([["One evening", () => go(1)], ["Twenty evenings", () => go(20)], ["Two hundred", () => go(200)], ["First day", () => (start(), (p.at = -1), (refused = false), show())], ["First arrows", () => ((asks = X.ASKS.map((a) => [...a])), start(), (p.at = -1), (refused = false), show())]]));
    show();
  },

  near(box) {
    const svg = picture(box, "-270 -130 540 260", "The places of all people, step after step from above to below"), says = line();
    let row = "row", place = 5, guest = false;
    const g = S("g", {}, svg), at = (v, t) => [-225 + 75 * v, -92 + 23 * t];
    [0, 1, 2, 3, 4, 5, 6].forEach((v) => { S("line", { x1: at(v, 0)[0], x2: at(v, 0)[0], y1: -104, y2: 124, class: "ch-hair" }, svg); text(svg, at(v, 0)[0], -112, String(v), "ch-small"); });
    const show = () => {
      g.replaceChildren();
      const old = X.ROWS[row], c = X.course(guest ? [...old, place] : old), who = guest ? c[0].indexOf(place) : -1, rows = 9;
      c[0].forEach((_, i) => curve(g, Array.from({ length: rows + 1 }, (_, t) => at(c[Math.min(t, c.length - 1)][i], t)), i === who ? "ch-way ch-way--guest" : "ch-way"));
      for (let t = 0; t <= rows; t++) c[Math.min(t, c.length - 1)].forEach((v, i) => { const [x, y] = at(v, t); S("circle", { cx: x, cy: y, r: t ? 3.5 : 8, class: i === who ? "ch-dot ch-dot--guest" : "ch-dot" }, g); });
      say(says, X.sayNear(old, guest ? place : null));
    };
    const s = slider("Place of the guest", 0, 6, 0.05, place, (v) => ((place = Math.round(v * 100) / 100), show())), hide = () => (s.style.visibility = guest ? "" : "hidden");
    hide();
    box.append(says, choice([["row", "Five in a row"], ["four", "Four"], ["three", "Another four"]], row, (v) => ((row = v), show())), choice([[false, "No guest"], [true, "A guest comes"]], guest, (v) => ((guest = v), hide(), show())), s);
    show();
  },
};
