// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
const keep = (svg, draw) => {
  const f = svg.contains(focused(svg)) && focused(svg).dataset.at;
  draw();
  if (f) (svg.querySelector(`[data-at="${f}"]`) ?? svg.querySelector(".press"))?.focus({ preventScroll: true });
};
const times = (k, one, more = `${one}s`) => `${k} ${k === 1 ? one : more}`;
const log = () => el('<p class="log" aria-live="polite"></p>');
/** A point of space on the paper, seen from the right, from above and from the front. */
const flat = ([x, y, z], [cx, cy], k, [ex, ey, ez] = [1, 1, 1]) => [cx + k * (0.94 * x * ex - 0.42 * z * ez), cy + k * (-0.97 * y * ey + 0.24 * x * ex + 0.3 * z * ez)];
const front = ([x, y, z]) => 0.36 * x + 0.32 * y + 0.88 * z > 0;
const onFront = (p) => p.includes(1);
const box8 = [-1, 1].flatMap((x) => [-1, 1].flatMap((y) => [-1, 1].map((z) => [x, y, z])));
const frame = (svg, at, k, e) => {
  for (const p of box8) for (const q of box8) if (`${p}` < `${q}` && p.filter((v, i) => v !== q[i]).length === 1) seg(svg, flat(p, at, k, e), flat(q, at, k, e), [p, q].some((c) => `${c}` === "-1,-1,-1") ? "rim rim--back" : "rim");
};
const tag = (svg, [x, y], words, cls) => {
  S("circle", { cx: x, cy: y, r: 19, class: `tag ${cls}` }, svg);
  text(svg, [x, y + 8], `tag__name ${cls.includes("still") ? "tag__name--still" : ""}`, words);
};

export const pieces = {
  cube(box) {
    const svg = picture(box, "0 0 640 420", "A cube with numbers on some things that belong to it"), says = line(), l = log();
    let show = "faces", now = X.still;
    const draw = () => {
      svg.replaceChildren();
      frame(svg, [320, 216], 112);
      const things = X.pictures[show], to = X.goes(things, now), home = to.filter((v, i) => v === i).length;
      if (show === "diagonals" || show === "short") for (const [p, q] of things) if (show !== "short" || onFront(p)) seg(svg, flat(p, [320, 216], 112), flat(q, [320, 216], 112), "thread");
      const spots = things.flatMap((t, i) => things[to[i]].map((p) => [p, i])).filter(([p]) => show !== "short" || onFront(p));
      for (const [p, i] of spots.sort((a, b) => front(a[0]) - front(b[0]))) tag(svg, flat(p.map((v) => v * (show === "diagonals" || show === "axes" ? 1.12 : 1)), [320, 216], 112), i + 1, `${to[i] === i ? "still" : ""} ${front(p) ? "" : "back"}`);
      const moved = `${now}` !== `${X.still}`;
      says.textContent = !moved ? "The cube stands as at the beginning." : home === things.length ? "All numbers are back in their places. But the cube has been turned!" : `The cube has been turned. ${home} of ${times(things.length, "number")} ${home === 1 ? "is" : "are"} in ${home === 1 ? "its place" : "their places"}.`;
      const ways = to.flatMap((v, i) => (v === i ? [] : [`${i + 1} → ${v + 1}`]));
      l.textContent = show === "short" ? "Only the three faces in front are shown, so you see 6 of the 12." : ways.length ? `To the place of: ${ways.join(", ")}.` : "";
    };
    const turn = (k) => () => ((now = X.times(X.turns[k], now)), draw());
    box.append(side(says, l, choice([["axes", "3 axes"], ["diagonals", "4 long diagonals"], ["faces", "6 faces"], ["corners", "8 corners"], ["edges", "12 edges"], ["short", "12 short diagonals"]], show, (v) => ((show = v), draw())), el('<p class="which">Turn the cube</p>'), buttons([["A quarter turn", turn("quarter")], ["A half turn", turn("half")], ["A third, about a diagonal", turn("third")], ["A half turn, through the middles of two opposite edges", turn("edge")], ["As at the beginning", () => ((now = X.still), draw())]])));
    draw();
  },

  wheels(box) {
    const svg = picture(box, "0 0 640 250", "A clock and the wheels that have been chosen"), says = line(), l = log(), pick = el("<div></div>");
    let m = 12, on = [2, 3], t = 0, full = false;
    const wheel = ([x, y], r, n, name, cls) => {
      S("circle", { cx: x, cy: y, r, class: `wheel ${cls}` }, svg);
      for (let i = 0; i < n; i++) { const a = (2 * Math.PI * i) / n; S("circle", { cx: x + (r - 9) * Math.sin(a), cy: y - (r - 9) * Math.cos(a), r: i ? 3 : 5, class: i ? "tooth" : "tooth tooth--first" }, svg); }
      const a = (2 * Math.PI * (t % n)) / n;
      seg(svg, [x, y], [x + (r - 17) * Math.sin(a), y - (r - 17) * Math.cos(a)], t % n ? "hand" : "hand hand--home");
      text(svg, [x, y + r + 28], "small", name);
    };
    const draw = () => {
      svg.replaceChildren();
      wheel([95, 105], 84, m, `clock, ${m} hours`, "wheel--clock");
      const w = Math.min(100, 430 / Math.max(1, on.length)), r = Math.min(48, w / 2 - 5);
      on.forEach((n, i) => wheel([225 + w / 2 + i * w, 105], r, n, n, ""));
      const all = X.lcm(on), sum = on.reduce((a, b) => a + b, 0);
      says.textContent = on.length ? `${times(sum, "tooth", "teeth")} altogether. The wheels all stand at the beginning again after ${times(all, "tick")}. ${all === m ? "So they show the clock." : `The clock needs ${m}.`}` : "No wheel is chosen.";
      l.textContent = full ? "There is room for six wheels. Take one away first." : `${times(t, "tick")} so far.${t && on.length && t % all === 0 ? " All wheels stand at the beginning." : ""}${t && t % m === 0 ? " The clock does too." : ""}`;
    };
    const ask = () => pick.replaceChildren(...[2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15].map((n) => { const b = buttons([[`${n}`, () => ((full = !on.includes(n) && on.length === 6), full || (on = on.includes(n) ? on.filter((v) => v !== n) : [...on, n].sort((a, c) => a - c)), (t = 0), ask(), draw(), pick.querySelector(`[data-n="${n}"]`).focus())]]).firstChild; b.dataset.n = n; b.setAttribute("aria-pressed", on.includes(n)); return b; }));
    pick.className = "buttons";
    box.append(side(says, l, buttons([["One tick", () => ((full = false), t++, draw())], ["Back to the beginning", () => ((full = false), (t = 0), draw())]]), el('<p class="which">Wheels with so many teeth</p>'), pick, el('<p class="which">Hours of the clock</p>'), choice([[12, "12"], [30, "30"], [60, "60"]], m, (v) => ((m = +v), (full = false), (t = 0), draw()))));
    ask(), draw();
  },

  brick(box) {
    const svg = picture(box, "0 0 640 316", "Two pictures of the half turns of a brick"), says = line(), l = log(), e = [1.25, 0.72, 0.9];
    const pts = { faces: [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]].map((p) => [p]), other: [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]].map((p) => [p.map((v) => 1.13 * v), p.map((v) => -1.13 * v)]) };
    let turn = "none", seen = {};
    const draw = () => {
      svg.replaceChildren();
      const n = ["faces", "other"].map((w, d) => {
        const to = turn === "none" ? [0, 1, 2, 3, 4, 5] : X.brick[turn][w], at = [150 + d * 335, 135];
        frame(svg, at, 74, e);
        if (d) for (const [p, q] of pts.other) seg(svg, flat(p, at, 65, e), flat(q, at, 65, e), "thread");
        pts[w].forEach((t, i) => t.forEach((p) => { const from = to.indexOf(i); tag(svg, flat(p, at, 74, e), from + 1, from === i ? "still" : ""); }));
        if (d) (tag(svg, [385, 288], 5, "still"), text(svg, [410, 296], "small small--left", "brick"), tag(svg, [505, 288], 6, "still"), text(svg, [530, 296], "small small--left", "middle"));
        return to.filter((v, i) => v === i).length;
      });
      seen[turn] = n;
      says.textContent = `${turn === "none" ? "Nothing has been turned" : "After this half turn"}: ${n[0]} of 6 stay on the left, ${n[1]} of 6 on the right.`;
      l.textContent = `Counted so far: ${times(Object.keys(seen).length, "turn")} of 4.`;
    };
    box.append(side(says, l, choice([["none", "Nothing"], ["x", "First axis"], ["y", "Second axis"], ["z", "Third axis"]], turn, (v) => ((turn = v), draw()))));
    draw();
  },

  secrets(box) {
    const svg = picture(box, "0 0 640 430", "Seven people as points, seven committees as lines, and their sums"), says = line();
    const at = { 1: [190, 40], 2: [35, 335], 4: [345, 335], 3: [112, 187], 5: [268, 187], 6: [190, 335], 7: [190, 237] };
    let want, x;
    const start = () => ((want = X.sums(Array.from({ length: 7 }, () => Math.floor(Math.random() * 6)))), (x = Array(7).fill(0)));
    const draw = () => {
      svg.replaceChildren();
      for (const c of X.committees) if (`${c}` === "3,5,6") S("circle", { cx: 190, cy: 237, r: 96, class: "rim ring" }, svg);
      else { const o = c.map((i) => at[i]).sort((p, q) => p[0] - q[0] || p[1] - q[1]); seg(svg, o[0], o[2], "rim"); }
      const now = X.sums(x);
      for (let i = 1; i < 8; i++) {
        const g = S("g", { "data-at": i }, svg), [u, v] = at[i];
        S("circle", { cx: u, cy: v, r: 30, class: "person" }, g), text(g, [u, v + 11], "person__num", x[i - 1]), text(svg, [u + ({ 2: -14, 3: -40, 4: 0, 7: 20 }[i] ?? 40), v - ({ 2: 38, 4: 40, 7: 36 }[i] ?? 22)], "small", i);
        press(g, `Person ${i} has ${x[i - 1]}`, () => ((x[i - 1] = (x[i - 1] + 1) % 6), keep(svg, draw)));
      }
      text(svg, [462, 40], "small small--left", "sum"), text(svg, [538, 40], "small small--left", "wanted");
      X.committees.forEach((c, k) => { const y = 82 + k * 46, ok = now[k] === want[k]; if (ok) S("rect", { x: 388, y: y - 28, width: 240, height: 40, rx: 6, class: "right" }, svg); text(svg, [398, y], "small small--left", c.join("")), text(svg, [482, y], `count ${ok ? "count--ok" : ""}`, now[k]), text(svg, [578, y], `count ${ok ? "count--ok" : ""}`, want[k]); });
      const ok = now.filter((s, k) => s === want[k]).length;
      says.textContent = ok === 7 ? "All seven sums are right. These are the secrets." : `${ok} of 7 sums ${ok === 1 ? "is" : "are"} right. Each secret is a number from 0 to 5.`;
    };
    box.append(side(says, buttons([["New secrets", () => (start(), draw())], ["All to 0", () => ((x = Array(7).fill(0)), draw())]])));
    start(), draw();
  },

  walk(box) {
    const svg = picture(box, "0 0 640 330", "Two drums, each made of seven triangles, with a stone on each triangle"), says = line(), l = log();
    let word = "", many = 0, at;
    const start = () => ((word = ""), (many = 0), (at = [0, 1].map(() => [0, 1, 2, 3, 4, 5, 6])));
    const place = [([x, y]) => [215 + 90 * x, 212 - 90 * y], ([x, y]) => [440 + 90 * x, 212 - 90 * y]];
    const draw = () => {
      svg.replaceChildren();
      const n = [0, 1].map((d) => {
        const put = place[d];
        for (const t of X.drums[d]) S("polygon", { points: t.map((p) => put(p).join()).join(" "), class: "tri" }, svg);
        X.drums[d].forEach((t, i) => { for (const s of "abc") { const [p, q] = X.sides[s].map((k) => put(t[k])); seg(svg, p, q, `side--${s} ${X.step(d, s, i) === i ? "side--rim" : ""}`); } });
        X.drums[d].forEach((t, i) => { const c = [0, 1].map((e) => t.reduce((s, p) => s + p[e], 0) / 3), stone = at[d].indexOf(i); tag(svg, put(c), stone + 1, stone === i ? "still" : ""); });
        return at[d].filter((v, i) => v === i).length;
      });
      says.textContent = word ? `At their beginning: ${times(n[0], "stone")} on the left, ${times(n[1], "stone")} on the right.` : "Each stone stands on its own triangle.";
      l.textContent = word ? (many > 40 ? `The last 40 of ${many} letters: ${word}` : `Pressed: ${word}`) : "No letter has been pressed.";
    };
    const go = (s) => () => ((word = (word + s).slice(-40)), many++, (at = at.map((p, d) => p.map((i) => X.step(d, s, i)))), draw());
    const row = buttons([["$a$", go("a")], ["$b$", go("b")], ["$c$", go("c")], ["Back to the beginning", () => (start(), draw())]]);
    ["a", "b", "c"].forEach((s, i) => row.children[i].classList.add(`key--${s}`));
    box.append(side(says, l, row));
    start(), draw();
  },

  folding(box) {
    const svg = picture(box, "0 0 640 300", "Two triangles with a common side, and a way across this side"), says = line(); let turn = 0;
    const draw = () => {
      svg.replaceChildren();
      // the common side stands upright at x = 320; the second triangle turns about it
      const c = Math.cos((turn * Math.PI) / 180), put = ([x, y]) => [320 + (x > 0 ? x * c : x), 150 - y], up = [0, 125], down = [0, -125];
      const arrow = (from, to, cls) => { const [a, b] = put(from), [d, e] = put(to), h = Math.sign(d - a) || 1; if (Math.abs(d - a) < 12) return; seg(svg, [a, b], [d, e], cls); S("polyline", { points: `${d - 13 * h},${e - 9} ${d},${e} ${d - 13 * h},${e + 9}`, class: `${cls} ring` }, svg); };
      const tri = (tip, cls) => S("polygon", { points: [up, down, tip].map((p) => put(p).join()).join(" "), class: cls }, svg);
      tri([-125, 0], "leaf leaf--one"), tri([125, 0], "leaf leaf--two");
      seg(svg, put(up), put(down), "side--a side--rim");
      arrow([-78, 24], [-6, 24], "way"), arrow([6, -24], [78, -24], "way way--two");
      text(svg, put([-30, 58]), "small", "i"); if (Math.abs(c) > 0.3) text(svg, put([30, -68]), "small", "j");
      says.textContent = turn === 180 ? "Both triangles lie on the same place. Look at the two arrows." : turn ? "The triangle j is turned about the common side." : "The way goes on from i to j.";
    };
    box.append(side(says, slider("Fold", 0, 180, 5, 0, (v) => ((turn = v), draw()))));
    draw();
  },

  tones(box) {
    const n = 6, svg = picture(box, "0 0 640 330", "Two drums with the heights of the same tone"), says = line(), many = 12, left = X.tones(0, n, many), right = X.tones(1, n, many);
    let k = 0;
    const place = [([x, y]) => [215 + 90 * x, 212 - 90 * y], ([x, y]) => [440 + 90 * x, 212 - 90 * y]];
    const draw = () => {
      svg.replaceChildren();
      const u = X.folded(0, n, left[k].height), both = [u, X.mixed(u)];
      both.forEach((w, d) => {
        const cells = X.drums[d].flatMap((t, i) => {
          const spot = (a, b) => place[d]([0, 1].map((e) => t[0][e] + ((t[1][e] - t[0][e]) * a + (t[2][e] - t[0][e]) * b) / n)), out = [];
          for (let a = 0; a < n; a++) for (let b = 0; a + b < n; b++) for (const c of a + b < n - 1 ? [[[a, b], [a + 1, b], [a, b + 1]], [[a + 1, b + 1], [a + 1, b], [a, b + 1]]] : [[[a, b], [a + 1, b], [a, b + 1]]]) out.push([c.map(([p, q]) => spot(p, q)), c.reduce((s, [p, q]) => s + w[i](p, q), 0) / 3]);
          return out;
        });
        const top = Math.max(...cells.map((c) => Math.abs(c[1])));
        for (const [p, v] of cells) { const s = Math.abs(v) / top; S("polygon", { points: p.map((q) => q.map((z) => z.toFixed(1)).join()).join(" "), class: s < 1e-6 ? "nought" : v > 0 ? "up" : "down", "fill-opacity": s < 1e-6 ? 1 : (0.04 + 0.96 * s).toFixed(2), "stroke-opacity": s < 1e-6 ? 1 : (0.04 + 0.96 * s).toFixed(2) }, svg); }
        X.drums[d].forEach((t, i) => { for (const s of "abc") { const [p, q] = X.sides[s].map((j) => place[d](t[j])); seg(svg, p, q, X.step(d, s, i) === i ? "rim" : "fold"); } });
      });
      says.textContent = `Tone ${k + 1}: λ = ${left[k].tone.toFixed(6)} on the left and ${right[k].tone.toFixed(6)} on the right.`;
    };
    const go = (d) => () => ((k = (k + d + many) % many), draw());
    box.append(side(says, buttons([["Next tone", go(1)], ["The one before", go(-1)]])));
    draw();
  },
};
