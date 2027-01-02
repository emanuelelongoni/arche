// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, press, group, inline, focused } from "../draw.js";
import * as X from "./math.js";

const text = (g, x, y, says, cls = "word") => (S("text", { x, y, class: cls }, g).textContent = says);
const path = (g, pts, cls) => pts.length > 1 && S("path", { d: `M${pts.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`, class: cls }, g);
const between = (a, b, n) => X.range(n + 1).map((i) => a + ((b - a) * i) / n);
const dot = (g, x, y, r, cls) => S("circle", { cx: x.toFixed(1), cy: y.toFixed(1), r, class: cls }, g);

export const pieces = {
  rulers(box) {
    const marks = X.TWINS.map((m) => new Set(m));
    const svg = picture(box, "0 0 660 330", "Two rulers from 0 to 17, and how often each distance occurs"), g = group(svg), says = line(), px = (a) => 32 + 35 * a;
    const draw = () => {
      const had = focused(box)?.dataset?.mark;
      g.replaceChildren();
      const lists = marks.map((m) => X.distances([...m]));
      marks.forEach((m, r) => {
        const y = 18 + 82 * r;
        S("rect", { x: 10, y, width: 640, height: 56, rx: 5, class: "wood" }, g);
        for (const a of X.range(18)) {
          if (m.has(a)) S("rect", { x: px(a) - 3, y, width: 6, height: 26, class: r ? "mark mark--two" : "mark" }, g);
          text(g, px(a), y + 48, `${a}`, m.has(a) ? "word word--on" : "word");
          const c = S("rect", { x: px(a) - 17, y: y - 4, width: 34, height: 64, fill: "transparent" }, g);
          c.dataset.mark = `${r}-${a}`;
          press(c, `Ruler ${r + 1}, place ${a}: ${m.has(a) ? "take the mark away" : "put a mark"}`, () => (m.has(a) ? m.delete(a) : m.add(a), draw()));
          if (had === `${r}-${a}`) c.focus();
        }
      });
      text(g, 10, 212, "the distances", "word word--start");
      for (const d of X.range(17).map((i) => i + 1)) {
        lists.forEach((l, r) => X.range(Math.min(4, l.filter((v) => v === d).length)).forEach((k) => dot(g, px(d) + (r ? 7 : -7), 284 - 16 * k, 6, r ? "pearl pearl--two" : "pearl")));
        text(g, px(d), 314, `${d}`);
      }
      const eq = X.same(...lists), a = [...marks[0]].sort((p, q) => p - q), b = [...marks[1]].sort((p, q) => p - q), move = (v) => v.map((x) => x - v[0]), turned = (v) => move(v.map((x) => -x).reverse());
      const one = a.length && (X.same(move(a), move(b)) || X.same(move(a), turned(b)));
      says.textContent = !eq ? "The two lists of distances are different." : one ? "The same distances. The rulers are the same, if one may move one of them or turn it round." : a.length || b.length ? "The same distances." : "No marks.";
    };
    box.append(says, buttons([["Empty rulers", () => (marks.forEach((m) => m.clear()), draw())], ["As at the beginning", () => (marks.forEach((m, r) => (m.clear(), X.TWINS[r].forEach((a) => m.add(a)))), draw())]]));
    draw();
  },

  light(box) {
    let n = 1, w = 0.1, s = 0.3;
    const svg = picture(box, "0 0 660 330", "The slits above, and the light on the wall below"), g = group(svg), says = line(), px = (v) => 330 + 8 * v;
    const draw = () => {
      g.replaceChildren();
      // above: the slits, drawn large; 1 millimetre = 400 units
      S("rect", { x: 10, y: 20, width: 640, height: 46, class: "screen" }, g);
      for (const k of X.range(n)) S("rect", { x: 330 + 400 * ((k - (n - 1) / 2) * s - w / 2), y: 20, width: 400 * w, height: 46, class: "slit" }, g);
      // below: 2 metres away, 650 nm; the place v in millimetres belongs to xi = v / 1.3 per millimetre
      const pts = between(-40, 40, 800).map((v) => [v, X.slits(n, w, s, v / 1.3)]);
      for (let i = 0; i < 800; i++) S("rect", { x: px(pts[i][0]), y: 110, width: 0.9, height: 44, fill: `rgba(214,40,40,${Math.min(1, 1.15 * Math.sqrt((pts[i][1] + pts[i + 1][1]) / 2)).toFixed(3)})` }, g);
      path(g, pts.map(([v, i]) => [px(v), 290 - 110 * i]), "curve");
      path(g, [[10, 290], [650, 290]], "axis");
      for (const v of [-3, -2, -1, 0, 1, 2, 3]) text(g, px(10 * v), 318, v === 3 ? "3 cm" : `${v}`.replace("-", "−"));
      says.innerHTML = inline(`${n === 1 ? "One slit" : `${n} slits at a distance of $${s.toFixed(2)}$ millimetres, each`} $${w.toFixed(2)}$ millimetres wide. Along the wall, two metres away, the scale is in centimetres.`);
    };
    box.append(says, slider("The width of a slit", 0.04, 0.24, 0.02, w, (v) => ((w = v), draw())), slider("The distance of two slits", 0.25, 0.6, 0.05, s, (v) => ((s = v), draw())), choice([[1, "One slit"], [2, "Two slits"], [3, "Three slits"]], n, (v) => ((n = v), draw())));
    draw();
  },

  marker(box) {
    let M = 9;
    const R = X.TWINS[0].map((a) => a / 2), svg = picture(box, "0 0 660 250", "The ruler with one more mark, and the list of all distances"), g = group(svg), says = line(), px = (a) => 30 + 24 * a;
    const draw = () => {
      g.replaceChildren();
      S("rect", { x: px(-0.4), y: 30, width: 24 * 9.3, height: 44, rx: 5, class: "wood" }, g);
      for (const a of R) S("rect", { x: px(a) - 3, y: 30, width: 6, height: 30, class: "mark" }, g);
      S("rect", { x: px(M) - 3, y: 24, width: 6, height: 50, class: "mark mark--two" }, g);
      text(g, 30, 130, "the distances, without names", "word word--start");
      path(g, [[30, 200], [650, 200]], "axis");
      const all = X.distances([...R, M]);
      for (const d of all) S("rect", { x: px(d) - 2.5, y: 160, width: 5, height: 40, class: "mark mark--plain" }, g);
      text(g, 30, 230, "0", "word word--start");
      const far = M > 17;
      says.textContent = `The new mark is at ${M.toFixed(1)}. The ruler ends at 8.5. ${far ? "The last six distances belong to the new mark." : "Which distances belong to the new mark?"}`;
    };
    box.append(says, slider("The new mark", 9, 25, 0.1, M, (v) => ((M = v), draw())));
    draw();
  },

  shadows(box) {
    let n = 4, a = 20;
    const svg = picture(box, "0 0 660 400", "Full and hollow points and their two shadows"), g = group(svg), says = line();
    const draw = () => {
      g.replaceChildren();
      const t = (a * Math.PI) / 180, p = X.corners(n).map(([x, y]) => [Math.cos(-t) * x - Math.sin(-t) * y, Math.sin(-t) * x + Math.cos(-t) * y]);
      // the light comes from the left; the figure is turned instead of the light
      const full = p.filter((_, i) => i % 2 === 0), hollow = p.filter((_, i) => i % 2), at = ([x, y]) => [200 + 150 * x, 200 - 150 * y];
      for (const q of p) { const [x, y] = at(q); path(g, [[x, y], [590, y]], "ray"); }
      full.forEach((q) => dot(g, ...at(q), 11, "full")), hollow.forEach((q) => dot(g, ...at(q), 10, "hollow"));
      path(g, [[440, 30], [440, 370]], "axis"), path(g, [[590, 30], [590, 370]], "axis");
      const fall = (set, x0, cls) => { const ys = set.map(([, y]) => y); ys.forEach((y, i) => dot(g, x0 + 17 * ys.slice(0, i).filter((v) => Math.abs(v - y) < 1e-6).length, 200 - 150 * y, 7, cls)); };
      fall(full, 452, "full"), fall(hollow, 602, "hollow");
      const eq = X.same(full.map((q) => q[1]), hollow.map((q) => q[1]));
      says.textContent = `${n} full points and ${n} hollow ones, turned by ${a} degrees. ${eq ? "The two shadows are equal." : "The two shadows are different."}`;
    };
    box.append(says, slider("Turn the points", 0, 180, 1, a, (v) => ((a = v), draw())), choice([[2, "2 and 2"], [3, "3 and 3"], [4, "4 and 4"], [5, "5 and 5"]], n, (v) => ((n = v), draw())));
    draw();
  },

  voices(box) {
    let gap = 1, tune = 4;
    const B = 1, c1 = 4, svg = picture(box, "0 0 660 380", "The frequencies on the wire, and those that the receiver hears"), g = group(svg), says = line(), px = (x) => 60 + 62 * x, hump = { one: (x) => (Math.abs(x) < B ? 1 - Math.abs(x) : 0), two: (x) => (Math.abs(x) < B ? Math.cos((Math.PI * x) / 2) ** 2 * (0.55 + 0.45 * Math.cos(3 * Math.PI * x)) : 0) };
    const draw = () => {
      g.replaceChildren();
      const c = { one: c1, two: c1 + gap };
      text(g, 10, 24, "on the wire", "word word--start");
      S("rect", { x: px(tune - B), y: 36, width: 62 * 2 * B, height: 124, class: "window" }, g);
      for (const k of ["one", "two"]) path(g, between(0, 9.4, 470).map((x) => [px(x), 160 - 100 * hump[k](x - c[k])]), `voice voice--${k}`);
      path(g, [[30, 160], [650, 160]], "axis");
      text(g, 10, 218, "what the receiver hears, moved back to 0", "word word--start");
      // both sidebands fold onto each other: the lower half of the window is turned round onto the upper half
      let much = {};
      for (const k of ["one", "two"]) {
        const h = (x) => (hump[k](tune + x - c[k]) + hump[k](tune - x - c[k])) / 2, pts = between(0, B, 100).map((x) => [x, h(x)]);
        much[k] = Math.max(...pts.map((p) => p[1])) > 0.01;
        if (much[k]) path(g, pts.map(([x, y]) => [px(0) + 300 * x, 340 - 100 * y]), `voice voice--${k}`);
      }
      path(g, [[30, 340], [650, 340]], "axis"), text(g, px(0), 368, "0"), text(g, px(0) + 300, 368, "B"), text(g, 650, 186, "frequency", "word word--end");
      const near = (k) => Math.abs(tune - c[k]) < 0.01;
      says.textContent = !much.one && !much.two ? "Silence." : much.one && much.two ? "Both voices are heard at once." : near(much.one ? "one" : "two") ? `Only the ${much.one ? "first" : "second"} voice is heard, and it is clear.` : `Only the ${much.one ? "first" : "second"} voice is heard, but its frequencies are in the wrong places.`;
    };
    box.append(el('<p class="key"><span class="k-one">the first voice</span> <span class="k-two">the second voice</span></p>'), says, slider("The distance of the two, in units of B", 0, 4, 0.1, gap, (v) => ((gap = v), draw())), slider("Tune the receiver", 3, 8, 0.1, tune, (v) => ((tune = v), draw())));
    draw();
  },

  chain(box) {
    let kind = "even", n = 30;
    const svg = picture(box, "0 0 660 340", "A row of slits, and its light"), g = group(svg), says = line(), px = (x) => 30 + 120 * x;
    const draw = () => {
      g.replaceChildren();
      const x = X.row(kind, n);
      for (const v of x.filter((v) => v < 31)) S("rect", { x: 30 + 20 * v - 2, y: 20, width: 4, height: 44, class: "mark" }, g);
      const pts = between(0, 5.1, 2600).map((q) => [px(q), 290 - 190 * (X.strength(x, q) / (n * n))]);
      path(g, pts, "curve"), path(g, [[30, 290], [645, 290]], "axis");
      for (const k of X.range(6)) text(g, px(k), 318, `${k}`);
      says.textContent = `${n} slits. Above is the beginning of the row, below the strength of the light for each frequency, compared with that straight ahead.`;
    };
    box.append(says, choice([["even", "All steps 1"], ["golden", "Steps 1 and 1.618"], ["dice", "Steps 1 and 2, by chance"]], kind, (v) => ((kind = v), draw())), slider("How many slits", 10, 150, 10, n, (v) => ((n = v), draw())));
    draw();
  },

  darts(box) {
    let k = 1;
    const ms = [3, 5, 7, 9, 11, 13, 15], svg = picture(box, "0 0 660 330", "How the sum of the throws is spread, and the slit"), g = group(svg), says = line(), px = (t) => 330 + 560 * t;
    const draw = () => {
      g.replaceChildren();
      const use = ms.slice(0, k), R = X.reach(use) / 2, f = X.darts(use), top = Math.max(...f.map((p) => p[1]));
      S("rect", { x: px(-0.5), y: 30, width: 560, height: 260, class: "window" }, g);
      path(g, f.filter(([t]) => Math.abs(t) <= 0.56).map(([t, v]) => [px(t), 290 - (190 * v) / 3]), "curve");
      path(g, [[10, 290], [650, 290]], "axis");
      for (const s of [-1, 1]) path(g, [[px(s * R), 268], [px(s * R), 300]], "edge");
      text(g, px(-0.5), 318, "−½"), text(g, px(0), 318, "0"), text(g, px(0.5), 318, "½");
      says.innerHTML = inline(`${k === 1 ? "One dart" : `${k} darts`}, up to $\\frac1{${use.at(-1)}}$. The sum is at most $${R.toFixed(4)}$ in size. The integral is **${R <= 0.5 ? "exactly 1" : X.inside(use).toFixed(14)}**.`);
    };
    box.append(says, slider("The number of darts", 1, 7, 1, k, (v) => ((k = v), draw())), el('<p class="key">The red strokes mark how far the sum can reach.</p>'));
    draw();
  },
};
