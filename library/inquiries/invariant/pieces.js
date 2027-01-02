// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, slider, press, grip, group, inline } from "../draw.js";
import * as X from "./math.js";

const word = (g, x, y, t, cls = "") => (S("text", { x, y, class: cls }, g).textContent = t);
const arrow = (g, [x, y], [u, v], cls) => {
  const l = Math.hypot(u - x, v - y) || 1, a = (u - x) / l, b = (v - y) / l, h = Math.min(18, l);
  S("path", { d: `M${[x, y]}L${[u - h * a, v - h * b]}`, class: cls }, g);
  S("path", { d: `M${[u, v]}L${[u - h * a - 9 * b, v - h * b + 9 * a]}L${[u - h * a + 9 * b, v - h * b - 9 * a]}Z`, class: `${cls}-tip` }, g);
};
/** Bars for the counts c, with the number of every fourth one below. */
const bars = (svg, c, top, cls) => {
  svg.replaceChildren();
  const w = 672 / c.length;
  S("path", { d: "M20 290H700", class: "in-axis" }, svg);
  c.forEach((k, i) => {
    const h = Math.min(270, (270 * k) / top);
    S("rect", { x: 24 + w * i + 3, y: 290 - h, width: w - 6, height: h, class: cls(i) }, svg);
    if (i % 4 === 0) word(svg, 24 + w * (i + 0.5), 318, i);
  });
};

export const pieces = {
  fold(box) {
    let past = [1.2];
    const svg = picture(box, "0 0 720 330", "A sheet of paper and the sheets that came before it"), says = line();
    const names = { fold: "folded", cut: "cut", add: "grown" };
    const draw = (said) => {
      svg.replaceChildren();
      const r = past.at(-1), h = Math.min(190, 600 / r), w = h * r, x = 360 - w / 2, y = 105 - h / 2;
      S("rect", { x, y, width: w, height: h, class: "in-sheet" }, svg);
      const row = past.slice(-6, -1);
      row.forEach((q, i) => { const k = Math.min(62, 104 / q), u = 72 + 144 * i; S("rect", { x: u - (k * q) / 2, y: 255 - k / 2, width: k * q, height: k, class: "in-old" }, svg), word(svg, u, 318, q.toFixed(3)); });
      const now = `The sides are as $${r.toFixed(3)} : 1$.`;
      says.innerHTML = inline(said || (past.length === 1 ? now : `${now} Below are the sheets before it.`));
    };
    const go = (k) => () => {
      const r = past.at(-1);
      if (k === "cut" && r - 1 < 0.02) return draw("The sheet is a square, or nearly one, and nothing is left if one cuts a square off.");
      past.push(X.moves[k](r)), draw();
    };
    const first = slider("Another sheet to begin with", 1, 2, 0.001, 1.2, (v) => ((past = [v]), draw()));
    box.append(says, buttons([["Fold", go("fold")], ["Cut off a square", go("cut")], ["Add a square", go("add")]]), first);
    draw();
  },

  turn(box) {
    const m = 0.8, s = 1.1, al = 0.42;
    let w = 0.3, th = 1.2, found = [];
    const svg = picture(box, "0 0 560 500", "A vector on a circle, and where the operator takes it"), says = line();
    svg.removeAttribute("role");
    const R = 110, O = [280, 250], at = (x, y) => [O[0] + R * x, O[1] - R * y];
    const layer = group(svg);
    const T = () => X.table({ s, p: m * Math.cos(2 * al), q: m * Math.sin(2 * al), w });
    const g = grip(svg, { label: () => `The vector v, at ${Math.round((th * 180) / Math.PI)} degrees`, cls: "in-grip", step: 8, at: () => at(Math.cos(th), Math.sin(th)), to: ([x, y]) => {
      if (Math.hypot(x - O[0], y - O[1]) < 5) return;
      th = Math.atan2(O[1] - y, x - O[0]);
      for (const a of X.lines(T())) for (const b of [a, a - Math.PI]) if (Math.abs(b - th) < 0.035) { th = b; if (!found.includes(a)) found.push(a); }
      draw();
    } });
    const draw = () => {
      layer.replaceChildren();
      S("circle", { cx: O[0], cy: O[1], r: R, class: "in-round" }, layer);
      for (const a of found) S("path", { d: `M${at(2.2 * Math.cos(a), 2.2 * Math.sin(a))}L${at(-2.2 * Math.cos(a), -2.2 * Math.sin(a))}`, class: "in-gold" }, layer);
      const v = [Math.cos(th), Math.sin(th)], t = X.act(T(), v), on = Math.abs(v[0] * t[1] - v[1] * t[0]) < 1e-9, f = v[0] * t[0] + v[1] * t[1];
      arrow(layer, O, at(...t), "in-image"), arrow(layer, O, at(...v), "in-v");
      const l = Math.hypot(...t) || 1, e = at(t[0] * (1 + 0.24 / l), t[1] * (1 + 0.24 / l));
      word(layer, e[0], e[1] + 7, "Tv");
      g.draw();
      const k = found.length;
      says.innerHTML = inline(on ? `Both lie on one line: $Tv = ${f.toFixed(2)}\\,v$. ${k === 2 ? "You have found two lines." : "Is there another line?"}` : k ? `You have found ${k === 1 ? "one line" : "two lines"}. Go on, or change the strength of the turn.` : "No line has been found yet for this turn. Pull $v$ round the circle.");
    };
    box.append(says, slider("Strength of the turn", 0, 1.2, 0.05, w, (v) => ((w = v), (found = []), draw())));
    draw();
  },

  chance(box) {
    let n = 0, good = 0;
    const svg = picture(box, "0 0 520 460", "Points on a ball, one for each operator"), says = line();
    S("circle", { cx: 260, cy: 230, r: 210, class: "in-ball" }, svg);
    const layer = group(svg);
    const tell = () => (says.innerHTML = inline(n ? `Of $${n}$ ${n === 1 ? "operator" : "operators"} $${good}$ ${good === 1 ? "keeps" : "keep"} a line. That is $${((100 * good) / n).toFixed(1)}$ percent.` : "No operator has been chosen yet."));
    const more = (k) => () => {
      for (let i = 0; i < k; i++) {
        const t = [0, 0, 0, 0].map(X.bell), { p, q, w } = X.parts(t), l = Math.hypot(p, q, w), ok = X.keeps(t), c = 0.3;
        const x = p / l, y = (w / l) * Math.cos(c) - (q / l) * Math.sin(c), z = (q / l) * Math.cos(c) + (w / l) * Math.sin(c);
        n++, (good += ok);
        S("circle", { cx: 260 + 210 * x, cy: 230 - 210 * y, r: z > 0 ? 5 : 3, class: `${ok ? "in-yes" : "in-no"}${z > 0 ? "" : " in-far"}` }, layer);
      }
      while (layer.childElementCount > 1500) layer.firstChild.remove();
      tell();
    };
    box.append(says, buttons([["Choose one", more(1)], ["Choose a hundred", more(100)], ["Start again", () => ((n = good = 0), layer.replaceChildren(), tell())]]));
    tell();
  },

  urns(box) {
    const n = 20, G = 400;
    let games, m;
    const svg = picture(box, "0 0 720 360", "How many of the games have a given number of balls on the left"), says = line();
    const draw = () => {
      const c = Array(n + 1).fill(0);
      for (const k of games) c[k]++;
      bars(svg, c, 160, () => "in-bar"), word(svg, 360, 350, "balls on the left");
      says.innerHTML = inline(`${m ? `After $${m}$ ${m === 1 ? "step" : "steps"}` : "At the beginning"} there are on average $${(games.reduce((a, b) => a + b, 0) / G).toFixed(2)}$ balls on the left.`);
    };
    const go = (k) => () => { for (let i = 0; i < k; i++) games = games.map((x) => X.draw(x, n)); m += k; draw(); };
    const start = () => ((games = Array(G).fill(n)), (m = 0), draw());
    box.append(says, buttons([["One step", go(1)], ["Ten steps", go(10)], ["Start again", start]]));
    start();
  },

  drift(box) {
    const N = 20, G = 200;
    let ponds, m;
    const svg = picture(box, "0 0 720 360", "How many of the ponds have a given number of red fish"), says = line();
    const draw = () => {
      const c = Array(N + 1).fill(0);
      for (const k of ponds) c[k]++;
      bars(svg, c, 110, (i) => (i === 0 ? "in-blue" : i === N ? "in-red" : "in-bar")), word(svg, 360, 350, "red fish");
      const red = ponds.reduce((a, b) => a + b, 0) / G, two = ponds.reduce((a, x) => a + x * (N - x), 0) / G;
      says.innerHTML = inline(`${m ? `After $${m}$ ${m === 1 ? "year" : "years"}` : "At the beginning"} a pond has on average $${red.toFixed(2)}$ red fish and $${two.toFixed(1)}$ pairs of a red and a blue one.`);
    };
    const go = (k) => () => { for (let i = 0; i < k; i++) ponds = ponds.map((x) => X.year(x, N)); m += k; draw(); };
    const start = () => ((ponds = Array(G).fill(N / 2)), (m = 0), draw());
    box.append(says, buttons([["One year", go(1)], ["Ten years", go(10)], ["Start again", start]]));
    start();
  },

  count(box) {
    const list = X.subspaces(4);
    let T = [[1, 1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0]];
    const svg = picture(box, "0 0 560 470", "A table of noughts and ones, and how many subspaces it keeps"), says = line("The space itself and $0$ are always kept. What about the others?");
    svg.removeAttribute("role");
    const cells = T.map((r, i) => r.map((_, j) => {
      const g = group(svg), x = 148 + 68 * j, y = 10 + 68 * i;
      const b = S("rect", { x, y, width: 60, height: 60, rx: 8 }, g), t = S("text", { x: x + 30, y: y + 40, class: "in-big" }, g);
      press(g, `Row ${i + 1}, column ${j + 1}`, () => ((T[i][j] ^= 1), draw()));
      return [b, t];
    }));
    word(svg, 280, 330, "kept subspaces of dimension");
    const out = [0, 1, 2, 3, 4].map((k) => { word(svg, 80 + 100 * k, 370, k); S("rect", { x: 38 + 100 * k, y: 388, width: 84, height: 62, class: "in-out" }, svg); return S("text", { x: 80 + 100 * k, y: 430, class: "in-big" }, svg); });
    const draw = () => {
      cells.forEach((r, i) => r.forEach(([b, t], j) => (b.setAttribute("class", T[i][j] ? "in-one" : "in-nought"), (t.textContent = T[i][j]))));
      X.kept(T, list).forEach((c, k) => (out[k].textContent = c));
    };
    box.append(says, buttons([["A table by chance", () => ((T = T.map((r) => r.map(() => +(Math.random() < 0.5)))), draw())], ["Only noughts", () => ((T = T.map((r) => r.map(() => 0))), draw())]]));
    draw();
  },
};
