// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "word") => (S("text", { x, y, class: cls }, svg).textContent = text);
const names = (o) => Object.entries(o).map(([k, v]) => [k, v.name]);
const arrow = (svg, [x, y], [u, v], cls) => {
  const d = Math.hypot(u, v);
  if (d < 2) return;
  const a = u / d, b = v / d, k = Math.min(16, d * 0.6);
  S("line", { x1: x, y1: y, x2: x + u - a * k * 0.8, y2: y + v - b * k * 0.8, class: cls }, svg);
  S("polygon", { points: pts([[x + u, y + v], [x + u - a * k - b * k * 0.45, y + v - b * k + a * k * 0.45], [x + u - a * k + b * k * 0.45, y + v - b * k - a * k * 0.45]]), class: `${cls} tip` }, svg);
};

export const pieces = {
  glass(box) {
    let kind = "pulled", a = [0.55, -0.35], power = 2;
    const two = el('<div class="two"></div>');
    const table = picture(two, "-210 -210 420 420", "The sheet on the table"), lens = picture(two, "-110 -110 220 220", "What one sees through the glass");
    const under = group(table, {}), says = line();
    const U = 100, at = ([x, y]) => [U * x, -U * y];
    const hand = grip(table, {
      label: () => `The glass is at the place ${a[0].toFixed(2)}, ${a[1].toFixed(2)} of the paper`,
      cls: "hand",
      step: 8,
      at: () => at(X.sheets[kind].f(a)),
      to: ([x, y]) => {
        a = X.back(X.sheets[kind].f, [x / U, -y / U]);
        const d = X.besideCrease(a);
        if (kind === "folded" && Math.abs(d) < 0.05) a = [a[0] - d * Math.cos(0.5), a[1] - d * Math.sin(0.5)];
        draw();
      },
    });
    const draw = () => {
      const f = X.sheets[kind].f;
      under.replaceChildren(), lens.replaceChildren();
      for (let i = -15; i <= 15; i += 3)
        for (const turn of [0, 1]) {
          const p = [];
          for (let j = -60; j <= 60; j++) p.push(at(f(turn ? [i / 10, j / 40] : [j / 40, i / 10])));
          S("polyline", { points: pts(p), class: turn ? "net net--up" : "net" }, under);
        }
      const R = 0.5 / power, o = f(a), clip = S("clipPath", { id: "round" }, S("defs", {}, lens));
      S("circle", { r: 100 }, clip);
      const inner = S("g", { "clip-path": "url(#round)" }, lens), k = 100 / R / 1.0;
      S("circle", { r: 100, class: "disc" }, lens).before(inner);
      for (let i = -12; i <= 12; i++)
        for (const turn of [0, 1]) {
          const p = [], s = (i * R) / 3;
          for (let j = -80; j <= 80; j++) {
            const t = (j * R) / 20, q = f(turn ? [a[0] + s, a[1] + t] : [a[0] + t, a[1] + s]);
            p.push([(q[0] - o[0]) * k, -(q[1] - o[1]) * k]);
          }
          S("polyline", { points: pts(p), class: turn ? "net net--up" : "net" }, inner);
        }
      S("circle", { r: 3.5, class: "dot" }, inner);
      hand.draw();
      const d = Math.abs(X.besideCrease(a));
      says.innerHTML = inline(
        kind === "folded" && d < 1e-9
          ? "The glass is on the crease. The net has a corner, however strong the glass is."
          : kind === "folded" && d < R
            ? "The crease runs through the glass, but not through its middle. Make the glass stronger."
            : kind === "folded"
              ? "The crease is outside of the glass. The net is made of equal squares."
              : `Enlarged $${power}$ times. For steps as long as the glass is wide from the middle, the rest is at most $${X.rest(f, a, R).toFixed(4)}$ of the step.`,
      );
    };
    box.append(two, says, slider("How strong the glass is", 0, 6, 1, 1, (v) => ((power = [1, 2, 5, 10, 20, 50, 100][v]), draw())), choice(names(X.sheets), kind, (k) => ((kind = k), (a = k === "folded" ? [0.6, 0.35] : [0.55, -0.35]), draw())));
    draw();
  },

  towns(box) {
    let kind = "three", p = [420, 300];
    const svg = picture(box, "0 0 700 470", "The houses and the meeting point"), under = group(svg, {}), says = line();
    const put = ([x, y]) => ((p = [Math.max(20, Math.min(680, x)), Math.max(20, Math.min(450, y))]), draw());
    const hand = grip(svg, { label: () => `The meeting point, ${Math.round(p[0])}, ${Math.round(p[1])}`, cls: "hand", step: 4, at: () => p, to: put });
    const draw = () => {
      under.replaceChildren();
      const list = X.houses[kind].at, near = list.find((h) => Math.hypot(h[0] - p[0], h[1] - p[1]) < 9);
      if (near) p = near;
      for (const h of list) {
        S("line", { x1: h[0], y1: h[1], x2: p[0], y2: p[1], class: "way" }, under);
        S("path", { d: `M${h[0] - 13} ${h[1] + 13}v-16l13 -12l13 12v16z`, class: "house" }, under);
      }
      const u = X.units(list, p), s = u.reduce((a, b) => [a[0] + b[0], a[1] + b[1]], [0, 0]), size = Math.hypot(...s);
      for (const v of u) arrow(under, p, [70 * v[0], 70 * v[1]], "unit");
      arrow(under, p, [70 * s[0], 70 * s[1]], "sum");
      hand.draw();
      const sum = X.total(list, p) / 100, less = sum - X.total(list, X.best(list)) / 100;
      says.innerHTML = inline(
        `The ways together: $${sum.toFixed(3)}$ kilometres. ` +
          (near ? `You are at a house. The arrows from the others have a sum of the length $${size.toFixed(2)}$.` : `The sum of the arrows has the length $${size.toFixed(2)}$.${less < 0.0005 ? " No place is better by more than half a metre." : ""}`),
      );
    };
    box.append(says, choice(names(X.houses), kind, (k) => ((kind = k), (p = k === "flat" ? [330, 330] : [420, 300]), draw())));
    draw();
  },

  beach(box) {
    const straight = [12.5, 25, 37.5];
    let c = [...straight], hands = [];
    const svg = picture(box, "0 0 700 520", "Four strips and the way through them"), under = group(svg, {}), says = line(), list = el('<ol class="strips"></ol>');
    const k = 12, at = (x, i) => [50 + k * x, 30 + 115 * i], best = X.time(X.fastest());
    X.strips.forEach((_, i) => S("rect", { x: 0, y: 30 + 115 * i, width: 700, height: 115, class: `strip strip${i}` }, under));
    const way = S("polyline", { class: "path" }, under);
    X.strips.forEach(([name, v], i) => word(under, 14, 56 + 115 * i, `${name}, ${v} metres per second`));
    S("circle", { cx: at(0, 0)[0], cy: at(0, 0)[1], r: 9, class: "dot" }, under);
    S("circle", { cx: at(50, 4)[0], cy: at(50, 4)[1], r: 9, class: "goal" }, under);
    hands = [0, 1, 2].map((i) => grip(svg, { label: () => `Crossing point ${i + 1}, at ${c[i].toFixed(1)} metres`, cls: "hand", step: 3, at: () => at(c[i], i + 1), to: ([x]) => ((c[i] = Math.max(0, Math.min(50, (x - 50) / k))), draw()) }));
    const draw = () => {
      way.setAttribute("points", pts([at(0, 0), ...c.map((x, i) => at(x, i + 1)), at(50, 4)]));
      hands.forEach((h) => h.draw());
      const t = X.time(c);
      says.innerHTML = inline(`This way takes $${t.toFixed(2)}$ seconds.${t - best < 0.02 ? " No way is faster by more than two hundredths of a second." : ""}`);
      list.replaceChildren(...X.shares(c).map((s, i) => el(`<li><span>${X.strips[i][0]}</span><b>${s.toFixed(3).replace("-", "−")}</b></li>`)));
    };
    box.append(says, list, buttons([["The straight way", () => ((c = [...straight]), draw())]]));
    draw();
  },

  vase(box) {
    let a = 40, t = 0.3;
    const svg = picture(box, "-250 -430 500 510", "The vase with the string"), says = line();
    const tilt = 0.32, U = 175, at = (z, w) => { const r = X.radius(z); return [U * r * Math.sin(w), -U * 0.72 * z * Math.cos(tilt) * 1.05 + U * r * Math.cos(w) * Math.sin(tilt) + 20]; };
    const ring = (z, cls) => { const p = []; for (let i = 0; i <= 60; i++) p.push(at(z, (i * Math.PI) / 30)); return S("polyline", { points: pts(p), class: cls }, svg); };
    const draw = () => {
      svg.replaceChildren();
      const way = X.string(a), i = Math.round(t * (way.length - 1)), left = [], right = [];
      for (let j = 0; j <= 60; j++) left.push(at((j * X.TOP) / 60, -Math.PI / 2)), right.push(at((j * X.TOP) / 60, Math.PI / 2));
      const foot = [], n = 30;
      for (let j = 0; j <= n; j++) foot.push(at(0, Math.PI / 2 - (j * Math.PI) / n));
      S("polygon", { points: pts([...left.reverse(), ...foot.reverse(), ...right]), class: "clay" }, svg);
      for (const z of [0, 1, 2.2, 3]) ring(z, z === 1 || z === 2.2 ? "ring ring--mark" : "ring");
      let run = [], front = null;
      const put = () => run.length > 1 && S("polyline", { points: pts(run), class: front ? "cord" : "cord cord--back" }, svg);
      for (let j = 0; j < way.length; j += 4) {
        const f = Math.cos(way[j][1]) >= 0, p = at(way[j][0], way[j][1]);
        if (f !== front) run.push(p), put(), (run = [p]), (front = f);
        else run.push(p);
      }
      put();
      const m = X.measure(way, i), p = at(way[i][0], way[i][1]);
      S("circle", { cx: p[0], cy: p[1], r: 9, class: Math.cos(way[i][1]) >= 0 ? "dot" : "dot dot--back" }, svg);
      const deg = (m.angle * 180) / Math.PI;
      says.innerHTML = inline(`At the point: $r = ${(10 * m.r).toFixed(2)}$ centimetres, the angle is $${deg.toFixed(1).replace("-", "{-}")}$ degrees, and $r\\cos\\alpha = ${(10 * m.r * Math.cos(m.angle)).toFixed(2)}$.`);
    };
    box.append(says, slider("The angle at the start", 5, 88, 1, a, (v) => ((a = v), draw())), slider("Go along the string", 0, 1, 0.005, t, (v) => ((t = v), draw())), el(`<p class="quiet">${inline("The string starts at the widest circle, where $r = 10$. At the neck $r = 4.4$. Behind the vase it is drawn pale.")}</p>`));
    draw();
  },

  peel(box) {
    let kind = "six", t = 40, apart = false;
    const svg = picture(box, "0 0 700 380", "A polygon with its peel"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const p = X.shapes[kind].at, at = ([x, y]) => [110 + x, 300 - y], A = X.area(p) / 1e4, L = X.edge(p) / 100, T = t / 100;
      p.forEach(([x, y], i) => {
        const [u, v] = p[(i + 1) % p.length], d = Math.hypot(u - x, v - y), n = [((v - y) / d) * t, (-(u - x) / d) * t];
        S("polygon", { points: pts([[x, y], [u, v], [u + n[0], v + n[1]], [x + n[0], y + n[1]]].map(at)), class: "strip-of" }, svg);
      });
      X.turns(p).forEach(([s, e], i) => {
        const [cx, cy] = apart ? [470, 110] : p[i], q = [[cx, cy]];
        for (let j = 0; j <= 20; j++) { const w = s + ((e - s) * j) / 20; q.push([cx + t * Math.cos(w), cy + t * Math.sin(w)]); }
        S("polygon", { points: pts(q.map(at)), class: "wedge" }, svg);
      });
      S("polygon", { points: pts(p.map(at)), class: "core" }, svg);
      says.innerHTML = inline(`$${A.toFixed(2)} + ${L.toFixed(2)}\\cdot${T.toFixed(2)} + \\pi\\cdot${T.toFixed(2)}^2 = ${(A + L * T + Math.PI * T * T).toFixed(3)}$`);
    };
    box.append(says, slider("The thickness $t$", 2, 90, 1, t, (v) => ((t = v), draw())), buttons([["Put the corners together, or back", () => ((apart = !apart), draw())]]), choice(names(X.shapes), kind, (k) => ((kind = k), draw())));
    draw();
  },

  wilkinson(box) {
    let k = 0;
    const powers = [0, 45, 40, 36, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23], svg = picture(box, "0 0 1000 420", "The zeros in the plane"), says = line(), known = {};
    const at = ([x, y]) => [30 + 43 * x, 210 - 52 * y];
    const draw = () => {
      svg.replaceChildren();
      S("line", { x1: 0, x2: 1000, y1: 210, y2: 210, class: "axis" }, svg);
      for (let r = 1; r <= 20; r++) {
        const [x, y] = at([r, 0]);
        S("circle", { cx: x, cy: y, r: 13, class: "old" }, svg);
        if (r % 5 === 0 || r === 1) word(svg, x, 262, r, "word word--mid");
      }
      const d = k ? -(2 ** -powers[k]) : 0, z = (known[k] ??= X.zeros(d)), off = z.filter(([, y]) => Math.abs(y) > 1e-4).length;
      for (const p of z) { const [x, y] = at(p); S("circle", { cx: x, cy: y, r: 6.5, class: "dot" }, svg); }
      says.innerHTML = inline(k ? `$${(-210 + d).toFixed(13).replace("-", "{-}")}$ in the place of $-210$. ${off ? `$${off}$ of the $20$ zeros have left the line.` : "All zeros are still on the line."}` : "Nothing is changed.");
    };
    box.append(says, slider("The change", 0, powers.length - 1, 1, k, (v) => ((k = v), draw())));
    draw();
  },

  sand(box) {
    let kind = "triangle", p = [330, 250];
    const svg = picture(box, "0 0 700 440", "The plate from above, with lines of equal height"), under = group(svg, {}), says = line(), drawn = {};
    const hand = grip(svg, { label: () => `The point ${Math.round(p[0])}, ${Math.round(p[1])}`, cls: "hand", step: 5, at: () => p, to: (q) => X.inside(X.plates[kind].at, q) && ((p = q), draw()) });
    const heap = () => {
      if (drawn[kind]) return drawn[kind];
      const W = 700, H = 440, cv = el(`<canvas width="${W}" height="${H}"></canvas>`), c = cv.getContext("2d"), im = c.createImageData(W, H), P = X.plates[kind].at;
      for (let y = 0; y < H; y++)
        for (let x = 0; x < W; x++) {
          if (!X.inside(P, [x + 0.5, y + 0.5])) continue;
          const f = X.feet(P, [x + 0.5, y + 0.5]), d = f[0].d, two = f.some((g) => g.d < d + 1.6 && Math.hypot(g.n[0] - f[0].n[0], g.n[1] - f[0].n[1]) > Math.max(3, 0.1 * d));
          const ring = Math.abs(((d + 10) % 20) - 10) < 0.8;
          im.data.set(two ? [90, 62, 20, 255] : ring ? [176, 142, 84, 255] : [240, 222 - d * 0.18, 180 - d * 0.35, 255], 4 * (y * W + x));
        }
      c.putImageData(im, 0, 0);
      return (drawn[kind] = cv.toDataURL());
    };
    const draw = () => {
      under.replaceChildren();
      S("image", { href: heap(), x: 0, y: 0, width: 700, height: 440 }, under);
      S("polygon", { points: pts(X.plates[kind].at), class: "frame" }, under);
      const near = X.nearest(X.plates[kind].at, p, 2.5);
      for (const { n } of near) {
        S("line", { x1: n[0], y1: n[1], x2: p[0], y2: p[1], class: "way" }, under);
        S("circle", { cx: n[0], cy: n[1], r: 7, class: "foot" }, under);
        const d = Math.hypot(p[0] - n[0], p[1] - n[1]);
        if (d > 1) arrow(under, p, [((p[0] - n[0]) / d) * 60, ((p[1] - n[1]) / d) * 60], "sum");
      }
      hand.draw();
      says.innerHTML = inline(near.length === 1 ? `The height is $${(near[0].d / 20).toFixed(1)}$. One point of the edge is the nearest. The arrow shows where the heap rises.` : `The height is $${(near[0].d / 20).toFixed(1)}$. As far as the picture can tell, ${near.length === 2 ? "two" : near.length === 3 ? "three" : "several"} points of the edge are equally near.`);
    };
    box.append(says, choice(names(X.plates), kind, (k) => ((kind = k), (p = k === "corner" ? [200, 250] : [330, 250]), draw())));
    draw();
  },
};
