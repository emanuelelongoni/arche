// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(2)},${y.toFixed(2)}`).join(" ");
const word = (svg, x, y, text, cls = "word") => (S("text", { x, y, class: cls }, svg).textContent = text);
const names = (o) => Object.entries(o).map(([k, v]) => [k, v.name]);
const tex = (v, d) => v.toFixed(d).replace("-", "{-}");

export const pieces = {
  forecast(box) {
    let x = [0, 0, 0];
    const svg = picture(box, "0 0 700 440", "The readings, the curve through them, and the forecast"), says = line();
    const draw = (hold) => {
      svg.replaceChildren();
      const n = x.length, most = 2 ** n - 1, sx = (t) => 60 + ((t - 1) * 560) / n, sy = (y) => 210 - (y * 185) / Math.max(3, most);
      S("line", { x1: 0, x2: 700, y1: 210, y2: 210, class: "axis" }, svg);
      const p = [];
      for (let i = 0; i <= 160; i++) { const t = 1 + (n * i) / 160; p.push([sx(t), sy(X.through(x, t))]); }
      S("polyline", { points: pts(p), class: "curve" }, svg);
      const f = X.through(x, n + 1);
      S("line", { x1: sx(n + 1), x2: sx(n + 1), y1: sy(-most), y2: sy(most), class: "reach" }, svg);
      S("circle", { cx: sx(n + 1), cy: sy(f), r: 11, class: "goal" }, svg);
      const all = x.map((v, i) => {
        const g = S("g", {}, svg);
        S("rect", { x: sx(i + 1) - 30, y: 130, width: 60, height: 160, class: "touch" }, g);
        S("circle", { cx: sx(i + 1), cy: sy(v), r: 11, class: "dot" }, g);
        word(g, sx(i + 1), 320, i === n - 1 ? "today" : `day ${i + 1}`, "word word--mid");
        press(g, `Day ${i + 1}, error ${v}. Press to change it`, () => ((x[i] = v === 1 ? -1 : v + 1), draw(i)));
        return g;
      });
      word(svg, sx(n + 1), 430, "tomorrow", "word word--mid");
      if (hold !== undefined) all[hold].focus();
      const list = x.map((v) => tex(v, 0)).join(",\\ ");
      says.innerHTML = inline(`Errors: $${list}$. The forecast is wrong by $${tex(f, 0)}$. The line on the right shows how far it can go, from $-${most}$ to $${most}$.`);
    };
    box.append(says, slider("How many days", 2, 5, 1, 3, (v) => ((x = Array(v).fill(0)), draw())), buttons([["Let the enemy choose", () => ((x = X.factors(x.length).map(Math.sign)), draw())], ["No errors", () => ((x = x.map(() => 0)), draw())]]));
    draw();
  },

  room(box) {
    let lamp = [1.2, 2.9], k = 0, rho = 0.7;
    const svg = picture(box, "-20 -20 640 440", "A room from above, with a lamp"), under = group(svg, {}), says = line(), U = 100;
    const nx = 60, ny = 40, cv = el(`<canvas width="${nx}" height="${ny}"></canvas>`), c = cv.getContext("2d"), seen = [];
    for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) seen.push(X.patches.map((p) => X.angle([(X.W * (i + 0.5)) / nx, (X.H * (j + 0.5)) / ny], p) / (2 * Math.PI)));
    const shade = (v) => { const t = 1 - Math.exp(-7 * v); return [18 + 237 * t, 16 + 214 * t, 40 + 120 * t]; };
    const hand = grip(svg, { label: () => `The lamp, ${lamp[0].toFixed(1)}, ${lamp[1].toFixed(1)}`, cls: "hand", step: 10, at: () => [U * lamp[0], U * lamp[1]], to: ([x, y]) => ((lamp = [Math.max(0.3, Math.min(X.W - 0.3, x / U)), Math.max(0.3, Math.min(X.H - 0.3, y / U))]), draw()) });
    const draw = () => {
      const b = X.echo(lamp, rho, k), end = X.echo(lamp, rho, 400), sum = (l) => l.reduce((s, v, i) => s + v * X.long(X.patches[i]), 0), im = c.createImageData(nx, ny);
      seen.forEach((row, i) => { const [r, g, l] = shade(row.reduce((s, a, j) => s + a * b[j], 0)); im.data.set([r, g, l, 255], 4 * i); });
      c.putImageData(im, 0, 0);
      under.replaceChildren();
      S("image", { href: cv.toDataURL(), x: 0, y: 0, width: 600, height: 400, preserveAspectRatio: "none" }, under);
      X.patches.forEach((p, i) => S("line", { x1: U * p.a[0], y1: U * p.a[1], x2: U * p.b[0], y2: U * p.b[1], class: "wall", style: `stroke:rgb(${shade(b[i]).map(Math.round)})` }, under));
      hand.draw();
      const part = sum(b) / sum(end);
      says.innerHTML = inline(`${k === 0 ? "Only the light that comes directly from the lamp and is thrown back once into the room" : `$${k}$ ${k === 1 ? "reflection" : "reflections"} more`}. This is $${(100 * part).toFixed(1)}$ percent of all the light that the walls give in the end.`);
    };
    box.append(says, slider("Further reflections", 0, 20, 1, k, (v) => ((k = v), draw())), slider("The share $\\rho$", 0.1, 0.95, 0.05, rho, (v) => ((rho = v), draw())));
    draw();
  },

  switching(box) {
    let way = [[1, 1]], order = "";
    const svg = picture(box, "-260 -260 520 520", "The disturbance as a point of the plane"), says = line();
    const go = (m, name) => () => { if (order.length < 40) (way = [...way, X.act(m, way.at(-1))]), (order += name); draw(); };
    const draw = () => {
      svg.replaceChildren();
      const last = way.slice(-8), most = Math.max(...last.map((p) => Math.hypot(...p))), unit = 10 ** Math.floor(Math.log10(most / 0.6)), k = 225 / most;
      S("line", { x1: -260, x2: 260, y1: 0, y2: 0, class: "axis" }, svg), S("line", { y1: -260, y2: 260, x1: 0, x2: 0, class: "axis" }, svg);
      for (const m of [1, 2, 5]) if (m * unit * k < 245) { S("circle", { r: m * unit * k, class: "ring" }, svg); if (m * unit * k > 40) word(svg, 6, m * unit * k - 6, String(+(m * unit).toPrecision(1))); }
      const q = last.map(([x, y]) => [k * x, -k * y]);
      S("polyline", { points: pts(q), class: "path" }, svg);
      q.forEach(([x, y], i) => S("circle", { cx: x, cy: y, r: i === q.length - 1 ? 11 : 6, class: i === q.length - 1 ? "goal" : "dot" }, svg));
      const now = Math.hypot(...way.at(-1));
      says.innerHTML = inline(`${order ? `The order so far: ${order.length > 24 ? "… " : ""}${order.slice(-24)}. ` : "Nothing is pressed yet. "}The distance from $0$ is $${now >= 1e6 || now < 1e-3 ? now.toExponential(2).replace(/e([+-])(\d+)/, (_, s, d) => `\\cdot10^{${s === "-" ? "-" : ""}${d}}`) : now.toFixed(3)}$.${order.length >= 40 ? " Forty presses are enough." : ""}`);
    };
    box.append(says, buttons([["A", go(X.A, "A")], ["B", go(X.B, "B")], ["One step back", () => { if (order) (way = way.slice(0, -1)), (order = order.slice(0, -1)); draw(); }], ["Start again", () => ((way = [[1, 1]]), (order = ""), draw())]]));
    draw();
  },

  corner(box) {
    let n = 4;
    const svg = picture(box, "0 0 480 480", "The table of the difference"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const m = X.corner(n), u = 480 / n;
      m.forEach((r, i) => r.forEach((v, j) => {
        S("rect", { x: j * u + 2, y: i * u + 2, width: u - 4, height: u - 4, class: v === 0 ? "cell" : v === 1 ? "cell cell--one" : "cell cell--bad" }, svg);
        S("text", { x: (j + 0.5) * u, y: (i + 0.5) * u, class: v ? "digit digit--on" : "digit", style: `font-size:${Math.min(40, u * 0.42)}px` }, svg).textContent = String(v).replace("-", "−");
      }));
      says.innerHTML = inline(`On the diagonal $1$ stands $${n - 1}$ times, and in the corner $-${n - 1}$. The sum is $0$.`);
    };
    box.append(says, slider("Rows and columns", 2, 9, 1, n, (v) => ((n = v), draw())));
    draw();
  },

  weights(box) {
    let rule = "mean", list = "jump";
    const svg = picture(box, "0 0 700 400", "The list below and the new list above"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const x = Array.from({ length: X.N }, (_, i) => X.lists[list].x(i + 1, rule)), y = X.apply(rule, x), sx = (i) => 20 + (660 * i) / (X.N - 1);
      for (const [v, mid, cls, name] of [[y, 110, "new", "the new list"], [x, 310, "old", "the list"]]) {
        const most = Math.max(1.2, ...v.map(Math.abs)), sy = (a) => mid - (a * 75) / most;
        S("line", { x1: 0, x2: 700, y1: mid, y2: mid, class: "axis" }, svg);
        v.forEach((a, i) => S("circle", { cx: sx(i), cy: sy(a), r: 2.6, class: cls }, svg));
        word(svg, 4, mid - 84, name);
      }
      const size = (n) => { let s = 0; for (let k = 1; k <= n; k++) s += Math.abs(X.rules[rule].m(n, k)); return s; };
      says.innerHTML = inline(`The new list ends with $y_{400} = ${tex(y.at(-1), 3)}$. In this line the sizes of the entries add up to $${size(X.N).toFixed(2)}$, and in the hundredth line to $${size(100).toFixed(2)}$.`);
    };
    box.append(says, choice(names(X.rules), rule, (r) => ((rule = r), draw())), choice(names(X.lists), list, (l) => ((list = l), draw())));
    draw();
  },

  windows(box) {
    let kind = "jump", n = 5;
    const svg = picture(box, "0 0 700 230", "The beginning of the list, and the means of its windows"), says = line(), made = {};
    const draw = () => {
      svg.replaceChildren();
      const x = (made[kind] ??= X.strings[kind].make()), [lo, hi] = X.windows(x, n), at = (v) => 30 + 640 * v;
      for (let i = 0; i < 128; i++) S("rect", { x: 14 + (i % 64) * 10.5, y: 14 + 34 * Math.floor(i / 64), width: 9, height: 26, class: x[i] ? "bit bit--on" : "bit" }, svg);
      S("line", { x1: 30, x2: 670, y1: 150, y2: 150, class: "axis" }, svg);
      for (const [v, t] of [[0, "0"], [0.5, "½"], [1, "1"]]) S("line", { x1: at(v), x2: at(v), y1: 140, y2: 160, class: "axis" }, svg), word(svg, at(v), 198, t, "word word--mid");
      S("line", { x1: at(lo), x2: at(hi), y1: 150, y2: 150, class: "span" }, svg);
      for (const v of [lo, hi]) S("circle", { cx: at(v), cy: 150, r: 8, class: "goal" }, svg);
      says.innerHTML = inline(`Windows of the length $${n}$ within the first $200\\,000$ entries: the smallest mean is $${lo.toFixed(3)}$, the largest $${hi.toFixed(3)}$.`);
    };
    const sizes = [1, 2, 3, 5, 7, 10, 15, 20, 30, 40, 50];
    box.append(says, slider("The length of the window", 0, sizes.length - 1, 1, 3, (v) => ((n = sizes[v]), draw())), choice(names(X.strings), kind, (k) => ((kind = k), draw())));
    draw();
  },

  polynomial(box) {
    let kind = "three", turn = 1, s = 0.3;
    const svg = picture(box, "-250 -250 500 500", "The values of the polynomial on the circle"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const a = X.polys[kind].a, M = X.top(a), norm = X.norm2(X.at(a, X.machine(turn, s))), k = 225 / M, p = [];
      for (let i = 0; i <= 360; i++) { const [x, y] = X.value(a, (i * Math.PI) / 180); p.push([k * x, -k * y]); }
      S("line", { x1: -250, x2: 250, y1: 0, y2: 0, class: "axis" }, svg), S("line", { y1: -250, y2: 250, x1: 0, x2: 0, class: "axis" }, svg);
      S("circle", { r: k * norm, class: "full" }, svg), S("circle", { r: 225, class: "outer" }, svg);
      S("polyline", { points: pts(p), class: "curve" }, svg);
      says.innerHTML = inline(`The norm of $p(T)$ is $${norm.toFixed(3)}$. The largest $|p(z)|$ on the circle is $${M.toFixed(3)}$. The sizes of the factors add up to $${a.reduce((t, c) => t + Math.abs(c), 0)}$.`);
    };
    box.append(says, slider("Turning", 0, 3.14, 0.01, turn, (v) => ((turn = v), draw())), slider("Shrinking", 0, 1, 0.01, s, (v) => ((s = v), draw())), choice(names(X.polys), kind, (v) => ((kind = v), draw())));
    draw();
  },
};
