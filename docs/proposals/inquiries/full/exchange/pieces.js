// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, grip, group } from "../draw.js";
import * as X from "./math.js";

const pts = (p) => p.map(([x, y]) => `${x.toFixed(3)},${y.toFixed(3)}`).join(" ");
const word = (svg, x, y, text, cls = "") => (S("text", { x, y, class: cls }, svg).textContent = text);
const signed = (v, d = 2) => (Math.abs(v) < 0.5 * 10 ** -d ? 0 : v).toFixed(d).replace("-", "−");

export const pieces = {
  urn(box) {
    let n = 0, rule = "low";
    const last = 8, svg = picture(box, "0 0 540 420", "The balls with the numbers 1 to 80, ten for each step");
    const says = line();
    const draw = () => {
      svg.replaceChildren();
      const noon = n > last;
      let left = 0;
      for (let k = 1; k <= 10 * last; k++) {
        const col = Math.floor((k - 1) / 10), row = (k - 1) % 10, x = 34 + col * 67.5, y = 22 + row * 41.5;
        const here = noon ? X.rules[rule].out(k) === Infinity : X.inUrn(rule, k, n), come = noon || X.comes(k) <= n;
        left += here;
        S("circle", { cx: x, cy: y, r: come ? 18 : 4, class: here ? "ball" : come ? "ball ball--out" : "ball ball--wait" }, svg);
        if (come) word(svg, x, y + 5.5, k, here ? "ball__no" : "ball__no ball__no--out");
      }
      says.innerHTML = inline(
        !n
          ? "The urn is empty, and the balls are waiting. Ten come in at each step, from the left."
          : noon
            ? { low: "Noon. Each ball has gone out at the step with its own number. The urn is empty.", high: "Noon. The balls $10, 20, 30, \\dots$ are gone. All others are there, without end.", seven: "Noon. The balls $1$ to $7$ are there, and no others." }[rule]
            : `After ${n} ${n === 1 ? "step" : "steps"} there are $${left}$ balls in the urn.`,
      );
    };
    const row = buttons([
      ["Next step", () => ((n = Math.min(n + 1, last)), draw())],
      ["Noon", () => ((n = last + 1), draw())],
      ["Start again", () => ((n = 0), draw())],
    ]);
    box.append(says, row, el('<p class="quiet">Which ball is taken out?</p>'), choice(Object.entries(X.rules).map(([k, r]) => [k, r.name]), rule, (r) => ((rule = r), draw())));
    draw();
  },

  evening(box) {
    let n = 1;
    const svg = picture(box, "0 0 1000 330", "1024 players after the evening");
    const says = line();
    const draw = () => {
      svg.replaceChildren();
      const e = X.evening(n);
      for (let i = 0; i < 1024; i++) {
        const lost = (i * 397 + 211) % 1024 < e.losers, x = 9 + (i % 64) * 15.6, y = 12 + Math.floor(i / 64) * 13;
        S("circle", { cx: x, cy: y, r: lost ? 6 : 3.4, class: lost ? "unlucky" : "lucky" }, svg);
      }
      const unit = 760 / 1023;
      word(svg, 0, 256, "Won", "side");
      word(svg, 0, 306, "Lost", "side");
      S("rect", { x: 90, y: 236, width: e.won * unit, height: 28, class: "lucky" }, svg);
      S("rect", { x: 90, y: 286, width: e.lost * unit, height: 28, class: "unlucky" }, svg);
      for (let i = 0; i < e.losers && e.each; i++) S("rect", { x: 90 + i * e.each * unit, y: 286, width: e.each * unit, height: 28, class: "unlucky unlucky--bar", style: `stroke-width:${e.each > 6 ? 1 : 0}` }, svg);
      word(svg, 100 + e.won * unit, 256, e.won, "side");
      word(svg, 100 + e.lost * unit, 306, e.lost, "side");
      says.innerHTML = inline(
        n ? `At most ${n} ${n === 1 ? "round" : "rounds"}. $${e.winners}$ players have won $1$ euro each. ${e.losers === 1 ? "One player has" : `$${e.losers}$ players have`} lost $${e.each}$ ${e.each === 1 ? "euro" : "euros"}${e.losers === 1 ? "" : " each"}.` : "Nobody has played yet.",
      );
    };
    box.append(el('<p class="quiet">1024 players, with exactly the luck that one expects on average.</p>'), says, slider("Rounds", 0, 10, 1, n, (v) => ((n = v), draw())));
    draw();
  },

  contrast(box) {
    let n = 0;
    const W = 300, H = 200, cv = el(`<canvas width="${W}" height="${H}" role="img" aria-label="A soft landscape in grey"></canvas>`), c = cv.getContext("2d");
    const soft = (t) => 1 / (1 + Math.exp(-t));
    const greys = new Float64Array(W * H);
    for (let j = 0; j < H; j++)
      for (let i = 0; i < W; i++) {
        const x = i / W, y = j / H;
        const sun = 0.34 * Math.exp(-((x - 0.68) ** 2 + ((y - 0.28) * 0.67) ** 2) / 0.012);
        const cloud = 0.09 * Math.sin(11 * x + 9 * y) * Math.sin(13 * y - 3 * x + 1);
        const sky = 0.4 + 0.3 * y + sun + cloud;
        const far = 0.46 - 0.1 * y + 0.06 * Math.sin(9 * x + 2), near = 0.24 + 0.28 * x * y;
        const a = soft((y - 0.56 - 0.1 * Math.sin(6.5 * x + 1)) * 60), b = soft((y - 0.78 + 0.1 * Math.sin(4.4 * x)) * 60);
        greys[j * W + i] = Math.min(0.97, Math.max(0.03, (sky * (1 - a) + far * a) * (1 - b) + near * b));
      }
    const side = el("<div></div>"), svg = picture(side, "-14 -106 124 120", "The new grey for each old one");
    const says = line();
    const draw = () => {
      const im = c.createImageData(W, H);
      greys.forEach((g, i) => {
        const v = Math.round(255 * X.contrast(g, n));
        im.data.set([v, v, v, 255], 4 * i);
      });
      c.putImageData(im, 0, 0);
      svg.replaceChildren();
      const grad = S("linearGradient", { id: "greys" }, S("defs", {}, svg));
      S("stop", { offset: 0, "stop-color": "#000" }, grad), S("stop", { offset: 1, "stop-color": "#fff" }, grad);
      S("rect", { x: 0, y: 2.5, width: 100, height: 6, style: "fill:url(#greys)", class: "frame" }, svg);
      S("rect", { x: 0, y: -100, width: 100, height: 100, class: "frame" }, svg);
      S("line", { x1: 0, y1: 0, x2: 100, y2: -100, class: "faint" }, svg);
      const p = [];
      for (let i = 0; i <= 1000; i++) p.push([i / 10, -100 * X.contrast(i / 1000, n)]);
      S("polyline", { points: pts(p), class: "curve" }, svg);
      S("circle", { cx: 100 * X.late(n), cy: -25, r: 1.9, class: "found" }, svg);
      says.innerHTML = inline(`${n ? `After ${n} ${n === 1 ? "press" : "presses"}` : "Before the first press"} the grey $${X.late(n).toFixed(n > 6 ? 5 : 3)}$ is at $0.25$, the point on the curve.`);
    };
    side.append(says, buttons([["More contrast", () => ((n = Math.min(n + 1, 12)), draw())], ["The photograph", () => ((n = 0), draw())]]));
    box.append(cv, side);
    draw();
  },

  shore(box) {
    let j = 2, view = "lake";
    const svg = picture(box, "0 0 1000 560", "The lake with its lighthouses");
    const says = line();
    const draw = () => {
      svg.replaceChildren();
      const D = X.lake(j), whole = view === "lake", k = whole ? 500 / D : 80, at = ([x, y]) => [500 + x * k, 530 - y * k];
      const ring = (d, cls) => S("circle", { cx: 500, cy: 530 - (d / 2) * k, r: (d / 2) * k, class: cls }, svg);
      ring(D, "water");
      const list = X.lamps(j);
      if (whole && j) {
        ring(D / 2, "water water--small");
        for (const P of X.lamps(j - 1)) {
          const [A, B] = X.twoLamps(j - 1, P);
          S("polyline", { points: pts([at(A), at(B)]), class: "faint" }, svg);
          S("circle", { cx: at(P)[0], cy: at(P)[1], r: 5, class: "lamp lamp--old" }, svg);
        }
        S("circle", { cx: 500, cy: 280, r: 3.5, class: "you" }, svg);
        word(svg, 510, 272, "C", "mark");
      }
      for (const P of list) {
        const [x, y] = at(P);
        if (x < -20 || x > 1020 || y < -20) continue;
        S("circle", { cx: x, cy: y, r: Math.max(3, Math.min(9, 40 / 2 ** (j / 2))), class: "lamp" }, svg);
      }
      S("circle", { cx: 500, cy: 530, r: 8, class: "you" }, svg);
      word(svg, 514, 552, "O", "mark");
      const near = 1 / ((D * Math.sin(1 / D)) ** 2);
      says.innerHTML = inline(`${list.length === 1 ? "One lighthouse gives" : `$${list.length}$ lighthouses give`} you the light $${X.light(list).toFixed(6)}$. ${j ? `The nearest two give $${(2 * near).toFixed(4)}$ of it.` : "The shore is $2$ kilometres long."}`);
    };
    box.append(
      says,
      slider("The lake grows", 0, 8, 1, j, (v) => ((j = v), draw())),
      choice([["lake", "The whole lake"], ["near", "The shore near you"]], view, (v) => ((view = v), draw())),
      el(`<p class="quiet">${inline("The whole lake: always drawn equally large, with the lake of half its size and the lines through $C$. The shore near you: twelve kilometres of it, always on the same scale.")}</p>`),
    );
    draw();
  },

  stick(box) {
    let by = "m";
    const svg = picture(box, "0 0 1000 118", "The stick, made of pieces");
    const says = line(), all = { m: X.stick("m"), k: X.stick("k"), root: X.stick("root") };
    const tone = (m) => (m === 2 ? "piece2" : m === 3 ? "piece3" : m === 4 ? "piece4" : "piecen");
    const draw = () => {
      svg.replaceChildren();
      let x = 0;
      for (const [g, long, list] of all[by]) {
        S("rect", { x: 1000 * x, y: 24, width: 1000 * long, height: 60, class: "pieceall" }, svg);
        let u = x;
        for (const [m, , d] of list) S("rect", { x: 1000 * u, y: 24, width: 1000 * d, height: 60, class: `part ${tone(m)}` }, svg), (u += d);
        if (long > 0.035) {
          S("line", { x1: 1000 * x, x2: 1000 * x, y1: 12, y2: 96, class: "cut" }, svg);
          word(svg, 1000 * (x + long / 2), 112, by === "m" ? `m = ${g}` : by === "k" ? `k = ${g}` : `${g}`, long < 0.09 ? "tag tag--small" : "tag");
        }
        x += long;
      }
      S("rect", { x: 0, y: 24, width: 1000, height: 60, class: "frame" }, svg);
      says.innerHTML = inline(
        { m: "Sorted by $m$. The first group is $\\frac14, \\frac18, \\frac1{16}, \\dots$, half of the stick.", k: "Sorted by $k$. The first group is $\\frac14, \\frac19, \\frac1{16}, \\frac1{25}, \\dots$", root: "Sorted by the smallest number of which $m$ is a power. So $m = 2, 4, 8, \\dots$ stand together." }[by],
      );
    };
    box.append(
      el('<p class="key"><span><i class="k2"></i>m = 2</span><span><i class="k3"></i>m = 3</span><span><i class="k4"></i>m = 4</span><span><i class="kn"></i>others</span></p>'),
      says,
      choice([["m", "By $m$"], ["k", "By $k$"], ["root", "By the root"]], by, (v) => ((by = v), draw())),
    );
    draw();
  },

  corner(box) {
    let a = 0.35, b = 0.2;
    const W = 600, cv = el('<canvas width="150" height="150"></canvas>'), c = cv.getContext("2d"), im = c.createImageData(150, 150);
    for (let j = 0; j < 150; j++)
      for (let i = 0; i < 150; i++) {
        const f = X.loaf((i + 0.5) / 150, (149.5 - j) / 150), s = Math.min(1, Math.log1p(Math.abs(f)) / 3.5), to = f > 0 ? [176, 18, 66] : [23, 96, 135];
        im.data.set([...to.map((v) => Math.round(255 + (v - 255) * s)), 255], 4 * (j * 150 + i));
      }
    c.putImageData(im, 0, 0);
    const svg = picture(box, "-30 -30 660 660", "The square seen from above, with the bad corner at the lower left"), under = group(svg, {});
    const at = (x, y) => [W * x, W * (1 - y)];
    const says = line();
    const hand = grip(svg, {
      label: () => `The point a = ${a.toFixed(3)}, b = ${b.toFixed(3)}`,
      cls: "hand",
      step: 12,
      at: () => at(a, b),
      to: ([x, y]) => put(x / W, 1 - y / W),
    });
    const put = (x, y) => ((a = Math.min(0.95, Math.max(0.002, x))), (b = Math.min(0.95, Math.max(0.002, y))), draw());
    const draw = () => {
      under.replaceChildren();
      S("image", { href: cv.toDataURL(), x: 0, y: 0, width: W, height: W }, under);
      const [x, y] = at(a, b), t = X.theta(a, b);
      S("path", { d: `M0 0H${W}V${y}H${x}V0ZM0 0V${W}H${W}V${y}H${x}V0Z`, class: "away", "fill-rule": "nonzero" }, under);
      S("path", { d: `M${x} 0V${y}H${W}`, class: "edge" }, under);
      S("line", { x1: 0, y1: W, x2: W * Math.min(1, 1 / Math.tan(t)), y2: W - W * Math.min(1, Math.tan(t)), class: "ray" }, under);
      S("path", { d: `M90 ${W}A90 90 0 0 0 ${90 * Math.cos(t)} ${W - 90 * Math.sin(t)}`, class: "arc" }, under);
      S("rect", { x: 0, y: 0, width: W, height: W, class: "frame" }, under);
      hand.draw();
      says.innerHTML = inline(`$a = ${a.toFixed(3)}$ and $b = ${b.toFixed(3)}$, seen under $${((t * 180) / Math.PI).toFixed(1)}$ degrees. The volume over the rest is $${X.rest(a, b).toFixed(4)}$.`);
    };
    const side = el("<div></div>");
    side.append(
      el('<p class="key"><span><i class="kup"></i>above</span><span><i class="kdown"></i>below</span></p>'),
      says,
      buttons([
        ["$b$ much smaller than $a$", () => put(0.05, 0.002)],
        ["$a$ much smaller than $b$", () => put(0.002, 0.05)],
        ["Both alike", () => put(0.01, 0.01)],
      ]),
      el(`<p class="quiet">${inline("For comparison, $\\frac\\pi4 = 0.7854$.")}</p>`),
    );
    box.append(svg, side);
    draw();
  },

  speed(box) {
    let A = 2, f = 5;
    const svg = picture(box, "-70 -10 1080 470", "Above the place, below the speed, during one second");
    const says = line();
    const draw = () => {
      svg.replaceChildren();
      const w = 2 * Math.PI * f, place = [], speed = [], M = 2400;
      const y1 = (v) => 190 - 34 * v, y2 = (v) => 365 - 4.4 * (v - 5);
      for (let i = 0; i <= M; i++) {
        const t = i / M;
        place.push([1000 * t, y1(5 * t + (A / 100) * Math.sin(w * t))]);
        speed.push([1000 * t, y2(5 + (A / 100) * w * Math.cos(w * t))]);
      }
      S("line", { x1: 0, x2: 1000, y1: 190, y2: 190, class: "axis" }, svg);
      for (const v of [-10, 5, 20]) S("line", { x1: 0, x2: 1000, y1: y2(v), y2: y2(v), class: v === 5 ? "axis" : "faint" }, svg), word(svg, -12, y2(v) + 6, String(v).replace("-", "−"), "scale");
      for (const v of [0, 5]) word(svg, -12, y1(v) + 6, v, "scale");
      word(svg, 6, 22, "The place, in metres", "side");
      word(svg, 6, 252, "The speed, in metres per second", "side");
      S("polyline", { points: pts(place), class: "curve" }, svg);
      S("polyline", { points: pts(speed), class: "curve" }, svg);
      says.innerHTML = inline(`The place is wrong by at most $${A.toFixed(1)}$ centimetres, the speed by up to $${((A / 100) * w).toFixed(2)}$ metres per second.`);
    };
    box.append(says, slider("Height of the wave", 0.1, 5, 0.1, A, (v) => ((A = v), draw())), slider("Waves per second", 1, 50, 1, f, (v) => ((f = v), draw())));
    draw();
  },

  crowd(box) {
    let N = 10, J = 2, h = 0;
    const two = el('<div class="pair"></div>'), left = picture(two, "-20 -20 540 300", "The chance of each average"), right = picture(two, "-44 -20 564 300", "The magnetisation for each field");
    const says = line();
    const draw = () => {
      left.replaceChildren(), right.replaceChildren();
      const p = X.chances(N, J, h), top = Math.max(...p), wide = 500 / (N + 1);
      p.forEach((v, i) => S("rect", { x: i * wide, y: 240 - (215 * v) / top, width: Math.max(0.8, wide * 0.9), height: (215 * v) / top, class: "bar" }, left));
      S("line", { x1: 0, x2: 500, y1: 240, y2: 240, class: "axis" }, left);
      word(left, 0, 266, "all down", "side"), word(left, 500, 266, "all up", "side side--end");
      word(left, 0, 0, "How likely", "side");
      const at = (u, m) => [250 + 500 * u, 125 - 110 * m], c = [];
      for (let i = -60; i <= 60; i++) c.push(at(i / 120, X.mean(N, J, i / 120)));
      S("line", { x1: 0, x2: 500, y1: 125, y2: 125, class: "axis" }, right), S("line", { x1: 250, x2: 250, y1: 10, y2: 240, class: "axis" }, right);
      for (const m of [-1, 1]) S("line", { x1: 0, x2: 500, y1: at(0, m)[1], y2: at(0, m)[1], class: "faint" }, right), word(right, -8, at(0, m)[1] + 6, m === 1 ? "1" : "−1", "scale");
      S("polyline", { points: pts(c), class: "curve" }, right);
      const mu = X.mean(N, J, h), [x, y] = at(h, mu);
      S("circle", { cx: x, cy: y, r: 9, class: "found" }, right);
      word(right, 0, 0, "Magnetisation", "side"), word(right, 500, 266, "field", "side side--end");
      says.innerHTML = inline(`$${N}$ arrows, $J = ${J.toFixed(2)}$, field $h = ${signed(h, 3)}$. The magnetisation is $${signed(mu, 3)}$.`);
    };
    box.append(two, says, slider("Arrows", 2, 400, 1, N, (v) => ((N = v), draw())), slider("$J$", 0, 2.5, 0.05, J, (v) => ((J = v), draw())), slider("Field", -0.5, 0.5, 0.005, h, (v) => ((h = v), draw())));
    draw();
  },
};
