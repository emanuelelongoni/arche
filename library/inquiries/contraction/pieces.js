// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, num } from "../draw.js";
import * as X from "./math.js";

export const pieces = {
  bench(box) {
    let step = X.steps.half, walk = [step.from];
    const svg = picture(box, "0 0 500 500", "The curve of the step, the diagonal and the walk");
    const side = el("<div></div>"), list = el('<ol class="digits"></ol>'), from = el('<label class="slider"><span>Begin at</span><input type="range" step="0.01"></label>'), far = line();
    const input = from.querySelector("input");
    const draw = () => {
      const [a, b] = step.box, sx = (x) => ((x - a) / (b - a)) * 500, sy = (y) => 500 - sx(y);
      const cut = (v) => Math.max(-4000, Math.min(4000, v));
      svg.replaceChildren();
      S("line", { x1: 0, y1: 500, x2: 500, y2: 0, class: "diag" }, svg);
      if (a < 0) S("line", { x1: sx(0), y1: 0, x2: sx(0), y2: 500, class: "axis" }, svg), S("line", { x1: 0, y1: sy(0), x2: 500, y2: sy(0), class: "axis" }, svg);
      let d = "", pen = false;
      for (let i = 0; i <= 250; i++) {
        const x = a + ((b - a) * i) / 250, y = step.f(x);
        if (!Number.isFinite(y) || Math.abs(sy(y)) > 4000) pen = false;
        else (d += `${pen ? "L" : "M"}${sx(x).toFixed(1)} ${sy(y).toFixed(1)}`), (pen = true);
      }
      S("path", { d, class: "curve" }, svg);
      const pts = [];
      walk.forEach((x, i) => {
        if (!i) return pts.push([sx(x), sy(0 > a ? 0 : a)]);
        pts.push([sx(walk[i - 1]), sy(x)], [sx(x), sy(x)]);
      });
      S("polyline", { points: pts.map((p) => p.map(cut).join()).join(" "), class: "walk" }, svg);
      const last = pts[pts.length - 1];
      S("circle", { cx: cut(last[0]), cy: cut(last[1]), r: 7, class: "now" }, svg);
      const show = Math.max(0, walk.length - 9);
      far.textContent = "";
      list.start = show;
      list.replaceChildren(...walk.slice(show).map((x, i) => el(`<li value="${show + i}">${num(x)}</li>`)));
    };
    const go = (n) => {
      for (let i = 0; i < n; i++) {
        const x = step.f(walk[walk.length - 1]);
        if (!(Math.abs(x) < 1e12)) {
          draw();
          far.textContent = "The next place is more than 10¹² away from 0, or not defined. The walk stops here.";
          return;
        }
        walk.push(x);
      }
      draw();
    };
    const load = (k) => {
      step = X.steps[k];
      const [a, b] = step.box, pos = k === "mean" || k === "away";
      input.min = k === "away" ? 1 : pos ? 0.1 : a;
      input.max = b;
      input.value = step.from;
      walk = [step.from];
      draw();
    };
    input.addEventListener("input", () => ((walk = [+input.value]), draw()));
    side.append(choice(Object.entries(X.steps).map(([k, s]) => [k, s.name]), "half", load), from, buttons([["Press", () => go(1)], ["Press ten times", () => go(10)], ["Begin again", () => ((walk = [+input.value]), draw())]]), far, list);
    box.append(side);
    load("half");
  },

  orbit(box) {
    let who = "Mars", M = 1, walk = [M];
    const svg = picture(box, "-2.15 -1.15 3.3 2.3", "The path of the planet or comet round the sun");
    const side = el("<div></div>"), list = el('<ol class="digits"></ol>');
    const draw = () => {
      const e = X.orbits[who], b = Math.sqrt(1 - e * e), at = (E) => [Math.cos(E) - e, -b * Math.sin(E)];
      svg.replaceChildren();
      S("ellipse", { cx: -e, cy: 0, rx: 1, ry: b, class: "orbit" }, svg);
      S("circle", { cx: 0, cy: 0, r: 0.045, class: "sun" }, svg);
      const [x, y] = at(X.kepler(M, e)), [u, v] = at(walk[walk.length - 1]);
      S("circle", { cx: x, cy: y, r: 0.04, class: "true" }, svg);
      S("circle", { cx: u, cy: v, r: 0.065, class: "guess" }, svg);
      const show = Math.max(0, walk.length - 8);
      list.replaceChildren(...walk.slice(show).map((E, i) => el(`<li value="${show + i}">${num(E)}</li>`)));
    };
    const go = (n) => {
      for (let i = 0; i < n; i++) walk.push(M + X.orbits[who] * Math.sin(walk[walk.length - 1]));
      draw();
    };
    side.append(
      choice([["Mars", "Mars"], ["Halley", "Halley’s comet"]], who, (w) => ((who = w), (walk = [M]), draw())),
      slider("The time $M$", 0, 6.28, 0.01, M, (v) => ((M = v), (walk = [M]), draw())),
      buttons([["Again", () => go(1)], ["Ten times", () => go(10)], ["Begin again", () => ((walk = [M]), draw())]]),
      list,
    );
    box.append(side, el("<figcaption>The yellow disc is the sun, not to scale. The small full point is where the body is, the ring is the present guess. Below the buttons stand the guesses for the angle.</figcaption>"));
    draw();
  },

  damp(box) {
    let m = 6;
    const svg = picture(box, "0 0 600 300", "How many presses are needed for each m");
    const says = line();
    const sx = (v) => 40 + ((v - 0.8) / 7.2) * 540, sy = (n) => 270 - n * 3.2;
    const draw = () => {
      svg.replaceChildren();
      S("line", { x1: 40, y1: 270, x2: 580, y2: 270, class: "axis" }, svg);
      for (const n of [25, 50, 75]) S("line", { x1: 40, y1: sy(n), x2: 580, y2: sy(n), class: "axis" }, svg), (S("text", { x: 32, y: sy(n) + 6, class: "small", "text-anchor": "end" }, svg).textContent = n);
      for (const v of [1, 2, 3, 4, 5, 6, 7, 8]) S("text", { x: sx(v), y: 294, class: "small", "text-anchor": "middle" }, svg).textContent = v;
      for (const v of tried) {
        const n = X.presses(v);
        if (n != null && n <= 82) S("circle", { cx: sx(v), cy: sy(n), r: v === m ? 7 : 4, class: v === m ? "now" : "was" }, svg);
      }
      const n = X.presses(m);
      if (n == null || n > 82) S("line", { x1: sx(m), y1: 10, x2: sx(m), y2: 270, class: "walk" }, svg);
      says.innerHTML = inline(`For $m = ${m.toFixed(2)}$: ${n == null ? "the walk does not settle on the solution within 400 presses." : `${n} presses for ten digits.`}`);
    };
    const tried = new Set([m]);
    box.append(el(`<figcaption>${inline("The step $x - \\frac{x^3+x-1}m$, from $x = 1$. Across: $m$. Up: the presses needed.")}</figcaption>`), slider("$m$", 0.8, 8, 0.05, m, (v) => ((m = v), tried.add(v), draw())), says);
    draw();
  },

  logistic(box) {
    let r = 2.8, all = false;
    const svg = picture(box, "0 0 640 300", "The first eighty places of the walk");
    const says = line();
    const cv = el('<canvas width="1280" height="600" hidden aria-label="The places visited in the long run, for 1280 values of r"></canvas>');
    const key = el(`<p class="quiet" hidden>${inline("A sample: $1280$ values of $r$, from left to right. For each one the walk begins at $0.3$, and the places from step $401$ to step $560$ are drawn, one above the other.")}</p>`);
    const settle = () => {
      let x = 0.2;
      for (let i = 0; i < 3000; i++) x = r * x * (1 - x);
      const seen = [x];
      for (let i = 0; i < 64; i++) {
        x = r * x * (1 - x);
        if (Math.abs(x - seen[0]) < 1e-5) return seen.length;
        seen.push(x);
      }
      return 0;
    };
    const draw = () => {
      svg.replaceChildren();
      let x = 0.2;
      const pts = [];
      for (let i = 0; i < 80; i++) pts.push([10 + i * 7.8, 290 - 280 * x]), (x = r * x * (1 - x));
      S("polyline", { points: pts.map((p) => p.join()).join(" "), class: "thin" }, svg);
      for (const [a, b] of pts) S("circle", { cx: a, cy: b, r: 3.4, class: "now" }, svg);
      const n = settle();
      says.innerHTML = inline(`$r = ${r.toFixed(3)}$. ${n === 1 ? "In this calculation, after $3000$ steps the next place is less than $0.00001$ away." : n ? `In this calculation, after $3000$ steps the walk is back within $0.00001$ after ${n} more.` : "In this calculation, after $3000$ steps the walk does not come back within $0.00001$ in $64$ more."}`);
      if (all) chart();
    };
    const chart = () => {
      const c = cv.getContext("2d");
      c.clearRect(0, 0, 1280, 600);
      c.fillStyle = "#0f1720";
      for (let i = 0; i < 1280; i++) {
        const q = 2.6 + (1.4 * i) / 1279;
        let x = 0.3;
        for (let k = 0; k < 400; k++) x = q * x * (1 - x);
        c.globalAlpha = 0.35;
        for (let k = 0; k < 160; k++) (x = q * x * (1 - x)), c.fillRect(i, 590 - 580 * x, 1, 1.5);
      }
      c.globalAlpha = 1;
      c.fillStyle = "#c8321c";
      if (r >= 2.6) c.fillRect(((r - 2.6) / 1.4) * 1279 - 1, 0, 3, 600);
    };
    const row = buttons([["Show a sample from 2.6 to 4", () => ((all = !all), (cv.hidden = key.hidden = !all), row.firstChild.setAttribute("aria-pressed", all), draw())]]);
    box.append(el(`<figcaption>${inline("The first eighty places of the walk with $r\\,x(1-x)$, from $x = 0.2$. Every place is rounded to about sixteen digits. For some $r$ this changes the later places completely.")}</figcaption>`), slider("$r$", 1, 4, 0.005, r, (v) => ((r = v), draw())), says, row, cv, key);
    draw();
  },

  future(box) {
    const N = 300, b = 4, h = b / N;
    const laws = {
      grow: ["$y'=y$", (t, y) => y, 1, [-2, 14]],
      cool: ["$y'=t-y$", (t, y) => t - y, 1, [-2, 6]],
      sway: ["$y'=\\sin(3t)\\,y$", (t, y) => Math.sin(3 * t) * y, 1, [-1, 4]],
      bend: ["$y'=2\\cos(y+t)$", (t, y) => 2 * Math.cos(y + t), 0, [-4, 4]],
    };
    const starts = { lazy: ["Nothing changes", (a) => () => a], wild: ["An absurd one", () => (t) => 2 + 2 * Math.sin(5 * t)] };
    let law = "grow", start = "lazy", walk;
    const svg = picture(box, "0 0 640 400", "The guesses for the future");
    const says = line();
    const go = (n) => {
      for (let i = 0; i < n; i++) walk.push(X.integrate(laws[law][1], laws[law][2], walk[walk.length - 1], h));
      draw();
    };
    const reset = () => {
      walk = [Array.from({ length: N + 1 }, (_, i) => starts[start][1](laws[law][2])(i * h))];
      draw();
    };
    const draw = () => {
      const [lo, hi] = laws[law][3], sy = (y) => Math.max(-300, Math.min(700, 400 - ((y - lo) / (hi - lo)) * 400));
      svg.replaceChildren();
      S("line", { x1: 0, y1: sy(0), x2: 640, y2: sy(0), class: "axis" }, svg);
      walk.slice(-6).forEach((y, i, l) => S("polyline", { points: y.map((v, j) => `${((j / N) * 640).toFixed(1)},${sy(v).toFixed(1)}`).join(" "), class: "guess-line", style: `opacity:${i === l.length - 1 ? 1 : 0.1 + 0.08 * i};stroke-width:${i === l.length - 1 ? 4 : 2}` }, svg));
      const n = walk.length - 1;
      says.textContent = n ? `After ${n} ${n === 1 ? "step" : "steps"}. The largest difference found between the last two guesses is about ${Math.max(...walk[n].map((v, i) => Math.abs(v - walk[n - 1][i]))).toPrecision(3)}.` : "The first guess.";
    };
    box.append(
      el(`<figcaption>${inline("The time runs from $0$ to $4$. The dark curve is the present guess, the pale ones are those before it. The time is divided into $300$ strips, and each integral up to a time is the sum of the strips before it, each taken as a trapezoid. A curve that leaves the frame goes on outside it.")}</figcaption>`),
      choice(Object.entries(laws).map(([k, v]) => [k, v[0]]), law, (k) => ((law = k), reset())),
      choice(Object.entries(starts).map(([k, v]) => [k, v[0]]), start, (k) => ((start = k), reset())),
      buttons([["Again", () => go(1)], ["Ten times", () => go(10)], ["Begin again", reset]]),
      says,
    );
    reset();
  },

  copier(box) {
    const N = 512;
    let maps = X.machines["Three halves"], ink = new Uint8Array(N * N), n = 0, dust = 0, dusty = false;
    const cv = el(`<canvas width="${N}" height="${N}" tabindex="0" aria-label="A sheet to draw on"></canvas>`);
    const c = cv.getContext("2d"), img = c.createImageData(N, N);
    const says = line();
    const show = () => {
      for (let i = 0; i < N * N; i++) {
        const v = ink[i];
        img.data.set(v ? [15, 23, 32, 255] : [255, 255, 255, 255], 4 * i);
      }
      c.putImageData(img, 0, 0);
    };
    const tell = () => (says.textContent = n ? `${n} ${n === 1 ? "copy" : "copies"} later.` : "Your sheet. Draw on it.");
    const dot = (x, y, r = 5) => {
      for (let i = Math.max(0, x - r); i <= Math.min(N - 1, x + r); i++) for (let j = Math.max(0, y - r); j <= Math.min(N - 1, y + r); j++) if ((i - x) ** 2 + (j - y) ** 2 <= r * r) ink[j * N + i] = 1;
    };
    const cat = () => {
      const pts = [[120, 400], [110, 180], [180, 240], [330, 240], [400, 180], [390, 400], [260, 450], [120, 400]];
      for (let i = 1; i < pts.length; i++) for (let k = 0; k <= 200; k++) dot(Math.round(pts[i - 1][0] + ((pts[i][0] - pts[i - 1][0]) * k) / 200), Math.round(pts[i - 1][1] + ((pts[i][1] - pts[i - 1][1]) * k) / 200));
      dot(200, 310, 14);
      dot(310, 310, 14);
      dot(255, 365, 9);
    };
    const wipe = (f) => {
      dust++;
      ink = new Uint8Array(N * N);
      n = 0;
      dusty = false;
      f?.();
      show();
      tell();
    };
    const copy = () => {
      dust++;
      const next = new Uint8Array(N * N);
      for (let j = 0; j < N; j++)
        for (let i = 0; i < N; i++)
          if (ink[j * N + i])
            for (const m of maps) {
              const [x, y] = X.apply(m, [(i + 0.5) / N, 1 - (j + 0.5) / N]);
              const u = Math.floor(x * N), v = Math.floor((1 - y) * N);
              if (u >= 0 && u < N && v >= 0 && v < N) next[v * N + u] = 1;
            }
      ink = next;
      n++;
      show();
      tell();
    };
    const sprinkle = () => {
      wipe();
      const me = dust;
      dusty = true;
      let p = [Math.random(), Math.random()], count = 0;
      // larger copies are chosen more often, so that the dust is even
      const w = maps.map((m) => Math.max(0.01, Math.abs(m[0] * m[3] - m[1] * m[2]))), sum = w.reduce((a, b) => a + b);
      const go = () => {
        if (me !== dust || !cv.isConnected) return;
        for (let k = 0; k < 600; k++) {
          let u = Math.random() * sum, i = 0;
          while (i < w.length - 1 && (u -= w[i]) > 0) i++;
          p = X.apply(maps[i], p);
          const a = Math.floor(p[0] * N), b = Math.floor((1 - p[1]) * N);
          if (a >= 0 && a < N && b >= 0 && b < N) ink[b * N + a] = 1;
        }
        count += 600;
        show();
        says.textContent = `${count} moves of one point.`;
        if (count < 60000) requestAnimationFrame(go);
      };
      go();
    };
    let last = null;
    const spot = (e) => {
      const r = cv.getBoundingClientRect();
      return [Math.round(((e.clientX - r.left) / r.width) * N), Math.round(((e.clientY - r.top) / r.height) * N)];
    };
    cv.addEventListener("pointerdown", (e) => {
      if (n || dusty) wipe();
      cv.setPointerCapture(e.pointerId);
      last = spot(e);
      dot(...last);
      show();
    });
    cv.addEventListener("pointermove", (e) => {
      if (!last) return;
      const p = spot(e), k = Math.max(1, Math.ceil(Math.hypot(p[0] - last[0], p[1] - last[1]) / 3));
      for (let i = 1; i <= k; i++) dot(Math.round(last[0] + ((p[0] - last[0]) * i) / k), Math.round(last[1] + ((p[1] - last[1]) * i) / k));
      last = p;
      show();
    });
    for (const t of ["pointerup", "pointercancel"]) cv.addEventListener(t, () => (last = null));
    const side = el("<div></div>");
    side.append(
      buttons([["Copy", copy], ["Dust", sprinkle]]),
      says,
      buttons([["Empty sheet", () => wipe()], ["A cat", () => wipe(cat)], ["A dot", () => wipe(() => dot(256, 256, 7))], ["A black sheet", () => wipe(() => ink.fill(1))]]),
      el('<p class="quiet">Other machines, with other copies:</p>'),
      choice(Object.keys(X.machines).map((k) => [k, k]), "Three halves", (k) => ((maps = X.machines[k]), wipe(cat))),
    );
    side.append(el('<p class="quiet">The sheet has 512 dots in each direction, and places are rounded to them. What Copy puts outside the sheet is lost. The point of Dust leaves no mark there, but it may come back.</p>'));
    box.append(cv, side);
    wipe(cat);
  },

  basins(box) {
    const N = 420, first = [0, 0, 2];
    let view = first;
    const cv = el(`<canvas width="${N}" height="${N}" tabindex="0" aria-label="Which start leads to which zero"></canvas>`), c = cv.getContext("2d");
    const says = line();
    const tone = [[28, 79, 214], [255, 176, 0], [200, 50, 28]];
    const draw = () => {
      const img = c.createImageData(N, N), [a, b, r] = view;
      for (let j = 0; j < N; j++)
        for (let i = 0; i < N; i++) {
          const [k, n] = X.basin(a + ((2 * i) / N - 1) * r, b - ((2 * j) / N - 1) * r), q = 0.35 + 0.65 * Math.exp(-n / 9);
          img.data.set(k < 0 ? [15, 23, 32, 255] : [...tone[k].map((v) => 255 - (255 - v) * q), 255], 4 * (j * N + i));
        }
      c.putImageData(img, 0, 0);
      says.textContent = r === 2 ? "The complex numbers from −2 to 2 in both directions." : `Enlarged ${Math.round(2 / r)} times.`;
    };
    const into = (x, y) => {
      const [a, b, r] = view;
      if (r > 1e-9) view = [a + (2 * x - 1) * r, b - (2 * y - 1) * r, r / 4];
      draw();
    };
    cv.addEventListener("click", (e) => {
      const q = cv.getBoundingClientRect();
      into((e.clientX - q.left) / q.width, (e.clientY - q.top) / q.height);
    });
    const side = el("<div></div>");
    side.append(says, buttons([["Enlarge the middle", () => into(0.5, 0.5)], ["Back to the whole", () => ((view = first), draw())]]), el('<p class="quiet">The paler a point, the longer its walk. A walk has arrived when its calculated place is less than 0.001 away from a zero. Black: not arrived within 60 steps, or no step possible.</p>'));
    box.append(cv, side);
    draw();
  },
};
