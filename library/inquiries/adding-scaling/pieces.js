// The things the reader works with. Each gets an empty <figure> and fills it.
import { S, picture, line, buttons, choice, slider, press, grip, group, inline } from "../draw.js";
import * as X from "./math.js";

const neat = (x, d = 3) => String(+(+x).toFixed(d)).replace("-", "−");
const word = (g, x, y, t, cls = "") => (S("text", { x, y, class: cls }, g).textContent = t);
const square = (g, x0, y0, nums, cls, w = 76) =>
  nums.forEach((v, i) => {
    const x = x0 + w * (i % 3), y = y0 + w * Math.floor(i / 3);
    S("rect", { x, y, width: w, height: w, class: `ad-cell ${cls}` }, g);
    word(g, x + w / 2, y + w / 2 + 10, neat(v), "ad-no");
  });

export const pieces = {
  mix(box) {
    let c = [1, 0, 0], goal = 0;
    const svg = picture(box, "0 0 640 300", "Your magic square and the square that is wanted"), says = line();
    const draw = () => {
      const mine = X.mixed(...c), want = X.mixed(...X.goals[goal]), hit = mine.every((v, i) => v === want[i]);
      svg.replaceChildren();
      word(svg, 154, 32, "Yours"), word(svg, 486, 32, "Wanted");
      square(svg, 40, 52, mine, hit ? "ad-ok" : "ad-mine"), square(svg, 372, 52, want, "");
      says.innerHTML = inline(`All eight sums of your square are $${3 * mine[4]}$. ${hit ? "**It is the square on the right.**" : ""}`);
    };
    const s = ["The old square", "The same after a quarter turn", "The square of ones"].map((t, i) => slider(t, i < 2 ? -3 : -10, i < 2 ? 3 : 10, 1, c[i], (v) => ((c[i] = v), draw())));
    box.append(says, ...s, buttons([["Another wish", () => ((goal = (goal + 1) % X.goals.length), draw())]]));
    draw();
  },

  rule(box) {
    let k = "discount", at = 0.2;
    const svg = picture(box, "0 0 700 230", "Two rulers with the same marks, the upper one can be slid"), says = line();
    const draw = () => {
      const r = X.rules[k], W = (u) => 40 + ((u - r.lo) / (r.hi - r.lo)) * 620, shift = r.phi(at), y = k === "plain" ? 1 : k === "speed" ? 0.5 : 0.3;
      svg.replaceChildren();
      const x0 = 14 + W(shift) - W(0);
      S("rect", { x: x0, y: 40, width: 672, height: 68, class: "ad-rail2" }, svg), S("rect", { x: 14, y: 110, width: 672, height: 68, class: "ad-rail" }, svg);
      for (const m of r.marks) {
        const u = r.phi(m), a = W(u), b = W(u + shift);
        S("line", { x1: a, x2: a, y1: 110, y2: 130, class: "ad-tick" }, svg), word(svg, a, 160, neat(m));
        S("line", { x1: b, x2: b, y1: 88, y2: 108, class: "ad-tick" }, svg), word(svg, b, 74, neat(m));
      }
      const h = W(r.phi(y) + shift), z = r.of(at, y);
      S("line", { x1: h, x2: h, y1: 34, y2: 186, class: "ad-hair" }, svg);
      word(svg, Math.max(40, Math.min(660, h)), 216, neat(z));
      says.innerHTML = inline(`The upper zero stands at $${neat(at).replace("−", "-")}$. Below the upper $${neat(y)}$ one reads $${neat(z).replace("−", "-")}$, and this is $${neat(at).replace("−", "-")} \\oplus ${neat(y)}$.`);
    };
    const row = slider("Slide the upper ruler", -1, 1, 0.01, 0, (v) => { const r = X.rules[k]; at = r.back(v); draw(); });
    const set = () => { const v = X.rules[k].phi(at); row.querySelector("input").value = v; };
    box.append(says, choice([["plain", "Usual adding"], ["discount", "Discounts"], ["speed", "Speeds"]], k, (v) => ((k = v), (at = v === "plain" ? 0.5 : v === "speed" ? 0.5 : 0.2), set(), draw())), row);
    set(), draw();
  },

  clock(box) {
    let n = 12, k = 5;
    const svg = picture(box, "0 0 460 460", "A clock and the hours that are visited"), says = line();
    const at = (h, r = 178) => [230 + r * Math.sin((2 * Math.PI * h) / n), 230 - r * Math.cos((2 * Math.PI * h) / n)];
    const draw = () => {
      const l = X.visited(n, k), seen = new Set(l);
      svg.replaceChildren();
      if (l.length > 1) S("path", { d: `M${l.map((h) => at(h, 150).map((x) => x.toFixed(1))).join("L")}Z`, class: "ad-way" }, svg);
      for (let h = 0; h < n; h++) {
        const [x, y] = at(h, 200);
        S("circle", { cx: x, cy: y, r: 21, class: `ad-hour${seen.has(h) ? " ad-seen" : ""}` }, svg);
        word(svg, x, y + 8, h || n, seen.has(h) ? "ad-light" : "");
      }
      says.innerHTML = inline(`One is back after $${l.length}$ ${l.length === 1 ? "step" : "steps"}. ${l.length === n ? "All hours have been visited." : `$${l.length}$ of the $${n}$ hours have been visited.`}`);
    };
    box.append(says, slider("Hours of the clock", 2, 16, 1, n, (v) => ((n = v), draw())), slider("Hours in each step", 1, 15, 1, k, (v) => ((k = v), draw())));
    draw();
  },

  knot(box) {
    let which = "one", p = 3, d, col, kept = null;
    const D = Object.fromEntries(Object.entries(X.curves).map(([k, c]) => [k, X.drawing(c)]));
    const svg = picture(box, "0 0 460 460", "The drawing of a rope"), says = line();
    svg.removeAttribute("role");
    const on = ([x, y]) => [230 + 66 * x, 230 - 66 * y];
    let arcs = [], rings = [];
    const start = () => ((d = D[which]), (col = Array(d.m).fill(0)), (kept = null), build(), draw());
    const build = () => {
      svg.replaceChildren();
      const turn = (k) => () => ((col[k] = (col[k] + 1) % p), draw());
      arcs = d.paths.map((l, k) => {
        const path = `M${l.map((q) => on(q).map((x) => x.toFixed(1))).join("L")}`, show = S("path", { d: path, class: "ad-arc" }, svg);
        S("path", { d: path, class: "ad-wide" }, svg).addEventListener("click", turn(k));
        return show;
      });
      // the number of the colour stands on the arc, and it can be pressed too
      d.paths.forEach((l, k) => {
        const [x, y] = on(l[Math.floor(l.length * 0.3)]), g = group(svg);
        S("circle", { cx: x, cy: y, r: 22, class: "ad-knob" }, g);
        arcs[k].tag = S("text", { x, y: y + 8 }, g);
        press(g, `Arc ${k + 1}`, turn(k));
      });
      rings = d.crossings.map((c) => { const [cx, cy] = on(c.at); return S("circle", { cx, cy, r: 27, class: "ad-ring" }, svg); });
    };
    const draw = () => {
      arcs.forEach((a, k) => (a.setAttribute("class", `ad-arc ad-c${col[k]}`), (a.tag.textContent = col[k])));
      const wrong = d.crossings.filter((c, i) => { const ok = X.holds(c, col, p); rings[i].style.display = ok ? "none" : ""; return !ok; }).length;
      const dull = col.every((c) => c === col[0]);
      says.innerHTML = inline(wrong ? `The rule is broken at $${wrong}$ ${wrong === 1 ? "crossing" : "crossings"}.` : dull ? "The rule holds everywhere, with one colour." : "**The rule holds everywhere**, with more than one colour.");
    };
    const keepIt = () => { if (X.good(d, col, p)) (kept = [...col]), (says.textContent = "This colouring is kept. Make another one, then add the kept one."); else says.textContent = "Only a colouring that obeys the rule can be kept."; };
    const add = () => { if (!kept) return void (says.textContent = "No colouring has been kept yet."); col = col.map((c, i) => (c + kept[i]) % p); draw(); };
    const five = choice([[3, "Modulo $3$"], [5, "Modulo $5$"]], 3, (v) => ((p = v), start()));
    box.append(says, choice([["one", "First drawing"], ["two", "Second drawing"], ["three", "Four crossings"]], "one", (v) => ((which = v), start())), five, buttons([["Keep this colouring", keepIt], ["Add the kept one", add], ["All $0$", start]]));
    start();
  },

  circles(box) {
    const c = [[210, 180, 120], [350, 150, 105], [300, 290, 130]];
    const svg = picture(box, "0 0 640 460", "Three circles and the lines on which two of them have the same value"), says = line(), under = group(svg);
    const grips = c.map((q, i) => grip(svg, { label: () => `Centre of circle ${i + 1}`, cls: "ad-centre", step: 10, at: () => q, to: ([x, y]) => ((q[0] = Math.max(30, Math.min(610, x))), (q[1] = Math.max(30, Math.min(430, y))), draw()) }));
    const draw = () => {
      under.replaceChildren();
      c.forEach(([cx, cy, r]) => S("circle", { cx, cy, r, class: "ad-circle" }, under));
      const pairs = [[0, 1], [1, 2], [2, 0]], ls = pairs.map(([i, j]) => X.chord(c[i], c[j]));
      let n = 0;
      ls.forEach(([a, b, k], i) => {
        const l = Math.hypot(a, b), real = X.cross(c[pairs[i][0]], c[pairs[i][1]]);
        n += real;
        if (l < 1e-6) return;
        const x = (a * k) / (l * l), y = (b * k) / (l * l), u = (-b / l) * 3000, v = (a / l) * 3000;
        S("line", { x1: x - u, y1: y - v, x2: x + u, y2: y + v, class: `ad-chord${real ? "" : " ad-chord--far"}` }, under);
      });
      const m = X.meet(ls[0], ls[1]), seen = m && m[0] > 0 && m[0] < 640 && m[1] > 0 && m[1] < 460;
      if (seen) S("circle", { cx: m[0], cy: m[1], r: 8, class: "ad-dot" }, under);
      grips.forEach((g) => g.draw());
      const pairsSay = n === 3 ? "Each two circles cross." : n ? `${n === 1 ? "Only one pair" : "Only two pairs"} of circles ${n === 1 ? "crosses" : "cross"}.` : "No two circles cross.";
      says.textContent = `${pairsSay} ${seen ? "The three lines meet in the golden point." : m ? "The three lines meet outside the picture." : "The centres lie on one line, and the lines do not meet in one single point."}${n < 3 ? " The dashed lines belong to pairs without common points." : ""}`;
    };
    box.append(says);
    draw();
  },

  eye(box) {
    let which = 0, lamp = [0.3, 0.3, 0.3];
    const svg = picture(box, "0 0 640 300", "A wall: on the left the light to be matched, on the right the three lamps"), says = line();
    const left = S("path", { d: "M320 20A130 130 0 0 0 320 280Z" }, svg), right = S("path", { d: "M320 20A130 130 0 0 1 320 280Z" }, svg);
    S("circle", { cx: 320, cy: 150, r: 130, class: "ad-frame" }, svg);
    word(svg, 95, 158, "the light"), word(svg, 545, 158, "your lamps");
    const draw = () => {
      const want = X.lights[which], side = want.map((x, i) => x + Math.max(0, -lamp[i])), mine = lamp.map((x) => Math.max(0, x)), hit = X.near(want, lamp);
      left.setAttribute("fill", X.shown(side)), right.setAttribute("fill", X.shown(mine));
      const other = lamp.some((x) => x < 0), out = side.some((x) => x < 0);
      says.textContent = hit ? `A match${other ? ", with a lamp on the left side" : ""}. The two halves look the same.` : `Not yet the same.${other ? " A lamp with a minus sign shines on the left side." : ""}${out ? " Your screen can show the light on the left only roughly." : ""}`;
    };
    const s = ["Red", "Green", "Blue"].map((t, i) => slider(t, -0.6, 1, 0.05, lamp[i], (v) => ((lamp[i] = v), draw())));
    box.append(says, choice([[0, "First light"], [1, "Second light"], [2, "Blue-green light"]], 0, (v) => ((which = v), draw())), ...s);
    draw();
  },

  cover(box) {
    let p = 3, on = [];
    const svg = picture(box, "0 0 460 460", "The points of the plane modulo p"), says = line();
    const row = buttons([]);
    const draw = () => {
      svg.replaceChildren();
      const w = 400 / p, n = X.covered(on.map((i) => X.directions(p)[i]), p);
      for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) S("circle", { cx: 30 + w * (x + 0.5), cy: 430 - w * (y + 0.5), r: Math.min(24, w * 0.32), class: `ad-point${on.some((i) => X.onLine(X.directions(p)[i], [x, y], p)) ? " ad-point--in" : ""}${x || y ? "" : " ad-zero"}` }, svg);
      [...row.children].forEach((b, i) => b.setAttribute("aria-pressed", on.includes(i)));
      says.innerHTML = inline(!on.length ? "No line has been chosen. The thick circle is zero." : `$${on.length}$ ${on.length === 1 ? "line covers" : "lines cover"} $${n}$ of the $${p * p}$ points. ${n === p * p ? "**Nothing is left.**" : ""}`);
    };
    const lay = () => {
      on = [];
      row.replaceChildren(...buttons(X.directions(p).map(([a, b], i) => [`$(${a},${b})$`, () => ((on = on.includes(i) ? on.filter((j) => j !== i) : [...on, i]), draw())])).children);
      draw();
    };
    box.append(says, choice([[2, "$p = 2$"], [3, "$p = 3$"], [5, "$p = 5$"], [7, "$p = 7$"]], 3, (v) => ((p = v), lay())), row);
    lay();
  },

  squares(box) {
    const svg = picture(box, "0 0 460 460", "A magic square with seven square numbers"), says = line(), W = 146;
    X.seven.forEach((v, i) => {
      const x = 11 + W * (i % 3), y = 11 + W * Math.floor(i / 3), g = group(svg), r = Math.round(Math.sqrt(v)), is = r * r === v;
      const c = S("rect", { x, y, width: W, height: W, class: "ad-cell" }, g), t = S("text", { x: x + W / 2, y: y + W / 2 + 9 }, g);
      t.textContent = v;
      press(g, `The number ${v}`, () => {
        c.classList.toggle("ad-ok", is), c.classList.toggle("ad-mine", !is);
        t.textContent = is ? `${r}²` : v;
        says.innerHTML = inline(is ? `$${v} = ${r}^2$.` : `$${v}$ is not a square number. It lies between $${Math.floor(Math.sqrt(v))}^2$ and $${Math.floor(Math.sqrt(v)) + 1}^2$.`);
      });
    });
    says.innerHTML = inline(`All eight sums are $${3 * X.seven[4]}$. *Press the numbers.*`);
    box.append(says);
  },
};
