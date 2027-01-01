// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const text = (parent, [x, y], cls, words) => (S("text", { x, y, class: cls }, parent).textContent = words);
const seg = (parent, [a, b], [c, d], cls) => S("line", { x1: a, y1: b, x2: c, y2: d, class: cls }, parent);
const dot = (parent, [x, y], r, cls) => S("circle", { cx: x, cy: y, r, class: cls }, parent);
const log = () => el('<p class="log" aria-live="polite"></p>');
const which = (words) => el(`<p class="which">${words}</p>`);
const pt = ([x, y]) => `(${x}, ${y})`.replaceAll("-", "−");

export const pieces = {
  pairs(box) {
    const svg = picture(box, "0 0 640 470", "The pairs of numbers as points, and the way so far"), says = line(), l = log();
    const goals = [[17, 12], [7, 18], [19, 11], [12, 19]], u = 21, at = ([x, y]) => [40 + x * u, 440 - y * u];
    let goal = 0, way = [[1, 1]], done = "";
    const draw = () => {
      svg.replaceChildren();
      const now = way.at(-1), G = goals[goal];
      for (let x = 1; x <= 20; x++) for (let y = 1; y <= 20; y++) dot(svg, at([x, y]), 2, "speck");
      text(svg, [250, 466], "small", "first number"), text(svg, [48, 14], "small small--left", "second number");
      dot(svg, at(G), 12, "goal");
      way.forEach((p, i) => { if (i) seg(svg, at(way[i - 1]), at(p), "way"); });
      way.forEach((p, i) => dot(svg, at(p), i === way.length - 1 ? 9 : 5, "here"));
      text(svg, [560, 120], "small", "wanted"), text(svg, [560, 158], "num", pt(G));
      text(svg, [560, 240], "small", "now"), text(svg, [560, 278], "num num--you", pt(now));
      says.textContent = X.goalSays(now, G) || (way.length === 1 ? `Wanted: ${pt(G)}. You begin with (1, 1).` : `Now you have ${pt(now)}.`);
      l.textContent = done ? `History, the last step first: ${done}` : "No step yet.";
    };
    const go = (s) => () => { const p = X.step(s, way.at(-1)); if (Math.max(...p) > 20) says.textContent = "This step leads out of the picture. Take steps back."; else (way.push(p), (done = s + done), draw()); };
    box.append(side(says, l, buttons([["Step a", go("a")], ["Step b", go("b")], ["Take a step back", () => (way.length > 1 && (way.pop(), (done = done.slice(1))), draw())], ["Another pair", () => ((goal = (goal + 1) % goals.length), (way = [[1, 1]]), (done = ""), draw())]])));
    draw();
  },

  bricks(box) {
    const svg = picture(box, "0 0 640 210", "Two rows of bricks with letters"), says = line(), l = log(), rows = [el('<div class="buttons"></div>'), el('<div class="buttons"></div>')];
    const most = 14, w = 42;
    let k = 0, lay = [];
    const row = (r) => lay.filter((s) => s.r === r).map((s) => s.b);
    const draw = (extra = "") => {
      svg.replaceChildren();
      ["above", "below"].forEach((name, r) => {
        text(svg, [26, 28 + r * 100], "small small--left", name);
        let x = 26;
        for (const b of row(r)) {
          S("rect", { x: x + 1.5, y: 40 + r * 100, width: b.length * w - 3, height: 46, rx: 7, class: "brick" }, svg);
          [...b].forEach((c, i) => text(svg, [x + w * (i + 0.5), 71 + r * 100], "letter", c));
          x += b.length * w;
        }
      });
      const s = row(0).join("").length, t = row(1).join("").length;
      if (s && t && s !== t) seg(svg, [26 + Math.min(s, t) * w, 34], [26 + Math.min(s, t) * w, 194], "cut");
      says.textContent = X.bricksSay(row(0), row(1), X.lists[k]), l.textContent = extra;
    };
    const add = (r, b) => () => {
      const n = [0, 1].map((q) => [...row(q), ...(q === r ? [b] : [])]);
      if (n[0].length && n[1].length && n[0][0] === n[1][0]) return draw("The two rows must begin with different bricks.");
      if (n[r].join("").length > most) return draw("There is no more room.");
      if (X.over(n[0].join(""), n[1].join("")) === null) return draw(`${b} does not fit there: the letters would not be the same in both rows.`);
      lay.push({ r, b }), draw();
    };
    const ask = () => rows.forEach((d, r) => { const b = buttons(X.lists[k].map((v) => [`${v} ${r ? "below" : "above"}`, add(r, v)])); d.replaceChildren(...b.children); });
    box.append(side(says, l, choice(X.lists.map((b, i) => [i, b.join(", ")]), k, (v) => ((k = v), (lay = []), ask(), draw())), ...rows, buttons([["Take the last brick away", () => (lay.pop(), draw())], ["Begin again", () => ((lay = []), draw())]])));
    ask(), draw();
  },

  machines(box) {
    const svg = picture(box, "0 0 640 330", "Where the histories carry a part of the line"), says = line(), l = log();
    let kind = "half", w = ["D", "T"], on = 0;
    const draw = () => {
      svg.replaceChildren();
      const k = X.kinds[kind], p = 1 / (1 - k.m), x = (v) => 74 + (v / p) * 540;
      // the outline of a bar is 1 wide and lies inside, so that the bar ends exactly at its ends; the bar of row 0 has no outline
      for (let n = 0; n <= 6; n++) {
        text(svg, [54, 28 + n * 27], "small small--right", n);
        for (const h of X.words(n)) { const [a, b] = X.bar(h, k.l, k.m), e = n ? 0.5 : 0; S("rect", { x: x(a) + e, y: 14 + n * 27, width: x(b) - x(a) - 2 * e, height: 18, class: n === 0 ? "bar bar--all" : h[0] === "D" ? "bar bar--d" : "bar bar--t" }, svg); }
      }
      w.forEach((h, i) => {
        const [a, b] = X.bar(h, k.l, k.m), y = 226 + i * 50;
        S("rect", { x: x(a), y, width: x(b) - x(a), height: 16, class: `pick pick--${i}` }, svg);
        if (x(b) - x(a) < 4) S("path", { d: `M${x(a)} ${y - 1}l-6 -10h12z`, class: `pick pick--${i}` }, svg);
        S("rect", { x: 18, y: y - 4, width: 34, height: 27, rx: 5, class: `pick pick--${i}` }, svg), text(svg, [35, y + 17], "small small--on", i + 1);
        text(svg, [74, y + 37], "mono", h || "no step");
      });
      says.textContent = X.machinesSay(...w, k);
      l.textContent = w.map((h, i) => { const [a, b] = X.bar(h, k.l, k.m), s = (b - a) / p, f = (v) => (v !== 0 && Math.abs(v) < 0.001 ? v.toExponential(4).replace("-", "−") : +v.toFixed(6)); return `${i + 1}: times ${f(s)}, plus ${f(a)}`; }).join(". ") + ". (Rounded. The sentence above does not compare the rounded numbers.)";
    };
    const write = (t) => () => { if (w[on].length < 27) (w[on] += t), draw(); else says.textContent = "There is room for 27 steps."; };
    const pick = choice([[0, "Write history 1"], [1, "Write history 2"]], on, (v) => (on = v));
    box.append(side(says, l, choice([["half", "$\\lambda = \\mu = \\frac12$"], ["gold", "$\\lambda = \\mu = 0.618\\dots$"], ["thirds", "$\\lambda = \\mu = \\frac23$"], ["late", "$\\lambda = \\frac23,\\ \\mu = \\frac35$"]], kind, (v) => ((kind = v), draw())), pick, buttons([["D", write("D")], ["T", write("T")], ["Take a letter back", () => ((w[on] = w[on].slice(0, -1)), draw())], ["Empty both", () => ((w = ["", ""]), draw())], ["Two long ones", () => ((w = [...X.late]), draw())]])));
    draw();
  },

  home(box) {
    const svg = picture(box, "0 0 640 560", "Points with whole numbers, and the way home from one of them"), says = line(), l = log(), u = 40, at = ([x, y]) => [320 + x * u, 280 - y * u];
    let p = [5, 4];
    seg(svg, at([-6.7, 0]), at([6.7, 0]), "axis"), seg(svg, at([0, -6.7]), at([0, 6.7]), "axis"), seg(svg, at([-6.6, -6.6]), at([6.6, 6.6]), "edge"), seg(svg, at([-6.6, 6.6]), at([6.6, -6.6]), "edge");
    for (let x = -6; x <= 6; x++) for (let y = -6; y <= 6; y++) if (x || y) { const [a, b] = X.home([x, y]).end; dot(svg, at([x, y]), 6, a && b ? "spot spot--ring" : b ? "spot spot--up" : "spot spot--flat"); }
    const over = S("g", {}, svg);
    const pull = grip(svg, { label: () => `The point ${pt(p)}`, cls: "hold", step: u, at: () => at(p), to: ([a, b]) => { const c = [a - 320, 280 - b].map((v) => Math.max(-6, Math.min(6, Math.round(v / u)))); if (c[0] || c[1]) ((p = c), draw()); } });
    const draw = () => {
      over.replaceChildren();
      const { way, word } = X.home(p);
      way.forEach((q, i) => { if (i) seg(over, at(way[i - 1]), at(q), "way"); });
      way.forEach((q) => dot(over, at(q), 8, "here"));
      pull.draw?.();
      says.textContent = X.homeSays(p);
      l.textContent = word ? `${way.map(pt).join(", ")}. The steps back, in the order of the way: ${[...word].join(", ")}.` : "";
    };
    box.append(side(says, l, which("Pull the ring to another point, or use the arrow keys.")));
    draw();
  },

  paper(box) {
    const svg = picture(box, "0 0 640 420", "A sheet with the letter F, and where it has been"), says = line(), l = log();
    const sheet = [[-26, -38], [26, -38], [26, 38], [-26, 38]], F = [[-12, 26], [-12, -26], [14, -26], [14, -16], [-2, -16], [-2, -4], [9, -4], [9, 6], [-2, 6], [-2, 26]], c = { x: [-40, 16], y: [44, -10] };
    const m = { x: ["turn", 70], y: ["turn", -100] };
    let n = 0;
    const motion = (k) => (m[k][0] === "turn" ? X.turnAbout((m[k][1] * Math.PI) / 180, 1, c[k]) : [[1, 0], k === "x" ? [m[k][1], 0] : [m[k][1] * 0.4, m[k][1] * 0.8]]);
    const draw = () => {
      svg.replaceChildren();
      const T = X.trail(X.fool, motion("x"), motion("y")), all = [...T.flatMap((g) => sheet.map((p) => X.put(g, p))), c.x, c.y];
      const lo = [0, 1].map((i) => Math.min(...all.map((p) => p[i]))), hi = [0, 1].map((i) => Math.max(...all.map((p) => p[i]))), s = Math.min(2.6, 600 / (hi[0] - lo[0]), 380 / (hi[1] - lo[1]));
      const to = ([x, y]) => [320 + s * (x - (lo[0] + hi[0]) / 2), 210 + s * (y - (lo[1] + hi[1]) / 2)], poly = (P, g, cls) => S("polygon", { points: P.map((p) => to(X.put(g, p)).join()).join(" "), class: cls }, svg);
      for (let i = 0; i < n; i++) poly(sheet, T[i], "sheet sheet--was");
      for (let i = 1; i <= n; i++) seg(svg, to(X.put(T[i - 1], [0, 0])), to(X.put(T[i], [0, 0])), "track");
      poly(sheet, T[0], "sheet sheet--first"), poly(F, T[0], "eff eff--first");
      poly(sheet, T[n], "sheet sheet--now"), poly(F, T[n], "eff");
      for (const k of "xy") if (m[k][0] === "turn") { const q = to(c[k]); dot(svg, q, 13, "pin"), text(svg, [q[0], q[1] + 7], "pin__name", k); }
      says.textContent = X.trackSays(n);
      const w = X.fool, i = w.length - n;
      l.textContent = `Still to do, from right to left: ${w.slice(0, i) || "nothing"}. ${n ? `Done: ${w.slice(i)}.` : ""}`;
    };
    const set = (k) => [which(`The motion ${k}`), choice([["turn", "A turn"], ["shift", "A shift"]], "turn", (v) => ((m[k][0] = v), draw())), slider(`How far (${k})`, -180, 180, 1, m[k][1], (v) => ((m[k][1] = v), draw()))];
    box.append(side(says, l, buttons([["Next motion", () => ((n = Math.min(14, n + 1)), draw())], ["All fourteen", () => ((n = 14), draw())], ["Back to the beginning", () => ((n = 0), draw())]]), ...set("x"), ...set("y")));
    draw();
  },

  small(box) {
    const svg = picture(box, "0 0 640 420", "The places of a small world"), says = line(), l = log();
    let p = 5, word = "aaa", at0 = [1, 0], note = "";
    const u = () => 380 / p, at = ([x, y]) => [320 + (x - (p - 1) / 2) * u(), 210 - (y - (p - 1) / 2) * u()];
    const under = S("g", {}, svg);
    const pull = grip(svg, { label: () => `The place ${pt(at0)}`, cls: "hold", step: 1, at: () => at(at0), to: ([a, b]) => { const [c, d] = at(at0), [e, f] = [a - c, b - d]; // an arrow key moves by 1: that is one place
      if (Math.abs(e) + Math.abs(f) === 1) ([a, b] = [c + e * u(), d + f * u()]);
      at0 = [a - 320, 210 - b].map((v) => Math.max(0, Math.min(p - 1, Math.round(v / u() + (p - 1) / 2)))); draw(); } });
    const draw = () => {
      under.replaceChildren();
      for (const q of X.places(p)) { const home = `${X.carry(word, q, p)}` === `${q}`; dot(under, at(q), Math.min(16, u() * 0.28), home ? "place place--home" : "place"); }
      const to = X.carry(word, at0, p);
      if (`${to}` !== `${at0}`) seg(under, at(at0), at(to), "way"), dot(under, at(to), 7, "here");
      pull.draw();
      says.textContent = note || X.smallSays(word, p);
      l.textContent = `The word: ${word || "empty"}. It carries ${pt(at0)} to ${pt(to)}. ${X.fooledSay(word)}`;
      note = "";
    };
    const write = (s) => () => { if (word && X.opposite(word.at(-1), s)) note = `${word.at(-1)} and ${s} beside each other would be a detour.`; else if (word.length === 24) note = "There is room for 24 letters."; else word += s; draw(); };
    box.append(side(says, l, choice(X.worlds.map((v) => [v, `The world with ${v}`]), p, (v) => ((p = v), (at0 = [1, 0]), draw())), buttons([..."aAbB"].map((s) => [s, write(s)])), buttons([["Take a letter back", () => ((word = word.slice(0, -1)), draw())], ["Empty word", () => ((word = ""), draw())]]), which("The full places come back. Pull the ring to see where a place goes.")));
    draw();
  },

  rounds(box) {
    const svg = picture(box, "0 0 640 430", "Points that go round"), says = line(), l = log();
    let m = 0.7;
    const draw = () => {
      svg.replaceChildren();
      const n = X.nearest(m), k = m >= 2 ? 6 : 40, W = X.walk(m, k), far = Math.max(1.2, ...W.map(([x, y]) => Math.max(Math.abs(x) / 1.45, Math.abs(y)))), at = ([x, y]) => [320 + (x / far) * 195, 215 - (y / far) * 195];
      seg(svg, [20, 215], [620, 215], "axis"), seg(svg, [320, 10], [320, 420], "axis");
      const shown = 2 * (m >= 2 ? 6 : (n?.rounds ?? 12));
      for (let i = 1; i <= shown; i++) seg(svg, at(W[i - 1]), at(W[i]), "track");
      W.forEach((p, i) => i % 2 === 0 && dot(svg, at(p), 5, "stop"));
      dot(svg, at([0, 1]), 10, "ring");
      says.textContent = X.roundsSays(m);
      l.textContent = `The step is ${m === Math.SQRT2 - 1 ? "√2 − 1, about 0.4142" : +m.toFixed(4)}. The ring is the beginning, (0, 1).`;
    };
    const s = slider("The step $m$", 0.1, 2.3, 0.0005, m, (v) => ((m = v), draw())), to = (v) => () => ((m = v), (s.querySelector("input").value = v), draw());
    box.append(side(says, l, s, buttons([["A little less", () => to(X.nudge(m, -1))()], ["A little more", () => to(X.nudge(m, 1))()], ["1", to(1)], ["2", to(2)], ["√2 − 1", to(Math.SQRT2 - 1)]])));
    draw();
  },
};
