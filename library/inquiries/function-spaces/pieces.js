// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, picture, line, buttons, choice, slider, grip } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const f1 = (x) => x.toFixed(1);
const join = (list, close = "") => `M${list.map((p) => p.map(f1).join(" ")).join("L")}${close}`;
const dot = (parent, [x, y], r, cls) => S("circle", { cx: f1(x), cy: f1(y), r, class: cls }, parent);
const text = (parent, [x, y], cls, words) => (S("text", { x: f1(x), y: f1(y), class: cls }, parent).textContent = words);
const move = (node, [x, y]) => (node.setAttribute("cx", f1(x)), node.setAttribute("cy", f1(y)));
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));

export const pieces = {
  judges(box) {
    const svg = picture(box, "0 0 640 250", "The original, a flat line, and a copy with teeth"), says = line(), at = ([x, y]) => [30 + 580 * x, 226 - 200 * y];
    let n = 3, h = 0.2, p = 0.9;
    S("path", { d: join([at([0, 0]), at([1, 0])]), class: "judges__first" }, svg);
    const copy = S("path", { class: "judges__copy" }, svg);
    const cards = el('<div class="judges__cards"></div>'), names = ["greatest gap", "area between", "length, first 1"], mood = ["content", "so so", "furious"];
    const card = names.map((name) => {
      const c = el(`<div class="judges__card"><small>${name}</small><b></b><i></i></div>`);
      cards.append(c);
      return c;
    });
    const draw = () => {
      copy.setAttribute("d", join(X.teeth(n, h, p).map(at)));
      const r = X.toothed(n, h, p), m = X.moods(r);
      [r.gap.toFixed(2), r.area.toFixed(3), r.length.toFixed(2)].forEach((v, i) => {
        card[i].querySelector("b").textContent = v;
        card[i].querySelector("i").textContent = mood[m[i]];
        card[i].dataset.mood = m[i];
      });
      says.textContent = X.judgeWords(m);
    };
    box.append(side(cards, says, slider("How many teeth", 1, 40, 1, n, (v) => ((n = v), draw())), slider("How high", 0, 1, 0.01, h, (v) => ((h = v), draw())), slider("How much of the paper they take up", 0.01, 1, 0.01, p, (v) => ((p = v), draw()))));
    draw();
  },

  leash(box) {
    const pair = el('<div class="leash__pair"></div>');
    box.append(pair);
    const land = picture(pair, "0 0 340 280", "The line of the person, the line of the dog, and the leash"), svg = picture(pair, "0 0 350 335", "The square of all pairs of places"), says = line();
    let leash = 1.2, pos = [0, 0];
    const at = ([x, y]) => [12 + 39 * x, 210 - 50 * y], Q = 290, sq = ([s, t]) => [44 + Q * s, 306 - Q * t];
    S("path", { d: join(X.lines.person.map(at)), class: "leash__line" }, land);
    S("path", { d: join(X.lines.dog.map(at)), class: "leash__line leash__line--dog" }, land);
    const rope = S("line", { class: "leash__rope" }, land), A = dot(land, [0, 0], 9, "leash__person"), B = dot(land, [0, 0], 9, "leash__dog");
    S("rect", { x: 44, y: 306 - Q, width: Q, height: Q, class: "leash__frame" }, svg);
    const dark = S("path", { class: "leash__dark" }, svg), trail = S("path", { class: "leash__trail" }, svg);
    S("rect", { x: 44 + Q - 14, y: 306 - Q, width: 14, height: 14, class: "leash__goal" }, svg);
    text(svg, [189, 328], "leash__name", "the person goes on");
    const up = S("text", { x: 30, y: 161, class: "leash__name", transform: "rotate(-90 30 161)" }, svg);
    up.textContent = "the dog goes on";
    let way = [[0, 0]];
    const N = 96, gaps = X.range(N).map((j) => X.range(N).map((i) => X.apart((i + 0.5) / N, (j + 0.5) / N)));
    const shade = () => {
      let d = "";
      gaps.forEach((row, j) => {
        for (let i = 0; i < N; i++) {
          if (row[i] <= leash) continue;
          let k = i;
          while (k < N && row[k] > leash) k++;
          const [x, y] = sq([i / N, (j + 1) / N]), w = (Q * (k - i)) / N, u = Q / N + 0.3;
          d += `M${f1(x)} ${f1(y)}h${f1(w)}v${u.toFixed(2)}h${f1(-w)}z`;
          i = k;
        }
      });
      dark.setAttribute("d", d);
    };
    const hand = grip(svg, { label: () => `Person at ${Math.round(100 * pos[0])} percent, dog at ${Math.round(100 * pos[1])} percent of the way`, cls: "leash__hand", step: 6, at: () => sq(pos), to: ([x, y]) => {
      const goal = [(x - 44) / Q, (306 - y) / Q];
      // In several short pulls, so that the trail shows the way.
      for (let k = 0; k < 12; k++) {
        const next = X.pull(pos, [pos[0] + (goal[0] - pos[0]) / (12 - k), pos[1] + (goal[1] - pos[1]) / (12 - k)], leash);
        if (next[0] === pos[0] && next[1] === pos[1]) continue;
        way.push((pos = next));
      }
      draw();
    } });
    const draw = () => {
      const p = at(X.along(X.lines.person, pos[0])), q = at(X.along(X.lines.dog, pos[1]));
      move(A, p);
      move(B, q);
      [["x1", p[0]], ["y1", p[1]], ["x2", q[0]], ["y2", q[1]]].forEach(([k, v]) => rope.setAttribute(k, f1(v)));
      trail.setAttribute("d", join(way.map(sq)));
      hand.draw();
      says.textContent = X.leashWords(pos, leash);
    };
    const again = () => ((pos = [0, 0]), (way = [[0, 0]]), draw());
    box.append(side(says, slider("Length of the leash", 0.8, 2.6, 0.05, leash, (v) => ((leash = v), shade(), again())), buttons([["Begin again", again]])));
    shade();
    draw();
  },

  report(box) {
    const svg = picture(box, "0 0 640 400", "Her walk against the time, and what has been reported"), says = line(), at = ([t, y]) => [50 + 560 * t, 200 - 190 * y];
    let which = 0, said = [];
    X.range(9).forEach((k) => S("path", { d: `M${50 + 70 * k} 10V390`, class: "report__grid" }, svg));
    S("path", { d: "M50 200H610", class: "report__axis" }, svg);
    text(svg, [36, 206], "report__name", "0");
    const tube = S("path", { class: "report__tube" }, svg), hers = S("path", { class: "report__hers" }, svg), mine = S("path", { class: "report__mine" }, svg), end = dot(svg, [0, 0], 8, "report__end");
    const draw = () => {
      const w = X.walks[which], done = (said.length + 1) / 8, times = X.range(said.length + 2).map((k) => k / 8), r = times.map((t) => [t, X.reported(said, t)]);
      hers.setAttribute("d", join(X.range(129).map((k) => at([k / 128, X.place(w, k / 128)]))));
      mine.setAttribute("d", join(r.map(at)));
      tube.setAttribute("d", join([...r.map(([t, y]) => at([t, y + 0.125])), ...r.reverse().map(([t, y]) => at([t, y - 0.125]))], "Z"));
      move(end, at([done, X.reported(said, done)]));
      says.textContent = X.reportWords(w, said);
    };
    const say = (yes) => () => said.length < 7 && ((said = [...said, yes]), draw());
    box.append(side(buttons([["Yes, up", say(true)], ["No, down", say(false)], ["One step back", () => ((said = said.slice(0, -1)), draw())], ["Another walk", () => ((which = (which + 1) % X.walks.length), (said = []), draw())]]), says));
    draw();
  },

  tack(box) {
    const svg = picture(box, "0 0 420 470", "The channel, with the north at the top, and the course of the boat"), says = line(), at = ([t, x]) => [210 + 420 * x, 445 - 420 * t];
    let name = "narrow", pos = [0, 0], dir = 1, turns = 0, course = [[0, 0]];
    const water = S("path", { class: "tack__water" }, svg), way = S("path", { class: "tack__way" }, svg), boat = S("path", { d: "M0 -13L8 10L0 5L-8 10Z", class: "tack__boat" }, svg);
    text(svg, [210, 17], "tack__name", "harbour");
    const draw = () => {
      const c = X.channels[name], bank = (s) => X.range(51).map((k) => at([k / 50, c.mid(k / 50) + s * c.half]));
      water.setAttribute("d", join([...bank(-1), ...bank(1).reverse()], "Z"));
      way.setAttribute("d", join([...course, [pos[0] / 200, pos[1]]].map(at)));
      const [x, y] = at([pos[0] / 200, pos[1]]);
      boat.setAttribute("transform", `translate(${f1(x)} ${f1(y)}) rotate(${45 * dir})`);
      says.textContent = X.tackWords(c, pos[0], turns, dir);
    };
    const go = (most) => () => ((pos = X.sail(X.channels[name], pos, dir, most)), draw());
    const again = () => ((pos = [0, 0]), (dir = 1), (turns = 0), (course = [[0, 0]]), draw());
    const turn = () => {
      if (pos[0] === 200) return;
      dir = -dir;
      if (pos[0]) (turns++, course.push([pos[0] / 200, pos[1]]));
      draw();
    };
    box.append(side(buttons([["Sail a little", go(8)], ["Sail to the bank", go(200)], ["Turn", turn], ["Begin again", again]]), says, choice(Object.entries(X.channels).map(([k, v]) => [k, v.name]), name, (n) => ((name = n), again()))));
    draw();
  },

  forest(box) {
    const svg = picture(box, "0 0 640 380", "A walk with five points, and the narrowest strip into which it fits"), says = line(), U = 200;
    let P = [[0.5, 0.75], [1.05, 1.15], [1.6, 0.8], [2.1, 1.2], [2.65, 0.85]];
    const at = ([x, y]) => [U * x, U * y], strip = S("path", { class: "forest__strip" }, svg), edges = S("path", { class: "forest__edges" }, svg), way = S("path", { class: "forest__way" }, svg);
    const hands = P.map((_, i) => grip(svg, { label: () => `Point ${i + 1} of 5`, cls: "forest__hand", step: 4, at: () => at(P[i]), to: ([x, y]) => ((P[i] = [clamp(x / U, 0.1, 3.1), clamp(y / U, 0.1, 1.8)]), draw()) }));
    const draw = () => {
      const { dir, lo, hi } = X.narrowest(P), n = dir, e = [-n[1], n[0]], corner = (v, s) => at([n[0] * v + e[0] * s, n[1] * v + e[1] * s]);
      strip.setAttribute("d", join([corner(lo, -9), corner(lo, 9), corner(hi, 9), corner(hi, -9)], "Z"));
      edges.setAttribute("d", join([corner(lo, -9), corner(lo, 9)]) + join([corner(hi, -9), corner(hi, 9)]));
      way.setAttribute("d", join(P.map(at)));
      hands.forEach((g) => g.draw());
      says.textContent = X.forestWords(P);
    };
    box.append(side(says));
    draw();
  },

  late(box) {
    const svg = picture(box, "-330 -230 660 460", "Signs on the ice, and two movements from the same start"), says = line(), at = ([x, y]) => [105 * x, -105 * y];
    let name = "round", delay = 0.2;
    const signs = S("path", { class: "late__signs" }, svg), tips = S("g", {}, svg), true_ = S("path", { class: "late__true" }, svg), hers = S("path", { class: "late__hers" }, svg), start = dot(svg, [0, 0], 8, "late__start"), end = dot(svg, [0, 0], 8, "late__end");
    const rink = () => {
      const r = X.rinks[name];
      let d = "";
      tips.replaceChildren();
      for (let x = -2.75; x <= 2.76; x += 0.5) for (let y = -1.75; y <= 1.76; y += 0.5) {
        const v = r.sign([x, y]), p = at([x, y]), q = [p[0] + 2.6 * v[0], p[1] - 2.6 * v[1]];
        d += join([p, q]);
        dot(tips, q, 3, "late__tip");
      }
      signs.setAttribute("d", d);
    };
    const draw = () => {
      const r = X.rinks[name], T = X.skate(r, 0), H = X.skate(r, delay), thin = (P) => P.filter((_, k) => k % 8 === 0);
      true_.setAttribute("d", join(thin(T).map(at)));
      hers.setAttribute("d", join(thin(H).map(at)));
      move(start, at(r.start));
      move(end, at(H.at(-1)));
      says.textContent = X.lateWords(delay, X.greatestGap(T, H));
    };
    box.append(side(says, slider("Delay", 0.01, 0.25, 0.01, delay, (v) => ((delay = v), draw())), choice(Object.entries(X.rinks).map(([k, v]) => [k, v.name]), name, (n) => ((name = n), rink(), draw()))));
    rink();
    draw();
  },

  clocks(box) {
    const svg = picture(box, "0 0 420 210", "The hour hands of the two clocks at the end of the time"), says = line();
    let rate = 10, T = 100, allowed = 0.1;
    const R = 80, C = [210, 105], tip = (a) => [C[0] + R * Math.sin(a), C[1] - R * Math.cos(a)];
    S("circle", { cx: C[0], cy: C[1], r: 96, class: "clocks__dial" }, svg);
    X.range(12).forEach((k) => {
      const a = (k * Math.PI) / 6;
      S("path", { d: join([[C[0] + 88 * Math.sin(a), C[1] - 88 * Math.cos(a)], [C[0] + 95 * Math.sin(a), C[1] - 95 * Math.cos(a)]]), class: "clocks__mark" }, svg);
    });
    const slow = S("path", { class: "clocks__slow" }, svg), right = S("path", { class: "clocks__right" }, svg), gap = S("path", { class: "clocks__gap" }, svg);
    right.setAttribute("d", join([C, tip(0)]));
    const draw = () => {
      const q = tip(-X.lagAngle(rate, T));
      slow.setAttribute("d", join([C, q]));
      gap.setAttribute("d", join([tip(0), q]));
      says.textContent = X.clockWords(rate, T, allowed);
    };
    box.append(side(says, slider("How long you look", 0, 5.56, 0.02, 2, (v) => ((T = 10 ** v), draw())), slider("The gap you allow", 0.01, 1, 0.01, allowed, (v) => ((allowed = v), draw())), slider("Error of the clock", -6, 2, 0.05, 1, (v) => ((rate = 10 ** v), draw()))));
    draw();
  },

  screw(box) {
    const svg = picture(box, "0 0 640 270", "The gap at each time from 0 to 10"), says = line(), at = ([t, g]) => [44 + 57 * t, 226 - 100 * g];
    let name = "clock", v = 0, time = 4;
    [0, 1, 2].forEach((g) => (S("path", { d: join([at([0, g]), at([10, g])]), class: g ? "report__grid" : "report__axis" }, svg), text(svg, [24, 232 - 100 * g], "report__name", String(g))));
    [0, 5, 10].forEach((t) => text(svg, [44 + 57 * t, 256], "report__name", String(t)));
    const curve = S("path", { class: "report__mine" }, svg), mark = S("path", { class: "screw__mark" }, svg), end = dot(svg, [0, 0], 8, "screw__dot");
    const cards = el('<div class="judges__cards"></div>'), out = ["at your time", "greatest up to 10", "greatest for all time"].map((n) => {
      const c = el(`<div class="judges__card"><small>${n}</small><b></b></div>`);
      cards.append(c);
      return c.querySelector("b");
    });
    const draw = () => {
      const f = X.families[name], z = X.screwAt(v), times = name === "clock" ? X.range(201).map((k) => k / 20) : [0, z, 2 * z, 10], g = f.gap(z, time);
      curve.setAttribute("d", join(times.map((t) => at([t, f.gap(z, t)]))));
      mark.setAttribute("d", join([at([time, 0]), at([time, 2])]));
      move(end, at([time, g]));
      [g, f.upTo(z, 10), f.ever()].forEach((x, i) => (out[i].textContent = X.gapWords(x)));
      says.textContent = `The screw stands at z = ${+z.toPrecision(2)}. Your time is ${time.toFixed(1)}.`;
    };
    box.append(side(cards, says, slider("Screw, towards 0", 0, 3, 0.05, v, (x) => ((v = x), draw())), slider("Your time", 0, 10, 0.1, time, (x) => ((time = x), draw())), choice(Object.entries(X.families).map(([k, f]) => [k, f.name]), name, (n) => ((name = n), draw()))));
    draw();
  },
};
