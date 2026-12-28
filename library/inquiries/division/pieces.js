import { inline, el, S, picture, line, buttons, choice, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);
const curve = (at, f) => { const q = at.map(f).map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`); return `M${q[0]}C${q[1]} ${q[2]} ${q[3]}`; };

/** Draws the ropes with the number x into the group g, a square of the side w with the corner (x0, y0). */
function rope(g, x, x0, y0, w) {
  g.replaceChildren();
  const f = ([a, b]) => [x0 + w * a, y0 + w * b], thick = Math.max(4, 15 - 1.1 * m.crossings(x));
  for (const s of m.lines(x)) {
    const d = curve(s.at, f);
    if (s.over) S("path", { d, class: "rope__gap", "stroke-width": thick * 2.1 }, g);
    S("path", { d, class: `rope__line rope__line--${s.rope}`, "stroke-width": thick }, g);
  }
}
const corners = [[0, 0], [1, 0], [0, 1], [1, 1]];

export const pieces = {
  game(box) {
    let first = m.PAIRS[0], you = true, a, b, last, won;
    const says = line(), art = picture(box, "0 0 700 170", "The two numbers as bars"), act = el('<div class="game__act"></div>');
    const draw = () => {
      art.replaceChildren();
      const top = Math.max(...first);
      [a, b].forEach((v, i) => {
        S("rect", { x: 4, y: 12 + 82 * i, width: 600, height: 60, rx: 4, class: "game__far" }, art);
        if (v) S("rect", { x: 4, y: 12 + 82 * i, width: (600 * v) / top, height: 60, rx: 4, class: `game__bar${v === Math.min(a, b) && a !== b ? " game__bar--small" : ""}` }, art);
        text({ x: 692, y: 56 + 82 * i, class: "game__name" }, v, art);
      });
      say(says, m.gameSays(a, b, won, last));
      const small = Math.min(a, b);
      act.replaceChildren(m.over(a, b) ? el("<span></span>") : buttons(m.moves(a, b).map((k) => [`Take $${k === 1 ? small : `${k} \\cdot ${small}`}$`, () => go(k)])));
    };
    const machine = () => { const k = m.reply(a, b), s = Math.min(a, b); [a, b] = m.take(a, b, k); last = [k, s]; if (m.over(a, b)) won = "you"; };
    const go = (k) => {
      [a, b] = m.take(a, b, k);
      last = null;
      if (m.over(a, b)) won = "machine";
      else machine();
      draw();
      act.querySelector("button")?.focus({ preventScroll: true });
    };
    const begin = () => { [a, b] = first; last = null; won = null; if (!you) machine(); draw(); };
    box.prepend(
      choice(m.PAIRS.map((p) => [p, `$${p[0]}, ${p[1]}$`]), first, (p) => ((first = p), begin())),
      choice([[true, "You begin"], [false, "The machine begins"]], you, (v) => ((you = v), begin())),
      buttons([["The same pair again", begin]]), says,
    );
    box.append(act);
    begin();
  },

  ropes(box) {
    let x = [0, 1], past = [], shown = false;
    const says = line(), art = picture(box, "0 0 520 400", "Two ropes held at four corners"), g = S("g", {}, art);
    corners.forEach(([i, j]) => S("circle", { cx: 100 + 320 * i, cy: 40 + 320 * j, r: 15, class: "rope__hand" }, art));
    const draw = () => { rope(g, x, 100, 40, 320); say(says, m.ropesSay(x, past.length, shown)); };
    const go = (f) => { const y = f(x); if (m.crossings(y) > 14) return say(says, "The ropes are too short for more crossings. Undo some of them."); past.push(x); x = y; draw(); };
    box.prepend(
      buttons([["Twist", () => go(m.twist)], ["Turn", () => go(m.turn)], ["One move back", () => past.length && ((x = past.pop()), draw())], ["Two new ropes", () => ((x = [0, 1]), (past = []), draw())]]),
      choice([[false, "Without the number"], [true, "With the number"]], shown, (v) => ((shown = v), draw())), says,
    );
    draw();
  },

  ends(box) {
    let x = [0, 1], e = [0, 0, 1, 1];
    const says = line(), art = picture(box, "0 0 520 400", "The ropes with numbers at the four ends"), g = S("g", {}, art);
    const names = corners.map(([i, j]) => S("text", { x: 260 + (i ? 200 : -200), y: 54 + 320 * j, class: "rope__name", "text-anchor": i ? "start" : "end" }, art));
    corners.forEach(([i, j]) => S("circle", { cx: 100 + 320 * i, cy: 40 + 320 * j, r: 15, class: "rope__hand" }, art));
    const draw = () => { rope(g, x, 100, 40, 320); names.forEach((n, i) => (n.textContent = String(e[i]).replace("-", "−"))); say(says, m.endsSay(e, x)); };
    const go = (f, h) => { const y = f(x); if (m.crossings(y) > 14) return say(says, "The ropes are too short for more crossings. Begin again."); x = y; e = h(e); draw(); };
    box.prepend(buttons([["Twist", () => go(m.twist, m.twistEnds)], ["Turn", () => go(m.turn, m.turnEnds)], ["Begin again", () => ((x = [0, 1]), (e = [0, 0, 1, 1]), draw())]]), says);
    draw();
  },

  rhythm(box) {
    let ring = m.RINGS[0], p, dots, timer = null, sound = null;
    const says = line(), art = picture(box, "0 0 460 460", "Places on a circle"), at = (j, n, r) => [230 + r * Math.sin((2 * Math.PI * j) / n), 230 - r * Math.cos((2 * Math.PI * j) / n)];
    const arcs = S("g", {}, art), spots = S("g", {}, art);
    const stop = () => { clearInterval(timer); timer = null; dots?.forEach((d) => d.classList.remove("is-now")); play.firstElementChild.textContent = "Listen to two rounds"; };
    const begin = () => {
      const n = ring[1];
      stop();
      p = Array(n).fill(false);
      spots.replaceChildren();
      dots = p.map((_, j) => {
        const [cx, cy] = at(j, n, 185), d = S("circle", { cx, cy, r: n > 12 ? 19 : 27, class: "rhythm__dot" }, spots);
        press(d, `Place ${j}`, () => { p[j] = !p[j]; draw(); });
        return d;
      });
      draw();
    };
    const arc = (first, m2, r, cls) => { const n = p.length, a = at(first - 0.4, n, r), b = at(first + m2 - 0.6, n, r); S("path", { d: `M${a}A${r} ${r} 0 ${(m2 - 0.2) * 2 > n ? 1 : 0} 1 ${b}`, class: cls }, arcs); };
    const draw = () => {
      arcs.replaceChildren();
      dots.forEach((d, j) => { d.classList.toggle("is-on", p[j]); d.setAttribute("aria-pressed", p[j]); });
      const u = p.filter(Boolean).length === ring[0] && m.uneven(p);
      if (u) arc(u[1], u[0], 128, "rhythm__few"), arc(u[2], u[0], 146, "rhythm__many");
      say(says, m.rhythmSays(p, ring[0]));
    };
    const tick = (on) => {
      try {
        sound ??= new AudioContext();
        const o = sound.createOscillator(), v = sound.createGain(), t = sound.currentTime;
        o.frequency.value = on ? 520 : 1400;
        v.gain.setValueAtTime(on ? 0.3 : 0.025, t);
        v.gain.exponentialRampToValueAtTime(0.0001, t + (on ? 0.16 : 0.03));
        o.connect(v).connect(sound.destination);
        o.start(t);
        o.stop(t + 0.2);
      } catch { /* no sound here: the circle still shows the beat */ }
    };
    const play = buttons([["Listen to two rounds", () => {
      if (timer) return stop();
      let j = 0;
      play.firstElementChild.textContent = "Stop";
      const step = () => {
        const n = p.length;
        if (j === 2 * n || !box.isConnected) return stop();
        dots.forEach((d, i) => d.classList.toggle("is-now", i === j % n));
        tick(p[j % n]);
        j++;
      };
      step();
      timer = setInterval(step, 210);
    }]]);
    box.prepend(choice(m.RINGS.map((r) => [r, `$${r[0]}$ in $${r[1]}$`]), ring, (r) => ((ring = r), begin())), play, says);
    begin();
  },

  bread(box) {
    let first = m.LOAVES[0], rest, taken, size;
    const says = line(), art = picture(box, "0 0 700 110", "What is left of the bread"), list = el('<p class="bread__list"></p>'), knife = el('<div class="bread__knife"></div>'), now = el('<p class="bread__now"></p>');
    const num = (x) => Number(x[0]) / Number(x[1]);
    const draw = () => {
      art.replaceChildren();
      const full = num(first), w = (v) => (692 * v) / full;
      let x = 4;
      taken.forEach((d, i) => { const l = w(1 / Number(d)); S("rect", { x, y: 15, width: Math.max(l - 2, 0.6), height: 80, class: `bread__cut bread__cut--${i % 2}` }, art); x += l; });
      if (rest[0]) S("rect", { x, y: 15, width: Math.max(696 - x, 1.5), height: 80, class: "bread__rest" }, art);
      list.innerHTML = taken.length ? inline(`$${m.frac(first)} =$ ${taken.map((d) => `$\\frac1{${d}}$`).join(" $+$ ")}${rest[0] ? ` $+$ $${m.frac(rest)}$` : ""}`) : "&nbsp;";
      say(says, m.breadSays(first, rest, taken));
      now.innerHTML = rest[0] ? inline(`Your piece: $\\frac1{${size}}$`) : "&nbsp;";
    };
    const change = (d) => { if (!rest[0]) return; size = size + d < 2n ? 2n : size + d; draw(); };
    const go = (d) => {
      if (!rest[0]) return;
      if (d < m.least(rest)) return say(says, `$\\frac1{${d}}$ is more than what is left.`);
      if (taken.includes(d)) return say(says, `$\\frac1{${d}}$ has been used already.`);
      taken.push(d);
      rest = m.cut(rest, d);
      draw();
    };
    const begin = () => { rest = first; taken = []; size = 2n; draw(); };
    knife.append(buttons([["$-10$", () => change(-10n)], ["$-1$", () => change(-1n)], ["$+1$", () => change(1n)], ["$+10$", () => change(10n)], ["$+100$", () => change(100n)], ["Cut off this piece", () => go(size)]]));
    box.prepend(choice(m.LOAVES.map((l) => [l, `$${m.frac(l)}$`]), first, (l) => ((first = l), begin())), buttons([["Largest piece", () => rest[0] && go(m.least(rest))], ["Begin again", begin]]), says);
    box.append(list, now, knife);
    begin();
  },

  coins(box) {
    let shop = m.SHOPS[0], sum, best;
    const says = line(), art = picture(box, "0 0 460 460", "A clock with one hour for each remainder"), act = el("<div></div>");
    const at = (i, r) => [230 + r * Math.sin((2 * Math.PI * i) / shop[0]), 230 - r * Math.cos((2 * Math.PI * i) / shop[0])];
    const draw = () => {
      art.replaceChildren();
      const w = m.table(...shop), [hx, hy] = at(sum % shop[0], 88);
      S("line", { x1: 230, y1: 230, x2: hx, y2: hy, class: "coins__hand" }, art);
      best.forEach((v, i) => {
        const [x, y] = at(i, 172), [u, t] = at(i, 112);
        S("circle", { cx: x, cy: y, r: 42, class: `coins__hour${v === w[i] ? " is-best" : ""}${i === sum % shop[0] ? " is-here" : ""}` }, art);
        text({ x, y: y + 12, class: "coins__sum" }, v === null ? "?" : v, art);
        text({ x: u, y: t + 8, class: "coins__name" }, i, art);
      });
      say(says, m.coinsSay(shop, sum, best));
    };
    const pay = (c) => { if (sum + c > 400) return; sum += c; const i = sum % shop[0]; if (best[i] === null || sum < best[i]) best[i] = sum; draw(); };
    const begin = () => {
      sum = 0;
      best = Array(shop[0]).fill(null);
      best[0] = 0;
      act.replaceChildren(buttons([...shop.slice(1).map((c) => [`Pay $${c}$`, () => pay(c)]), ["Back to $0$", () => ((sum = 0), draw())]]));
      draw();
    };
    box.prepend(choice(m.SHOPS.map((s) => [s, `$${s.join(", ")}$`]), shop, (s) => ((shop = s), begin())), act, says);
    begin();
  },
};
