import { inline, el, S, picture, line, buttons, choice, press } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const text = (at, words, parent) => (S("text", at, parent).textContent = words);

function strip(box, debts) {
  let a = m.start(), past = [];
  const says = line(), art = picture(box, "0 0 1000 380", "A strip with nine places and the pennies on them"), x = (n) => 56 + 111 * n;
  const spots = a.map((_, n) => {
    const heap = S("g", { class: "pennies__heap" }, art), foot = S("g", { class: "pennies__foot" }, art);
    S("rect", { x: x(n) - 52, y: 4, width: 104, height: 280, rx: 6, class: "pennies__far" }, heap);
    const coins = S("g", {}, heap);
    S("rect", { x: x(n) - 52, y: 292, width: 104, height: 84, rx: 6, class: "pennies__spot" }, foot);
    text({ x: x(n), y: 346, class: "pennies__name" }, n, foot);
    press(heap, `Split a penny on place ${n}`, () => go(n, 1));
    press(foot, `Merge two pennies on place ${n}`, () => go(n, -1));
    return { heap, foot, coins };
  });
  const go = (n, way) => {
    if (!m.may(a, n, way, debts)) return;
    past.push(a);
    a = m.move(a, n, way);
    draw();
  };
  const draw = () => {
    spots.forEach(({ heap, foot, coins }, n) => {
      coins.replaceChildren();
      const k = Math.abs(a[n]);
      for (let i = 0; i < Math.min(k, 5); i++) S("circle", { cx: x(n), cy: 254 - 46 * i, r: 28, class: a[n] < 0 ? "pennies__owed" : "pennies__coin" }, coins);
      if (k > 5) text({ x: x(n), y: 264, class: "pennies__name pennies__name--on" }, k, coins);
      heap.classList.toggle("is-ready", m.may(a, n, 1, debts));
      foot.classList.toggle("is-ready", m.may(a, n, -1, debts));
    });
    say(says, m.stripSays(a, past.length));
  };
  box.prepend(buttons([["One move back", () => past.length && ((a = past.pop()), draw())], ["Begin again", () => ((a = m.start()), (past = []), draw())]]), says);
  box.append(el('<p class="quiet">Above: press to split. Below, on the number: press to merge. What is possible has a frame.</p>'));
  draw();
}

export const pieces = {
  pennies(box) {
    strip(box, false);
  },

  debts(box) {
    strip(box, true);
  },

  bars(box) {
    let bars = [], across = true;
    const all = [];
    const says = line(), art = picture(box, "0 0 600 600", "A board of ten by ten fields, coloured along the diagonals"), W = 60;
    for (let x = 0; x < m.SIDE; x++)
      for (let y = 0; y < m.SIDE; y++) {
        const f = S("rect", { x: x * W + 1, y: y * W + 1, width: W - 2, height: W - 2, class: `bars__field bars__field--${(x + y) % 4}` }, art);
        all.push([`${x},${y}`, f]);
        press(f, `Column ${x + 1}, row ${y + 1}`, () => {
          const bar = [x, y, across];
          if (!m.fits(bars, bar)) return say(says, `${m.barsSay(bars)} Here a bar does not fit.`);
          bars.push(bar);
          draw();
        });
      }
    const top = S("g", {}, art);
    const draw = () => {
      top.replaceChildren();
      bars.forEach((bar, i) => {
        const [x, y, a] = bar, r = S("rect", { x: x * W + 7, y: y * W + 7, width: (a ? 4 : 1) * W - 14, height: (a ? 1 : 4) * W - 14, rx: 10, class: "bars__bar" }, top);
        press(r, `Take away the bar at column ${x + 1}, row ${y + 1}`, () => (bars.splice(i, 1), draw()));
      });
      const under = new Set(bars.flatMap(m.fields).map(String));
      for (const [at, f] of all) under.has(at) ? (f.setAttribute("aria-disabled", true), f.setAttribute("tabindex", -1)) : (f.removeAttribute("aria-disabled"), f.setAttribute("tabindex", 0));
      say(says, m.barsSay(bars));
    };
    box.prepend(choice([[true, "Across"], [false, "Upright"]], across, (v) => (across = v)), buttons([["Clear the board", () => ((bars = []), draw())]]), says);
    draw();
  },

  net(box) {
    let net = m.NETS[0], c;
    const says = line(), art = picture(box, "0 0 400 400", "Points joined by lines");
    const begin = (n) => {
      net = n;
      c = n.at.map(() => null);
      art.replaceChildren();
      const lines = n.lines.map(([a, b]) => S("line", { x1: n.at[a][0], y1: n.at[a][1], x2: n.at[b][0], y2: n.at[b][1], class: "net__line" }, art));
      const dots = n.at.map(([cx, cy], i) => {
        const d = S("circle", { cx, cy, r: 21, class: "net__dot" }, art);
        press(d, `Point ${i + 1}`, () => ((c[i] = c[i] === null ? 0 : c[i] === 2 ? null : c[i] + 1), draw()));
        return d;
      });
      const draw = () => {
        const bad = new Set(m.clashes(n, c));
        lines.forEach((l, i) => l.classList.toggle("is-bad", bad.has(n.lines[i])));
        dots.forEach((d, i) => d.setAttribute("class", `net__dot press${c[i] === null ? "" : ` net__dot--${c[i]}`}`));
        say(says, m.netSays(n, c));
      };
      draw();
    };
    box.prepend(choice(m.NETS.map((n) => [n, n.name]), net, begin), says);
    begin(net);
  },

  coins(box) {
    let p = [0, 1, 0, 1], first = p, four = false;
    const says = line(), purse = el('<div class="coins__purse" aria-hidden="true"></div>');
    const rules = () => (four ? m.RULES : m.RULES.slice(0, 3));
    const put = (i) => p.reduce((s, n) => s + n) < 16 && ((p = p.map((n, k) => n + (k === i))), (first = p), draw());
    const add = buttons(["cent", "nickel", "dime", "quarter"].map((name, i) => [`+ ${name}`, () => put(i)]));
    const swap = buttons(m.RULES.map((r) => [r.name, () => m.can(p, r) && ((p = m.change(p, r)), draw())]));
    const draw = () => {
      purse.replaceChildren(...p.flatMap((n, i) => Array.from({ length: n }, () => el(`<span class="coins__coin coins__coin--${i}">${m.WORTH[i]}</span>`))));
      [...swap.children].forEach((b, i) => {
        b.style.visibility = i === 3 && !four ? "hidden" : "";
        b.classList.toggle("coins__off", !m.can(p, m.RULES[i]));
        b.setAttribute("aria-disabled", !m.can(p, m.RULES[i]));
      });
      say(says, m.purseSays(p, rules()));
    };
    box.append(
      add,
      buttons([["Empty the purse", () => ((p = [0, 0, 0, 0]), (first = p), draw())], ["Undo the exchanges", () => ((p = first), draw())]]),
      choice([[false, "Three rules"], [true, "Four rules"]], four, (v) => ((four = v), draw())),
      says, swap, purse,
    );
    draw();
  },

  pegs(box) {
    let pegs, past, from = null;
    const says = line(), art = picture(box, "0 0 490 490", "The board with thirty-three holes"), at = ([i, j]) => [245 + 70 * i, 245 - 70 * j];
    const dots = m.HOLES.map((h) => {
      const [cx, cy] = at(h), g = S("g", {}, art);
      S("circle", { cx, cy, r: 33, class: "pegs__hole" }, g);
      const d = S("circle", { cx, cy, r: 23, class: "pegs__peg" }, g);
      press(g, `Hole ${h[0]}, ${h[1]}`, () => {
        if (pegs.has(String(h))) from = h;
        else if (from && m.jumps(pegs, from).includes(h)) {
          past.push(new Set(pegs));
          pegs.delete(String(from)), pegs.delete(String(m.over(from, h))), pegs.add(String(h));
          from = h;
        }
        draw();
      });
      return { h, g, d };
    });
    const draw = () => {
      const goals = from ? m.jumps(pegs, from) : [];
      for (const { h, g, d } of dots) {
        d.style.display = pegs.has(String(h)) ? "" : "none";
        g.classList.toggle("is-from", h === from && pegs.has(String(h)));
        g.classList.toggle("is-goal", goals.includes(h));
      }
      say(says, m.pegsSay(pegs));
    };
    const begin = () => ((pegs = new Set(m.HOLES.map(String))), pegs.delete("0,0"), (past = []), (from = null), draw());
    box.prepend(buttons([["One jump back", () => past.length && ((pegs = past.pop()), (from = null), draw())], ["Begin again", begin]]), says);
    begin();
  },
};
