// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, press, group } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
const side = () => el('<div class="side"></div>');
const any = (n) => Math.floor(Math.random() * n);
const names = "ABCDEFGH";
/** Wheels one under another. The number that a wheel shows stands at the mark on the right. */
const wheels = (box, m, label) => {
  const svg = picture(box, `0 0 260 ${m.length * 118 + 6}`, label);
  S("path", { d: `M112 10V${m.length * 118 - 4}`, class: "shaft" }, svg);
  const parts = m.map((n, i) => {
    const cy = 62 + 118 * i, g = group(svg);
    S("circle", { cx: 112, cy, r: 52, class: "wheel" }, g);
    const text = Array.from({ length: n }, (_, k) => {
      const t = S("text", { class: "digit" }, g);
      t.textContent = k;
      return t;
    });
    S("path", { d: `M172 ${cy}l16 -9v18z`, class: "pointer" }, svg);
    const now = S("text", { x: 222, y: cy + 11, class: "shown" }, svg);
    return { cy, text, now };
  });
  return (a, turned = []) => parts.forEach(({ cy, text, now }, i) => {
    text.forEach((t, k) => {
      const w = (2 * Math.PI * (k - a[i])) / m[i];
      t.setAttribute("x", 112 + 34 * Math.cos(w));
      t.setAttribute("y", cy + 34 * Math.sin(w) + 7);
      t.setAttribute("class", k === a[i] ? "digit digit--on" : "digit");
    });
    now.textContent = a[i];
    now.setAttribute("class", turned[i] ? "shown shown--new" : "shown");
  });
};

export const pieces = {
  wheels(box) {
    const m = X.three, rule = [[1], [0, 0], [0, 0, 0, 0]];
    let from = [0, 0, 0], a = from, n = 0, back = false;
    const show = wheels(box, m, "Three wheels, one under another"), right = side(), says = line(), seen = el('<p class="seen"></p>'), lamps = el('<div class="rule"></div>');
    const draw = (turned) => {
      show(a, turned);
      say(says, X.wayWords(n, back));
      const w = [from];
      for (let i = 1; i <= n; i++) w.push(X.press(m, rule, w[i - 1]));
      seen.textContent = w.map((x) => x.join("")).join(" ");
    };
    const again = () => {
      from = a;
      n = 0;
      back = false;
    };
    const texts = [["always"], ["0", "1"], ["00", "01", "10", "11"]], heads = ["Wheel 1 turns", "Wheel 2 turns if above stands", "Wheel 3 turns if above stand"];
    rule.forEach((r, i) => {
      const row = el(`<div><span>${heads[i]}</span></div>`);
      r.forEach((_, k) => {
        const b = el(`<button type="button" aria-pressed="${!!r[k]}">${texts[i][k]}</button>`);
        b.addEventListener("click", () => {
          r[k] = 1 - r[k];
          b.setAttribute("aria-pressed", !!r[k]);
          again();
          draw();
        });
        row.append(b);
      });
      lamps.append(row);
    });
    const step = () => {
      if (back) again();
      const b = X.press(m, rule, a), t = b.map((x, i) => x !== a[i]);
      a = b;
      n++;
      back = a.join() === from.join();
      draw(t);
    };
    right.append(lamps, buttons([["Press the button", step], ["Go on until it is back", () => {
      do step();
      while (!back);
    }]]), says, seen);
    box.append(right);
    draw();
  },

  plan(box) {
    let left, goal, can, done, n;
    const svg = picture(box, "0 0 620 420", "Two plans for eight teams"), says = line();
    svg.removeAttribute("role");
    const y = (i) => 34 + 50 * i;
    const tree = (x0, dir, list, act) => {
      const g = group(svg), over = group(svg);
      list.forEach((t, i) => (S("text", { x: x0, y: y(i) + 7, class: "team" }, g).textContent = names[t]));
      for (const [half, x] of [[1, 62], [2, 122], [4, 182]]) for (let from = 0; from < 8; from += 2 * half) {
        const a = y(from + (half - 1) / 2), b = y(from + half + (half - 1) / 2), px = x0 + dir * x, qx = x0 + dir * (x === 62 ? 16 : x - 60);
        S("path", { d: `M${qx} ${a}H${px}V${b}H${qx}`, class: "branch" }, g);
        if (act) {
          const k = group(over);
          S("circle", { cx: px, cy: (a + b) / 2, r: 21, class: "far" }, k);
          S("circle", { cx: px, cy: (a + b) / 2, r: 12, class: "node" }, k);
          press(k, `Exchange lines ${from + 1} to ${from + half} with lines ${from + half + 1} to ${from + 2 * half}`, () => act(from, half));
        }
      }
    };
    const draw = () => {
      svg.replaceChildren();
      tree(26, 1, left, (from, half) => {
        if (done) return;
        left = X.flip(left, from, half);
        n++;
        if (left.join() === goal.join()) {
          done = true;
          say(says, `Now they are the same, after $${n}$ ${n === 1 ? "exchange" : "exchanges"}. The two plans were never really different.`);
        } else say(says, "Not yet the same.");
        draw();
        [...svg.querySelectorAll("[role=button]")].find((b) => b.getAttribute("aria-label") === `Exchange lines ${from + 1} to ${from + half} with lines ${from + half + 1} to ${from + 2 * half}`)?.focus();
      });
      tree(594, -1, goal);
    };
    const load = () => {
      left = [0, 1, 2, 3, 4, 5, 6, 7];
      do {
        goal = [...left];
        for (const [half, k] of [[4, 1], [2, 2], [1, 4]]) for (let i = 0; i < k; i++) if (any(2)) goal = X.flip(goal, 2 * half * i, half);
        can = any(5) < 3;
        if (!can) {
          if (any(2)) {
            const i = 2 * any(2), j = 4 + 2 * any(2);
            for (const k of [0, 1]) [goal[i + k], goal[j + k]] = [goal[j + k], goal[i + k]];
          } else {
            const i = any(8), j = (i + 2 + any(5)) % 8;
            [goal[i], goal[j]] = [goal[j], goal[i]];
          }
          can = X.samePlan(left, goal);
        }
      } while (goal.join() === left.join());
      done = false;
      n = 0;
      say(says, "Make the left plan look like the right one.");
      draw();
    };
    const no = () => {
      if (done) return;
      if (can) return say(says, "It is possible. Look at who meets whom in the first round, and then in the second.");
      done = true;
      const mate = (l, t) => l[l.indexOf(t) ^ 1], t = left.find((x) => mate(left, x) !== mate(goal, x));
      say(says, t === undefined ? "Right. The matches of the first round are the same, but in the second round other winners meet." : `Right. On the left ${names[t]} first meets ${names[mate(left, t)]}, and on the right ${names[mate(goal, t)]}. No exchange changes that.`);
    };
    box.append(says, buttons([["It is impossible", no], ["Two new plans", load]]));
    load();
  },

  rounds(box) {
    let k, list;
    const says = line(), grid = el('<div class="moves"></div>');
    const draw = () => {
      grid.replaceChildren(...list.map((x) => {
        const t = X.turns(x), d = el('<div class="move" role="img"></div>');
        d.setAttribute("aria-label", t.some(Boolean) ? `turns wheel ${t.flatMap((v, i) => (v ? [i + 1] : [])).join(", ")}` : "turns no wheel");
        d.append(...t.map((v) => el(`<span class="${v ? "on" : ""}"></span>`)));
        return d;
      }));
      say(says, X.roundWords(k, list));
    };
    const load = () => {
      k = 0;
      list = Array.from({ length: 16 }, () => X.chance(X.four, any));
      draw();
    };
    const next = () => {
      if (list.length === 1) return;
      list = Array.from({ length: list.length / 2 }, (_, i) => X.remainder(X.four, list[2 * i], list[2 * i + 1]));
      k++;
      draw();
    };
    box.append(grid, says, buttons([["Next round", next], ["Sixteen new moves", load]]));
    load();
  },

  lock(box) {
    let a, n;
    const show = wheels(box, X.lock, "A lock with two wheels"), right = side(), says = line();
    const draw = (t) => {
      show(a, t);
      say(says, X.lockWords(a, n));
    };
    const go = (move) => () => {
      const b = X.press(X.lock, move, a), t = b.map((x, i) => x !== a[i]);
      a = b;
      n++;
      draw(t);
    };
    const load = (s) => {
      a = s;
      n = 0;
      draw();
    };
    right.append(says, buttons([["$A$", go(X.A)], ["$B$", go(X.B)], ["$A$ backwards", go(X.undo(X.lock, X.A))], ["$B$ backwards", go(X.undo(X.lock, X.B))]]), buttons([["Close it at $(3, 4)$", () => load([3, 4])], ["Close it somewhere", () => load([any(4), 1 + any(4)])]]));
    box.append(right);
    load([2, 3]);
  },

  books(box) {
    let g = [0, 1, 2, 3];
    const show = wheels(box, X.four, "The four wheels of the shelf"), right = side(), shelf = el('<div class="shelf"></div>'), says = line();
    const draw = (turned) => {
      show(X.digits(g), turned);
      const at = [];
      g.forEach((p, i) => (at[p] = i));
      shelf.replaceChildren(...at.map((i) => el(`<span class="b${i}">${names[i]}</span>`)));
    };
    const go = (h) => () => {
      const old = X.digits(g);
      g = X.mul(h, g);
      const now = X.digits(g);
      draw(now.map((x, i) => x !== old[i]));
      say(says, X.bookWords(old, now));
    };
    const mix = () => {
      g = X.fromDigits(X.setting(X.four, any(24)));
      draw();
      say(says, "Now exchange two neighbours.");
    };
    right.append(shelf, says, buttons([["Places $1, 2$", go(X.swaps[0])], ["Places $2, 3$", go(X.swaps[1])], ["Places $3, 4$", go(X.swaps[2])]]), buttons([["Mix", mix], ["Begin again", () => {
      g = [0, 1, 2, 3];
      draw();
      say(says, "All wheels show $0$.");
    }]]));
    box.append(right);
    draw();
    say(says, "All wheels show $0$. Exchange two neighbours.");
  },

  nested(box) {
    let n = 1;
    const says = line(), list = el('<p class="rings"></p>'), shelf = el('<div class="shelf"></div>');
    const draw = () => {
      const c = X.chosen([0, 1, 2], n), g = X.play(c), at = [];
      g.forEach((p, i) => (at[p] = i));
      shelf.replaceChildren(...at.map((i, p) => el(`<span class="b${i}">${names[i]}</span>`)));
      list.innerHTML = `${n ? "Chosen: " : "The ring itself: "}${c.slice(0, 8).map((x) => `<span>${inline(X.ringText(x))}</span>`).join(" ")}${c.length > 8 ? ` <span>and ${c.length - 8} more</span>` : ""}`;
      say(says, X.nestedWords(n, 4 ** n));
    };
    box.append(choice([0, 1, 2, 3, 4, 5, 6].map((k) => [k, `$${k}$`]), n, (k) => ((n = k), draw())), list, says, shelf);
    draw();
  },

  forget(box) {
    let s = 0, p = [0, 0], keys = "";
    const svg = picture(box, "0 0 620 250", "The machine, and the wheel and the switch"), says = line(), past = el('<p class="seen"></p>');
    const boxed = (x, y, w, title) => {
      S("rect", { x, y, width: w, height: 84, rx: 14, class: "part" }, svg);
      S("text", { x: x + 18, y: y + 50, class: "title" }, svg).textContent = title;
      return S("text", { x: x + w - 20, y: y + 53, class: "state" }, svg);
    };
    const whole = boxed(20, 83, 240, "Machine"), wheel = boxed(340, 20, 260, "Wheel"), sw = boxed(340, 146, 260, "Switch");
    S("path", { d: "M470 104V146M462 134l8 12l8 -12", class: "down" }, svg);
    const draw = () => {
      whole.textContent = s ? "odd" : "even";
      wheel.textContent = p[0];
      sw.textContent = p[1];
      past.textContent = keys ? `${keys.length > 24 ? "The last 24 presses" : "Pressed"}: ${keys.slice(-24).split("").join(" ")}` : "Nothing has been pressed yet.";
      say(says, X.forgetWords(s, p));
    };
    const go = (key) => () => {
      s = X.machine(s, key);
      p = X.partsOf(p, key);
      keys += key;
      draw();
    };
    box.append(buttons([["$t$", go("t")], ["$r$", go("r")]]), past, says);
    draw();
  },
};
