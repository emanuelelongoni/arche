// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group, focused, glide } from "../draw.js";
import * as X from "./math.js";

const say = (node, text) => (node.innerHTML = inline(text));
const any = (n) => Math.floor(Math.random() * n);
const TAU = 2 * Math.PI;
let serial = 0;
/** A window of the picture through which something without an end is seen. */
const pane = (svg, x, y, w, h) => {
  const id = `screws-${++serial}`;
  S("rect", { x, y, width: w, height: h }, S("clipPath", { id }, svg));
  return group(svg, { "clip-path": `url(#${id})` });
};
/** We stand a little beside place 0, so that in a column at rest no ball hides behind another. */
const angle = (k, m) => (TAU * k) / m + 0.22;
/** Balls on a column with m places: `at` lists [place, height], a step is `step` high. Balls behind are smaller and paler. */
const ball = (g, { cx, base, r, step, m, turn = 0, up = 0 }, [k, h], cls, size = 11) => {
  const t = angle(k + turn, m), z = Math.cos(t);
  return S("circle", { cx: cx + r * Math.sin(t), cy: base - (h + up) * step + (z - 1) * r * 0.1, r: size * (0.8 + 0.2 * z), class: `${cls}${z < -0.2 ? " back" : ""}` }, g);
};
const order = (m, turn) => X.range(m).sort((i, j) => Math.cos(angle(i + turn, m)) - Math.cos(angle(j + turn, m)));
const post = (g, cx, w, h) => S("rect", { x: cx - w / 2, y: -10, width: w, height: h + 20, class: "post" }, g);

export const pieces = {
  column(box) {
    const m = 6, W = 420, H = 380, cx = 210, view = { cx, base: 300, r: 118, step: 120, m };
    let which = 0, t = 0, l = 0, run = 0;
    const svg = picture(box, `0 0 ${W} ${H}`, "A column with balls over six places"), g = pane(svg, 0, 0, W, H), says = line();
    const draw = (turn = t) => {
      const a = X.hidden[which];
      g.replaceChildren();
      const some = (cls, tt, up, behind) => {
        for (const k of order(m, tt)) {
          if (Math.cos(angle(k + tt, m)) < -0.01 !== behind) continue;
          for (const n of X.range(7)) ball(g, { ...view, turn: tt, up }, [k, (X.mod(k * a, m) / m) + n - 2], `${cls}${cls === "now" && k === 0 ? " first" : ""}`, cls === "was" ? 15 : 10);
        }
      };
      some("was", 0, 0, true);
      some("now", turn, l / 12, true);
      post(g, cx, 150, H);
      some("was", 0, 0, false);
      some("now", turn, l / 12, false);
    };
    const tell = () => say(says, X.columnWords(X.hidden[which], t, l));
    const lift = slider("Lift", -12, 12, 1, 0, (v) => {
      l = v;
      draw();
      tell();
    });
    const turner = el('<button type="button">Turn by one place</button>');
    const label = () => (turner.textContent = t ? "Turn back" : "Turn by one place");
    turner.addEventListener("click", async () => {
      const from = t, mine = ++run;
      t = 1 - t;
      label();
      tell();
      await glide(600, (u) => mine === run && draw(from + u * (t - from)));
    });
    const row = el('<div class="buttons"></div>');
    row.append(turner);
    box.prepend(choice(X.hidden.map((_, i) => [i, "ABCDEF"[i]]), 0, (v) => {
      which = v;
      run++;
      t = l = 0;
      lift.querySelector("input").value = 0;
      label();
      draw();
      tell();
    }));
    box.append(row, lift, says);
    draw();
    tell();
  },

  motions(box) {
    let m = 6, a = 1, k = 0, times = 0, run = 0;
    const W = 580, H = 360, cx = 170, step = 110, base = 300;
    const svg = picture(box, `0 0 ${W} ${H}`, "A column, and beside it the heights of its balls"), g = pane(svg, 0, 0, W, H), says = line();
    const above = picture(box, "0 0 240 240", "The places from above"), both = el('<div class="both"></div>');
    both.append(svg, above);
    const cols = el('<div class="buttons cols"></div>'), keys = el('<div class="buttons keys"></div>');
    /** `past` whole steps have been left below: the picture follows the orange ball. */
    const draw = (turn = 0, up = 0, past = 0) => {
      g.replaceChildren();
      const size = m > 6 ? 9 : 11, some = (behind) => {
        for (const i of order(m, turn)) {
          if (Math.cos(angle(i + turn, m)) < -0.01 !== behind) continue;
          for (const n of X.range(14)) ball(g, { cx, base, r: 105, step, m, turn, up }, [i, X.mod(i * a, m) / m + n - 11], `now${i === 0 && n === 11 ? " first" : ""}`, size);
        }
      };
      some(true);
      post(g, cx, 130, H);
      some(false);
      ball(g, { cx, base, r: 105, step, m, turn, up }, [0, 0], "trace", size + 3); // also seen when the orange ball is hidden
      for (const n of X.range(5)) S("line", { x1: 330, x2: 540, y1: base - (n - 1) * step, y2: base - (n - 1) * step, class: "rung" }, g);
      for (const n of X.range(3)) S("text", { x: 562, y: base - n * step + 5, class: "name" }, g).textContent = n + past;
      const x = X.range(m).map((i) => 350 + (i * 170) / (m - 1 || 1));
      for (const h of X.heights(m, a, 5)) X.range(m).filter((i) => X.mod(i * a, m) === h % m).forEach((_, j) => S("circle", { cx: x[j], cy: base - (h / m - 1) * step, r: size * 0.75, class: "now" }, g));
    };
    const ring = () => {
      above.replaceChildren();
      const on = X.higher(m, a), at = (i, r = 84) => [120 + r * Math.sin((TAU * i) / m), 120 + r * Math.cos((TAU * i) / m)];
      for (const i of X.range(m)) {
        const [x1, y1] = at(i), [x2, y2] = at(i + on), [x, y] = at(i, 107);
        S("line", { x1, y1, x2, y2, class: "climb" }, above);
        S("text", { x, y: y + 6, class: "name" }, above).textContent = i;
      }
      for (const i of X.range(m)) S("circle", { cx: at(i)[0], cy: at(i)[1], r: 9, class: `now${i ? "" : " first"}` }, above);
    };
    const tell = () => {
      say(says, times ? `${X.motionWords(m, a, k)} Done ${times} ${times === 1 ? "time" : "times"}. The orange ball is at the height $${X.frac(times * X.motion(m, a, k).lift, m)}$.` : "Press a motion, and press it again.");
    };
    const go = async (i) => {
      const mine = ++run;
      times = i === k ? times + 1 : 1;
      k = i;
      const { lift } = X.motion(m, a, k), t0 = (times - 1) * k, h0 = ((times - 1) * lift) / m, past = (h) => (h < 2.6 ? 0 : Math.ceil(h - 2.6)), show = (turn, h) => draw(turn, h - past(h), past(h));
      tell();
      await glide(700, (u) => mine === run && show(t0 + u * k, h0 + (u * lift) / m));
    };
    const load = (nm, na) => {
      run++;
      const had = focused(box)?.dataset?.col;
      m = nm;
      a = na;
      k = times = 0;
      cols.replaceChildren(el("<span>Column</span>"), ...X.range(m).map((i) => {
        const b = el(`<button type="button" data-col="${i}" aria-pressed="${i === a}">${i}</button>`);
        b.addEventListener("click", () => load(m, i));
        return b;
      }));
      keys.replaceChildren(el("<span>Places on</span>"), ...X.range(m).map((i) => {
        const b = el(`<button type="button">${i}</button>`);
        b.addEventListener("click", () => go(i));
        return b;
      }));
      if (had) cols.querySelector(`[data-col="${a}"]`)?.focus({ preventScroll: true });
      draw();
      ring();
      tell();
    };
    box.prepend(choice([3, 4, 5, 6, 7, 8].map((n) => [n, `${n} places`]), 6, (n) => load(n, Math.min(a, n - 1))), cols, both);
    box.append(keys, says);
    load(6, 1);
  },

  digits(box) {
    let s = X.range(10);
    const row = el('<div class="digits"></div>'), says = line(), table = el('<div class="table" role="img"></div>');
    const keys = X.range(10).map((d) => {
      const b = el('<button type="button"></button>');
      b.addEventListener("click", () => {
        s[d] = X.next(s[d], d);
        draw();
      });
      return b;
    });
    row.append(...keys);
    const draw = () => {
      keys.forEach((b, d) => {
        b.innerHTML = inline(`$${s[d]}$`);
        b.setAttribute("aria-label", `Place ${d}: ${s[d]} has been chosen`);
        b.className = s[d] === d ? "" : "other";
      });
      const sorted = [...s].sort((x, y) => x - y), at = (x) => X.mod(x, 10);
      table.innerHTML = `<b></b>${sorted.map((x) => `<b>${inline(`$${x}$`)}</b>`).join("")}${sorted.map((x) => `<b>${inline(`$${x}$`)}</b>${sorted.map((y) => `<i class="${X.carry(s, at(x), at(y)) ? "dark" : ""}"></i>`).join("")}`).join("")}`;
      table.setAttribute("aria-label", `${X.carries(s)} of 100 squares are dark`);
      say(says, X.digitWords(s));
    };
    box.append(row, says, table, buttons([["The usual digits", () => {
      s = X.range(10);
      draw();
    }]]));
    draw();
  },

  adding(box) {
    const c = [1, 2], W = 600, H = 330, says = line(), svg = picture(box, `0 0 ${W} ${H}`, "Two columns, and the column of the sums of their heights"), g = pane(svg, 0, 0, W, H);
    const draw = () => {
      g.replaceChildren();
      [...c, X.mod(c[0] + c[1], 6)].forEach((a, i) => {
        const cx = 100 + i * 200;
        for (const behind of [true, false]) {
          for (const k of order(6, 0)) if (Math.cos(angle(k, 6)) < -0.01 === behind) for (const n of X.range(6)) ball(g, { cx, base: 280, r: 62, step: 90, m: 6 }, [k, X.mod(k * a, 6) / 6 + n - 1], `now${i === 2 ? " third" : ""}`, 9);
          if (behind) post(g, cx, 78, H);
        }
      });
      ["+", "="].forEach((x, i) => (S("text", { x: 200 + i * 200, y: 180, class: "sign" }, g).textContent = x));
      say(says, X.addWords(...c));
    };
    const pick = (i, name) => {
      const row = choice(X.range(6).map((a) => [a, `${a}`]), c[i], (v) => {
        c[i] = v;
        draw();
      });
      const all = el(`<div class="named"><span>${name}</span></div>`);
      all.append(row);
      return all;
    };
    const first = pick(0, "First"), second = pick(1, "Second");
    box.prepend(first, second);
    box.append(says);
    draw();
  },

  vote(box) {
    const n = 24, half = window.innerWidth < 760 ? 6 : 12, W = 32 + half * 49, H = (n / half) * 165, x = (i) => 40 + (i % half) * 49, y = (h, i = 0) => 65 + 165 * Math.floor(i / half) - h * 42;
    let t = Array(n).fill(0), voted = false;
    const svg = picture(box, `0 0 ${W} ${H}`, "The chosen balls of a flat column with 24 places, laid out in rows"), says = line(), result = line();
    svg.setAttribute("role", "group");
    for (const i of X.range(n / half).map((k) => k * half)) for (const h of [-1, 0, 1]) S("line", { x1: 15, x2: W - 15, y1: y(h, i), y2: y(h, i), class: h ? "rung" : "rung main" }, svg);
    const spots = X.range(n).map((i) => {
      S("text", { x: x(i), y: y(-1, i) + 34, class: "name" }, svg).textContent = i;
      return [-1, 0, 1].map((h) => {
        const g = group(svg, { class: "spot" });
        S("rect", { x: x(i) - 24, y: y(h, i) - 20, width: 48, height: 40, fill: "transparent" }, g);
        S("circle", { cx: x(i), cy: y(h, i), r: 12 }, g);
        press(g, `Place ${i}, height ${h}`, () => {
          t[i] = h;
          voted = false;
          draw();
        });
        return [h, g];
      });
    });
    const draw = () => {
      spots.forEach((l, i) => l.forEach(([h, g]) => {
        g.classList.toggle("on", t[i] === h);
        g.setAttribute("aria-pressed", t[i] === h);
      }));
      say(says, X.shareWords(t, 0));
      if (!voted) say(result, "The places have not voted yet.");
    };
    box.append(says, result, buttons([["Let the places vote", () => {
      const r = X.vote(t, 0).map((v) => v[0]);
      const words = X.voteWords(t, 0);
      if (r.every((h) => Math.abs(h) <= 1)) t = r;
      voted = true;
      draw();
      say(result, words + (t === r ? "" : " Some of its heights lie outside the picture. The dots and the number above still show the old choice, and it stays in use."));
    }], ["Spoil three flat places", () => {
      const flat = X.range(n).filter((i) => !t[i]);
      if (flat.length < 3) return say(result, "Fewer than three places are still flat. Press “Flat again” first.");
      for (let i = 0; i < 3; i++) t[flat.splice(any(flat.length), 1)[0]] = [-1, 1][any(2)];
      voted = false;
      draw();
    }], ["Flat again", () => {
      t = Array(n).fill(0);
      voted = false;
      draw();
    }]]));
    t[2] = 1;
    draw();
  },

  ribbon(box) {
    const W = 640, H = 170, step = 160, mid = 85, on = new Set(), found = new Set();
    const svg = picture(box, `0 0 ${W} ${H}`, "A ribbon"), g = pane(svg, 0, 0, W, H), says = line(), row = el('<div class="flips"></div>');
    const names = { long: "Reflection in the long line", glide: "Glide by half a step", upright: "Upright mirror at $0$", turn: "Half turn about $0$", beside: "Half turn about $\\frac14$" };
    const toes = [[62, -19, 5], [64, -29, 3.6], [62.5, -37, 3.2], [59, -44, 2.8], [54, -50, 2.5]].map(([x, y, r]) => `M${x - r} ${y}a${r} ${r} 0 1 0 ${2 * r} 0a${r} ${r} 0 1 0 ${-2 * r} 0`).join("");
    const mark = `M9 -31C9 -41 21 -42 28 -39C37 -36 45 -51 53 -42C60 -34 60 -17 52 -14C44 -12 38 -23 28 -22C19 -21 9 -22 9 -31Z${toes}`;
    const draw = () => {
      g.replaceChildren();
      S("line", { x1: 0, x2: W, y1: mid, y2: mid, class: "rung" }, g);
      const all = X.closure([...on]);
      for (const [e, d, p] of all) for (const n of X.range(7)) S("path", { d: mark, transform: `translate(${(n - 1 + p / 4) * step} ${mid}) scale(${e} ${d})`, class: d === 1 ? "mark" : "mark low" }, g);
      [["0", 0], ["¼", 0.25]].forEach(([t, x]) => {
        S("line", { x1: (1 + x) * step, x2: (1 + x) * step, y1: mid - 7, y2: mid + 7, class: "rung main" }, g);
        S("text", { x: (1 + x) * step, y: mid + 27, class: "name small" }, g).textContent = t;
      });
      if (on.size) found.add(X.kind([...on]).n);
      say(says, on.size ? X.ribbonWords([...on], found) : `Only shifts by a whole step bring this ribbon to itself. That is one kind.`);
      svg.setAttribute("aria-label", `A ribbon ${X.kinds[X.kind([...on]).n]}`);
    };
    for (const n in names) {
      const b = el(`<button type="button" class="flip" aria-pressed="false">${inline(names[n])}</button>`);
      b.addEventListener("click", () => {
        on.has(n) ? on.delete(n) : on.add(n);
        b.setAttribute("aria-pressed", on.has(n));
        draw();
      });
      row.append(b);
    }
    found.add(0);
    box.prepend(row);
    box.append(says);
    draw();
  },

  halving(box) {
    let which = 0, b = 5;
    const says = line(), days = el('<div class="days"></div>');
    const draw = () => {
      const [, gift] = X.lists[which], g = X.game(b, gift, X.DAYS);
      days.innerHTML = `<span>Day</span><span>Gift</span><span>You have</span>${X.range(X.DAYS + 1).map((k) => `<small>${k || "start"}</small><small>${k ? gift(k) : ""}</small><b class="${k < g.length ? "" : k === g.length ? "lost" : "none"}">${k < g.length ? inline(`$${g[k]}$`) : k === g.length ? "odd" : ""}</b>`).join("")}`;
      amount.innerHTML = inline(`$${b}$`);
      say(says, X.gameWords(b, X.lists[which]));
    };
    const amount = el('<output aria-label="First number"></output>'), row = el('<div class="buttons begin"></div>');
    const by = (d, text) => {
      const n = el(`<button type="button">${text}</button>`);
      n.addEventListener("click", () => {
        b = Math.max(-9999, Math.min(9999, b + d));
        draw();
      });
      return n;
    };
    row.append(el("<span>Begin with</span>"), by(-100, "−100"), by(-10, "−10"), by(-1, "−1"), amount, by(1, "+1"), by(10, "+10"), by(100, "+100"));
    box.append(choice(X.lists.map((l, i) => [i, l[0]]), 0, (v) => {
      which = v;
      draw();
    }), row, says, days);
    draw();
  },
};
