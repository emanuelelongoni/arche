// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, grip, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "small mid") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);
const any = (n) => Math.floor(Math.random() * n);
const sector = (r, R, a, b) => {
  const at = (q, t) => `${q * Math.sin(t)} ${-q * Math.cos(t)}`;
  return `M${at(r, a)}L${at(R, a)}A${R} ${R} 0 0 1 ${at(R, b)}L${at(r, b)}A${r} ${r} 0 0 0 ${at(r, a)}Z`;
};

export const pieces = {
  dice(box) {
    const w = [1, 1, 1, 1, 1, 1], says = line(), svg = picture(box, "0 0 640 400", "The chances of the totals, and of the results on a clock with six hours");
    const keys = el('<div class="faces"></div>');
    const draw = () => {
      svg.replaceChildren();
      const { total, hour } = X.dice(w), row = (list, first, x0, dx, y, cls) =>
        list.forEach((c, i) => {
          S("rect", { x: x0 + i * dx + 4, y: y - 660 * c, width: dx - 8, height: Math.max(1, 660 * c), class: cls }, svg);
          word(svg, [x0 + i * dx + dx / 2, y + 22], first + i, "tag");
        });
      word(svg, [4, 22], "the total", "small");
      row(total, 2, 56, 52, 165, "bar");
      word(svg, [4, 222], "six taken away", "small");
      row(hour, 1, 56, 95, 365, "bar bar--on");
      const all = w.reduce((a, b) => a + b), most = Math.max(...total), at = total.map((c, i) => (c > most - 1e-9 ? i + 2 : 0)).filter(Boolean);
      say(says, `The second die shows $${w.map((x, i) => (x ? i + 1 : 0)).filter(Boolean).join(", ")}$${new Set(w.filter(Boolean)).size > 1 ? ", not all equally likely" : ""}. ${at.length === 1 ? "Most frequent total" : "Most frequent totals"}: $${at.join(", ")}$. Below, each result has the chance $\\frac16$.`);
      [...keys.children].forEach((b, i) => {
        b.innerHTML = `${i + 1}<small>${w[i]} of ${all}</small>`;
        b.setAttribute("aria-label", `The second die shows ${i + 1} in ${w[i]} of ${all} cases. Press for more.`);
      });
    };
    for (let i = 0; i < 6; i++) {
      const b = el('<button type="button"></button>');
      b.addEventListener("click", () => {
        w[i] = (w[i] + 1) % 6;
        if (!w.some(Boolean)) w[i] = 1;
        draw();
      });
      keys.append(b);
    }
    box.append(says, caption("The second die. Press a face to give it more weight, up to five, and then none:"), keys, buttons([["Honest again", () => (w.fill(1), draw())], ["Always five", () => (w.fill(0), (w[4] = 1), draw())]]));
    draw();
  },

  circles(box) {
    let p = 7, c = 1;
    const met = new Map(), svg = picture(box, "0 0 420 420", "The points with whole coordinates modulo a prime"), says = line(), list = el('<p class="quiet"></p>'), place = el("<div></div>");
    const draw = () => {
      svg.replaceChildren();
      const u = 400 / p, on = new Set(X.circle(p, c).map(String));
      for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) S("circle", { cx: 10 + u * (x + 0.5), cy: 410 - u * (y + 0.5), r: on.has(`${x},${y}`) ? u * 0.36 : u * 0.12, class: on.has(`${x},${y}`) ? "lit" : "dim" }, svg);
      met.set(c, on.size);
      say(says, `Modulo $${p}$ there are $${on.size}$ points with $x^2 + y^2 = ${c}$.`);
      say(list, `Counted so far: ${[...met].sort(([a], [b]) => a - b).map(([k, n]) => `$${n}$ for $c = ${k}$`).join(", ")}.`);
    };
    const dial = () => place.replaceChildren(slider("$c$", 0, p - 1, 1, c, (v) => ((c = v), draw())));
    box.append(says, choice([3, 5, 7, 11, 13].map((q) => [q, `$p = ${q}$`]), p, (v) => ((p = v), (c = 1), met.clear(), dial(), draw())), place, list);
    dial();
    draw();
  },

  shuffle(box) {
    let n = 3, late = false, count = {}, done = 0;
    const svg = picture(box, "0 0 640 250", "How often each order has come"), says = line();
    const draw = (text) => {
      svg.replaceChildren();
      const all = X.orders(n), W = 620 / all.length, most = Math.max(1, ...Object.values(count));
      all.forEach((o, i) => {
        const h = (185 * (count[o] ?? 0)) / most;
        S("rect", { x: 10 + i * W + W * 0.1, y: 210 - h, width: W * 0.8, height: Math.max(1, h), class: "bar bar--on" }, svg);
        if (n === 3) word(svg, [10 + (i + 0.5) * W, 238], [...o].map((x) => "ABC"[x]).join(""), "tag");
        if (n === 3 && count[o]) word(svg, [10 + (i + 0.5) * W, 204 - h], count[o]);
      });
      if (n === 4) word(svg, [320, 238], "the 24 orders of A, B, C, D");
      say(says, text);
    };
    const add = (r) => {
      const o = X.run(r).join("");
      count[o] = (count[o] ?? 0) + 1;
      done++;
      return o;
    };
    const fresh = () => ((count = {}), (done = 0));
    const letters = (o) => [...o].map((x) => "ABCD"[x]).join("");
    const some = (k) => {
      let o, r;
      for (let i = 0; i < k; i++) o = add((r = Array.from({ length: n }, (_, j) => (late ? j + any(n - j) : any(n)))));
      const v = Object.values(count);
      draw(k === 1 ? `The places chosen were $${r.map((x) => x + 1).join(", ")}$, and the order is ${letters(o)}.` : `After $${done}$ runs the most frequent order has come $${Math.max(...v)}$ times and the rarest $${v.length < X.orders(n).length ? 0 : Math.min(...v)}$ times.`);
    };
    const every = () => {
      fresh();
      X.runs(n, late).forEach(add);
      const v = Object.values(count), [a, b] = [Math.min(...v), Math.max(...v)];
      draw(`Each of the $${done}$ possible runs once: ${a === b ? `every order comes $${a === 1 ? "1$ time" : `${a}$ times`}.` : `some orders come $${a}$ times and some $${b}$ times.`}`);
    };
    const begin = () => (fresh(), draw("The cards lie in the order of the alphabet."));
    box.append(says, buttons([["One run", () => some(1)], ["A thousand runs", () => some(1000)], ["Every possible run once", every]]), caption("The place $i$ chooses among"), choice([[false, "all places"], [true, "the places from $i$ on"]], late, (v) => ((late = v), begin())), choice([[3, "Three cards"], [4, "Four cards"]], n, (v) => ((n = v), begin())));
    begin();
  },

  discs(box) {
    let inner = [1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0], t = 0, met = new Map();
    const svg = used(box, "0 0 640 400", "Two rings with twelve fields"), under = group(svg, { transform: "translate(200 200)" }), turned = group(under), bars = group(svg), says = line();
    X.OUTER.forEach((c, i) => S("path", { d: sector(132, 188, (Math.PI * i) / 6, (Math.PI * (i + 1)) / 6), class: c ? "field dark" : "field" }, under));
    const marks = group(under);
    const fields = inner.map((_, i) => {
      const g = S("path", { d: sector(62, 124, (Math.PI * i) / 6, (Math.PI * (i + 1)) / 6) }, turned);
      press(g, `Inner field ${i + 1}`, () => ((inner[i] = 1 - inner[i]), (met = new Map()), draw()));
      return g;
    });
    const draw = () => {
      turned.setAttribute("transform", `rotate(${30 * t})`);
      fields.forEach((g, i) => (g.setAttribute("class", `press field${inner[i] ? " dark" : ""}`), g.setAttribute("aria-pressed", !!inner[i])));
      met.set(t, X.matches(inner, t));
      marks.replaceChildren();
      X.OUTER.forEach((c, i) => {
        if (c !== inner[X.mod(i - t, 12)]) return;
        const a = (Math.PI * (i + 0.5)) / 6;
        S("circle", { cx: 128 * Math.sin(a), cy: -128 * Math.cos(a), r: 11, class: "match" }, marks);
      });
      bars.replaceChildren();
      word(bars, [520, 62], "matches", "small mid");
      for (let k = 0; k < 12; k++) {
        const y = 78 + 25 * k, m = met.get(k);
        word(bars, [432, y + 16], `${k}`, k === t ? "tag tag--now" : "small mid");
        if (m !== undefined) S("rect", { x: 452, y: y + 2, width: 13 * m, height: 17, class: k === t ? "bar bar--on" : "bar" }, bars);
        if (m !== undefined) word(bars, [452 + 13 * m + 16, y + 16], m);
      }
      say(says, `Turned by $${t}$: $${met.get(t)}$ matches. ${met.size < 12 ? `Positions seen: $${met.size}$ of $12$.` : `The best of all positions has $${Math.max(...met.values())}$.`}`);
    };
    box.append(says, buttons([["Turn by one field", () => ((t = (t + 1) % 12), draw())], ["Paint all inner fields light", () => (inner.fill(0), (met = new Map()), draw())], ["Paint at random", () => ((inner = inner.map(() => any(2))), (met = new Map()), draw())]]), caption("Press an inner field to change its colour."));
    draw();
  },

  third(box) {
    const lists = { first: [1, 2, 3, 4, 5, 6, 7, 8, 9], pairs: [1, 2, 4, 5, 10, 20, 25, 50, 100], any: [] };
    let list = lists.first, t = 1, best = 0;
    const svg = picture(box, "0 0 640 420", "A clock with 101 hours, the middle third marked, and the numbers of the list"), says = line(), top = el('<p class="quiet"></p>'), place = el("<div></div>");
    const at = (h, r) => [320 + r * Math.sin((2 * Math.PI * h) / X.P), 210 - r * Math.cos((2 * Math.PI * h) / X.P)];
    const draw = () => {
      svg.replaceChildren();
      const [a, b] = [at(X.K + 0.5, 150), at(2 * X.K + 1.5, 150)];
      S("circle", { cx: 320, cy: 210, r: 150, class: "ring" }, svg);
      S("path", { d: `M${a}A150 150 0 0 1 ${b}`, class: "middle" }, svg);
      word(svg, [320, 80], "0");
      list.forEach((x, i) => {
        const h = X.mod(x * t, X.P), [cx, cy] = at(h, 150), on = X.inMiddle(h);
        S("circle", { cx, cy, r: 8, class: on ? "lit" : "spot" }, svg);
        word(svg, at(h, i % 2 ? 200 : 176).map((v, j) => v + 6 * j), x, on ? "tag tag--now" : "tag");
      });
      const keep = X.kept(list, t);
      best = Math.max(best, keep.length);
      say(says, `Multiplied by $${t}$: $${keep.length}$ of the $9$ numbers lie in the middle${keep.length ? `, $${[...keep].sort((x, y) => x - y).join(", ")}$, and among these there is no sum` : ""}.`);
      say(top, `Most so far: $${best}$.`);
    };
    const dial = () => place.replaceChildren(slider("$t$", 1, X.P - 1, 1, t, (v) => ((t = v), draw())));
    const take = (l) => ((list = l), (t = 1), (best = 0), dial(), draw());
    const random = () => {
      const s = new Set();
      while (s.size < 9) s.add(1 + any(100));
      take([...s].sort((a, b) => a - b));
    };
    box.append(says, place, top, buttons([["$1$ to $9$", () => take(lists.first)], ["The divisors of $100$", () => take(lists.pairs)], ["Nine numbers at random", random]]));
    dial();
    draw();
  },

  key(box) {
    let n = 2, coins, key, moved;
    const says = line(), board = el('<div class="board"></div>');
    const draw = () => {
      const s = X.reads(coins);
      board.className = `board board--${n}`;
      const has = [...board.children].findIndex((b) => b === b.getRootNode().activeElement);
      board.replaceChildren(...coins.map((c, i) => {
        const b = el(`<button type="button" class="${c ? "head" : "tail"}${i === key ? " here" : ""}" aria-label="Square ${i}, ${c ? "head" : "tail"}${i === key ? ", here is the key" : ""}"><b>${c ? "head" : "tail"}</b><span>${i}${i === key ? " key" : ""}</span></button>`);
        b.addEventListener("click", () => {
          if (moved !== null && moved !== i) return say(says, `You have turned over the coin on $${moved}$. Press it again to take the move back.`);
          coins[i] = 1 - coins[i];
          moved = moved === null ? i : null;
          draw();
        });
        return b;
      }));
      if (has >= 0) board.children[has].focus();
      say(says, moved === null ? `The key is on the square $${key}$. As the board lies now, your friend would point to $${s}$. Turn over one coin.` : s === key ? `Your friend points to $${s}$. That is the key.` : `Your friend points to $${s}$, and the key is on $${key}$. Take the move back and try another coin.`);
    };
    const begin = () => {
      moved = null;
      coins = Array.from({ length: n }, () => any(2));
      key = any(n);
      draw();
    };
    box.append(says, board, choice([[2, "Two squares"], [4, "Four"], [16, "Sixteen"]], n, (v) => ((n = v), begin())), buttons([["Another board", begin]]));
    begin();
  },

  broken(box) {
    let x = 44, asked = Array(100).fill(0), right = 0, wrong = 0;
    const svg = picture(box, "0 0 640 150", "The hundred hours, and how often the calculator was asked for each"), says = line(), tally = el('<p class="quiet"></p>');
    const ask = (h) => (asked[h]++, X.says(h));
    const draw = (text) => {
      svg.replaceChildren();
      const most = Math.max(4, ...asked);
      asked.forEach((k, i) => S("rect", { x: 20 + 6 * i, y: 118 - (100 * k) / most, width: 5, height: Math.max(1.5, (100 * k) / most), class: i === x ? "bar bar--now" : "bar bar--on" }, svg));
      for (let i = 0; i < 100; i += 20) word(svg, [22 + 6 * i, 143], i);
      say(says, text);
      say(tally, right + wrong ? `Round a corner so far: $${right}$ right and $${wrong}$ wrong. The picture shows for which hours the calculator was asked.` : "The picture shows for which hours the calculator was asked.");
    };
    const round = () => {
      const r = any(100), a = ask((x + r) % 100), b = ask(r), v = X.mod(a - b, 100);
      v === X.f(x) ? right++ : wrong++;
      return { r, a, b, v };
    };
    const fresh = () => ((asked = Array(100).fill(0)), (right = wrong = 0));
    box.append(says, buttons([
      ["Ask directly", () => { const v = ask(x); draw(`The calculator says $f(${x}) = ${v}$. The true value is $${X.f(x)}$.`); }],
      ["Ask round a corner", () => { const { r, a, b, v } = round(); draw(`$r = ${r}$: the calculator says $f(${(x + r) % 100}) = ${a}$ and $f(${r}) = ${b}$, and the difference is $${v}$. The true value of $f(${x})$ is $${X.f(x)}$.`); }],
      ["A hundred times round a corner", () => { for (let i = 0; i < 100; i++) round(); draw(`The true value of $f(${x})$ is $${X.f(x)}$, and most of the differences are ${right > wrong ? "right" : "wrong"}.`); }],
    ]), slider("$x$", 0, 99, 1, x, (v) => ((x = v), fresh(), draw(`You want to know $f(${x})$.`))), tally);
    draw("You want to know $f(44)$.");
  },

  chords(box) {
    let rule = "ends", at = [0.42, 0.3];
    const N = 6000, svg = used(box, "0 0 640 440", "Chords of a circle, and a smaller circle that can be moved"), under = group(svg), says = line(), R = 200, r = 0.36;
    let lines;
    const small = S("circle", { r: r * R, class: "small-ring" }, svg);
    const g = grip(svg, {
      cls: "", step: 20, label: () => "The small circle", at: () => [320 + R * at[0], 220 - R * at[1]],
      to: ([x, y]) => {
        const v = [(x - 320) / R, (220 - y) / R], l = Math.hypot(...v), m = 0.98 - r;
        at = l > m ? v.map((c) => (c * m) / l) : v;
        draw();
      },
    });
    const all = () => {
      lines = Array.from({ length: N }, (_, i) => X.chord(rule, i));
      under.replaceChildren();
      for (const [t, p] of lines.slice(0, 260)) {
        const h = Math.sqrt(1 - p * p), [c, s] = [Math.cos(t), Math.sin(t)];
        S("line", { x1: 320 + R * (p * c - h * s), y1: 220 - R * (p * s + h * c), x2: 320 + R * (p * c + h * s), y2: 220 - R * (p * s - h * c), class: "chord" }, under);
      }
      S("circle", { cx: 320, cy: 220, r: R, class: "ring" }, under);
    };
    const draw = () => {
      g.draw();
      small.setAttribute("cx", 320 + R * at[0]);
      small.setAttribute("cy", 220 - R * at[1]);
      const pct = (x) => `$${Math.round(100 * x)}\\%$`, a = X.seen(lines, 0, 0, 1), b = X.seen(lines, ...at, r);
      say(says, `In the large circle ${pct(a.share)} of the chords are long. Of the lines that cross the small one, ${pct(b.share)} are long for it.`);
    };
    box.append(says, choice([["ends", "Two ends"], ["distance", "Direction and distance"], ["middle", "Middle"]], rule, (v) => ((rule = v), all(), draw())), caption("Calculated from $6000$ chords, of which $260$ are drawn. A chord is long for a circle if it is longer than the side of its triangle with equal sides."));
    all();
    draw();
  },

  width(box) {
    let kind = "three", a = 0.4, h = 0.3;
    const svg = picture(box, "0 0 640 400", "A figure on a floor of boards"), says = line(), U = 180, met = {};
    const draw = () => {
      svg.replaceChildren();
      for (let k = -1; k <= 1; k++) S("line", { x1: 0, x2: 640, y1: 200 - U * k, y2: 200 - U * k, class: "crack" }, svg);
      const pts = X.figure(kind), at = ([x, z]) => [320 + U * (x * Math.cos(a) - z * Math.sin(a)), 200 - U * (h + x * Math.sin(a) + z * Math.cos(a))], n = X.crossings(pts, a, h);
      S("polygon", { points: pts.map((p) => at(p).map((v) => v.toFixed(1)).join()).join(" "), class: "wire" }, svg);
      const y = pts.map((p) => 200 - at(p)[1]);
      pts.forEach((p, i) => {
        const j = (i + 1) % pts.length;
        if (Math.floor(y[i] / U) !== Math.floor(y[j] / U)) S("circle", { cx: at(p)[0], cy: at(p)[1], r: 9, class: "match" }, svg);
      });
      (met[kind] ??= new Set()).add(n);
      say(says, `It crosses the cracks $${n}$ times. Numbers met with this figure so far: $${[...met[kind]].sort().join(", ")}$.`);
    };
    box.append(says, slider("Turn", 0, 6.28, 0.02, a, (v) => ((a = v), draw())), slider("Shift", -0.5, 0.5, 0.01, h, (v) => ((h = v), draw())), choice([["ring", "Ring"], ["three", "Three arcs"], ["square", "Square of the same length"]], kind, (v) => ((kind = v), draw())));
    draw();
  },
};
