import { inline, el, S, picture, line, buttons, choice, slider, num } from "../draw.js";
import * as m from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const label = (text) => el(`<p class="quiet">${inline(text)}</p>`);
const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;

export const pieces = {
  bricks(box) {
    const all = m.primesUpTo(47), on = new Set([5, 11]), says = line(), grid = el('<div class="wall" aria-hidden="true"></div>');
    const row = buttons(all.map((p) => [`$${p}$`, () => (on.has(p) ? on.delete(p) : on.add(p), draw())]));
    const cells = Array.from({ length: 100 }, (_, i) => el(`<span>${i + 1}</span>`));
    grid.append(...cells);
    const draw = () => {
      [...row.children].forEach((b, i) => b.setAttribute("aria-pressed", on.has(all[i])));
      let c = 0;
      cells.forEach((x, i) => {
        const yes = m.built(i + 1, on);
        c += yes;
        x.classList.toggle("is-built", yes);
      });
      say(says, `${many(on.size, "prime", "primes")}. You reach ${many(c, "number", "numbers")} of $100$.`);
    };
    box.append(label("Choose primes"), row, says, grid);
    draw();
  },

  bill(box) {
    let n = 30, p = 2;
    const says = line(), art = picture(box, "0 0 1000 190", "The bill of n factorial, divided among the primes");
    const draw = () => {
      art.replaceChildren();
      const total = m.lnFactorial(n);
      let x = 0;
      for (const q of m.primesUpTo(n)) {
        const w = (1000 * m.inFactorial(n, q) * Math.log(q)) / total;
        S("rect", { x, y: 20, width: w, height: 120, class: q === p ? "bill__one" : "bill__part" }, art);
        if (w > 46) S("text", { x: x + w / 2, y: 178, class: "bill__name" }, art).textContent = q;
        x += w;
      }
      const e = m.inFactorial(n, p), pays = e * Math.log(p);
      say(says, `$\\ln ${n}! = ${num(total, 1)}$, that is $${num(total / n, 2)}$ per number. ` + (e ? `The $${p}$ occurs $${e}$ ${e === 1 ? "time" : "times"} and pays $${num(pays, 1)}$, or $${num((100 * pays) / total, 1)}$ percent.` : `The $${p}$ does not occur yet.`));
    };
    const pick = choice([2, 3, 5, 7, 11, 53, 101].map((q) => [q, `$${q}$`]), p, (q) => ((p = q), draw()));
    box.append(slider("$n$", 2, 300, 1, n, (v) => ((n = v), draw())), label("How much does this prime pay?"), pick, says);
    draw();
  },

  stripes(box) {
    let n = 15;
    const says = line(), art = picture(box, "0 0 1000 210", "The primes up to 2n, and which of them divide the middle number");
    const draw = () => {
      art.replaceChildren();
      const at = (t) => 10 + (980 * t) / (2 * n), ps = m.primesUpTo(2 * n), yes = ps.filter((p) => m.inMiddle(n, p));
      const w = Math.min(14, Math.max(3, 600 / n));
      for (const p of ps) S("rect", { x: at(p) - w / 2, y: 16, width: w, height: 130, class: m.inMiddle(n, p) ? "stripes__in" : "stripes__out" }, art);
      for (const [t, name] of [[2 * n, "2n"], [n, "n"], [(2 * n) / 3, "2n/3"], [n / 2, "n/2"]]) {
        S("line", { x1: at(t), x2: at(t), y1: 8, y2: 158, class: "stripes__mark" }, art);
        S("text", { x: at(t), y: 196, class: "stripes__name", "text-anchor": t === 2 * n ? "end" : "middle" }, art).textContent = name;
      }
      const last = ps.filter((p) => p > n).length;
      say(says, `$n = ${n}$. Of the $${ps.length}$ primes up to $${2 * n}$, $${yes.length}$ divide $\\binom{${2 * n}}{${n}}$. Among them ${last === 1 ? "is the one" : `are all $${last}$`} above $${n}$.`);
    };
    box.append(slider("$n$", 3, 200, 1, n, (v) => ((n = v), draw())), says);
    draw();
  },

  carry(box) {
    let a = 11, b = 6, plain = true;
    const says = line(), sheet = el('<div class="sheet" aria-hidden="true"></div>');
    const row = (v, cls, on = true) => {
      const d = el(`<div class="${cls}"></div>`), t = v.toString(2);
      for (let i = 9; i >= 0; i--) d.append(el(`<span>${on && i < t.length ? t[t.length - 1 - i] : "&nbsp;"}</span>`));
      return d;
    };
    const draw = () => {
      const r = plain ? m.times(a, b) : a * b;
      sheet.replaceChildren(row(a, "sheet__top"), row(b, "sheet__top sheet__line"));
      for (let i = 0; i < 5; i++) sheet.append(row(a << i, "sheet__copy", Boolean((b >> i) & 1)));
      sheet.append(row(r, "sheet__end"));
      say(says, plain ? `$${a} \\circ ${b} = ${r}$. With carrying it would be $${a * b}$.` : `$${a} \\cdot ${b} = ${r}$. Without carrying it would be $${m.times(a, b)}$.`);
    };
    box.append(
      slider("First number", 1, 31, 1, a, (v) => ((a = v), draw())),
      slider("Second number", 1, 31, 1, b, (v) => ((b = v), draw())),
      choice([[true, "Without carrying"], [false, "With carrying"]], plain, (v) => ((plain = v), draw())),
      says, sheet,
    );
    draw();
  },

  worlds(box) {
    let plain = false;
    const rows = 8, own = m.plainPrimes(rows + 1), says = line(), list = el('<div class="lengths"></div>');
    const parts = Array.from({ length: rows }, (_, i) => {
      const n = i + 1, r = el(`<div><span>${2 ** n}</span></div>`), art = picture(r, "0 0 1024 40", `The numbers of length ${n}`), count = el("<b></b>");
      r.append(count);
      list.append(r);
      return { n, art, count };
    });
    const draw = () => {
      for (const { n, art, count } of parts) {
        art.replaceChildren();
        const w = 1024 / 2 ** n;
        S("rect", { x: 0, y: 0, width: 1024, height: 40, class: "lengths__all" }, art);
        let c = 0;
        for (let x = 0; x < 2 ** n; x++) {
          const v = 2 ** n + x;
          if (!(plain ? own.has(v) : m.isPrime(v))) continue;
          c++;
          S("rect", { x: x * w, y: 0, width: w * (n > 6 ? 1 : 0.94), height: 40, class: "lengths__prime" }, art);
        }
        count.textContent = c;
      }
      say(says, plain ? "Without carrying. In the last row every $8.5$th number is a prime, and the length is $8$." : "With carrying, the usual primes. In the last row every $6$th number is a prime.");
    };
    box.append(choice([[false, "With carrying"], [true, "Without carrying"]], plain, (v) => ((plain = v), draw())), says, label("The first number of each row, the row, and how many primes it has"), list);
    draw();
  },

  cycles(box) {
    const n = 10, seen = Array(n + 1).fill(0), says = line();
    let done = 0, now = [3, 8, 5, 6, 7, 9, 1, 4, 0, 2];
    const wrap = el('<div class="rounds"></div>');
    const ring = picture(wrap, "0 0 400 400", "Ten places on a ring, and the way from each place to the card that lies in it");
    const bars = picture(wrap, "0 0 500 400", "How many cycles of each length a shuffle has on average");
    const count = (a) => (done++, m.cycles(a).forEach((c) => seen[c.length]++));
    const draw = () => {
      ring.replaceChildren();
      bars.replaceChildren();
      const at = (i) => [200 + 160 * Math.sin((2 * Math.PI * i) / n), 200 - 160 * Math.cos((2 * Math.PI * i) / n)];
      const cs = m.cycles(now);
      cs.forEach((c, k) => {
        if (c.length > 1) S("polygon", { points: c.map((i) => at(i).join()).join(" "), class: `rounds__way rounds__way--${k % 4}` }, ring);
        for (const i of c) {
          const [x, y] = at(i);
          S("circle", { cx: x, cy: y, r: 25, class: `rounds__card rounds__card--${k % 4}` }, ring);
          S("text", { x, y: y + 8, class: "rounds__name" }, ring).textContent = i + 1;
        }
      });
      for (let k = 1; k <= n; k++) {
        const x = 10 + (k - 1) * 48, h = done ? Math.min(330, (240 * seen[k]) / done) : 0;
        S("rect", { x, y: 350 - h, width: 36, height: h, class: "rounds__bar" }, bars);
        S("line", { x1: x - 4, x2: x + 40, y1: 350 - 240 / k, y2: 350 - 240 / k, class: "rounds__law" }, bars);
        S("text", { x: x + 18, y: 384, class: "rounds__name rounds__name--k" }, bars).textContent = k;
      }
      const lengths = cs.map((c) => c.length).sort((a, b) => b - a);
      say(says, `This shuffle has cycles of ${lengths.length === 1 ? "the length" : "the lengths"} $${lengths.join(", ")}$. After ${many(done, "shuffle", "shuffles")} there are $${num(seen.reduce((s, x) => s + x, 0) / done, 2)}$ cycles on average.`);
    };
    const go = (k) => {
      for (let i = 0; i < k; i++) count((now = m.shuffle(n)));
      draw();
    };
    count(now);
    box.append(buttons([["Shuffle", () => go(1)], ["A thousand times", () => go(1000)]]), says, label("Bars: how many cycles of each length a shuffle had on average. Lines: $1, \\frac12, \\frac13, \\dots$"), wrap);
    draw();
  },

  table(box) {
    let N = 10, mark = 12;
    const says = line(), wrap = el('<div class="square"></div>'), art = picture(wrap, "0 0 600 600", "The multiplication table. A number is dark where it stands for the first time.");
    const draw = () => {
      art.replaceChildren();
      const w = 600 / N, seen = new Set();
      let where = 0;
      for (let a = 1; a <= N; a++)
        for (let b = 1; b <= N; b++) {
          const v = a * b, first = !seen.has(v);
          seen.add(v);
          where += v === mark;
          S("rect", { x: (b - 1) * w, y: (a - 1) * w, width: w * 0.94, height: w * 0.94, class: `square__field${first ? " square__field--first" : ""}${v === mark ? " square__field--mark" : ""}` }, art);
          if (N <= 12) S("text", { x: (b - 0.53) * w, y: (a - 0.38) * w, class: `square__name${first && v !== mark ? " square__name--first" : ""}` }, art).textContent = v;
        }
      say(says, `$${seen.size}$ different numbers in $${N * N}$ fields, $${num((100 * seen.size) / (N * N), 1)}$ percent. The $${mark}$ stands there ${many(where, "time", "times")}.`);
    };
    const pick = choice([12, 24, 36, 60, 120].map((v) => [v, `$${v}$`]), mark, (v) => ((mark = v), draw()));
    box.append(el("<div></div>"));
    box.lastChild.append(slider("Rows and columns", 2, 40, 1, N, (v) => ((N = v), draw())), label("Where is this number?"), pick, says);
    box.append(wrap);
    draw();
  },

  drift(box) {
    let N = 10;
    const says = line(), art = picture(box, "0 0 1000 380", "Shares of numbers by how many prime factors they have"), known = {};
    const draw = () => {
      art.replaceChildren();
      const { all, fields } = (known[N] ??= m.hills(N)), top = 14, mean = (h) => h.reduce((s, x, k) => s + x * k, 0);
      for (let k = 0; k <= top; k++) {
        const x = 12 + k * 65;
        for (const [h, dx, cls] of [[all, 0, "drift__all"], [fields, 27, "drift__table"]]) S("rect", { x: x + dx, y: 320 - 900 * h[k], width: 25, height: 900 * h[k], class: cls }, art);
        S("text", { x: x + 26, y: 362, class: "drift__name" }, art).textContent = k;
      }
      say(says, `Up to $${N * N}$ a number has on average $${num(mean(all), 2)}$ prime factors, with repetition. In the fields of the table with $${N}$ rows it is $${num(mean(fields), 2)}$.`);
    };
    box.append(choice([10, 30, 100, 300, 1000].map((v) => [v, `$${v}$ rows`]), N, (v) => ((N = v), draw())), says, el('<p class="drift__key"><i></i> All numbers <i></i> The fields of the table. Under the bars: how many prime factors.</p>'));
    draw();
  },
};
