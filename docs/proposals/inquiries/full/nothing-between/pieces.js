// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider } from "../draw.js";
import * as X from "./math.js";

const names = (all) => Object.entries(all).map(([k, v]) => [k, v.name]);
/** A number as one writes it: short, and with a power of ten if it is very large or small. */
const show = (x, d = 3) => {
  if (x === 0) return "0";
  const a = Math.abs(x);
  if (a >= 1e6 || a < 1e-4) {
    const e = Math.floor(Math.log10(a)), m = (x / 10 ** e).toFixed(d - 1);
    return `${m} \\cdot 10^{${e}}`;
  }
  return a >= 1000 ? String(Math.round(x)) : String(+x.toPrecision(d));
};
const spaced = (s) => s.replace(/\B(?=(\d{3})+(?!\d))/g, "\\,");
/** A whole number in full, or its first digits. */
const long = (v) => {
  const s = String(v < 0n ? -v : v), sign = v < 0n ? "-" : "";
  return sign + (s.length <= 13 ? spaced(s) : `${s[0]}.${s.slice(1, 3)}\\ldots \\cdot 10^{${s.length - 1}}`);
};
const text = (svg, x, y, t, anchor = "middle", c = "mark") => (S("text", { x, y, class: c, "text-anchor": anchor }, svg).textContent = t);

export const pieces = {
  rulers(box) {
    let id = "inch", seen, best;
    const svg = picture(box, "0 0 520 300", "Two rulers side by side near the present mark, and the gap enlarged");
    const side = el("<div></div>"), says = line(), list = el('<ul class="misses"></ul>');
    const draw = () => {
      const u = X.units[id], at = seen.q * u.alpha, sx = (v) => 260 + (v - at) * 150;
      svg.replaceChildren();
      S("rect", { x: 0, y: 20, width: 520, height: 70, class: "rule" }, svg);
      S("rect", { x: 0, y: 90, width: 520, height: 70, class: "rule rule--two" }, svg);
      for (let p = Math.ceil(at - 1.75); p <= at + 1.75; p++) {
        S("line", { x1: sx(p), x2: sx(p), y1: 54, y2: 90, class: p === seen.p ? "tick tick--now" : "tick" }, svg);
        if (p >= 0) text(svg, sx(p), 46, p);
      }
      for (let q = Math.ceil((at - 1.75) / u.alpha); q * u.alpha <= at + 1.75; q++) {
        S("line", { x1: sx(q * u.alpha), x2: sx(q * u.alpha), y1: 90, y2: 126, class: q === seen.q ? "tick tick--you" : "tick" }, svg);
        if (q >= 0) text(svg, sx(q * u.alpha), 149, q, "middle", q === seen.q ? "mark mark--you" : "mark");
      }
      const g = seen.gap;
      if (seen.q) {
        const w = g ? 170 : 0, l = 260 - (w / 2) * Math.sign(g || 1), r = 260 + (w / 2) * Math.sign(g || 1);
        S("line", { x1: 30, x2: 490, y1: 235, y2: 235, class: "axis" }, svg);
        if (g) S("line", { x1: l, x2: r, y1: 235, y2: 235, class: "gap" }, svg);
        S("line", { x1: l, x2: l, y1: 200, y2: 235, class: "tick tick--now" }, svg);
        S("line", { x1: r, x2: r, y1: 235, y2: 270, class: "tick tick--you" }, svg);
        text(svg, 260, 294, g ? `enlarged ${Math.max(1, Math.round(170 / 150 / Math.abs(g)))} times` : "they meet", "middle", "mark mark--quiet");
      }
      const where = u.of ? +at.toFixed(5) : at.toFixed(5);
      says.innerHTML = inline(!seen.q ? "The two zeros lie together." : g ? `Mark $${seen.q}$ stands at $${where}$ cm. The gap to $${seen.p}$ is $${show(Math.abs(g))}$.` : `Mark $${seen.q}$ stands exactly at $${seen.p}$ cm.`);
      list.replaceChildren(...best.slice(-7).map((m) => el(`<li>${inline(`Mark $${m.q}$, near $${m.p}$: gap $${m.gap ? show(Math.abs(m.gap)) : 0}$`)}</li>`)));
    };
    const keep = (m) => {
      seen = m;
      if (!best.length || Math.abs(m.gap) < Math.abs(best.at(-1).gap) - 1e-12) best.push(m);
      draw();
    };
    const reset = () => {
      seen = { q: 0, p: 0, gap: 0 };
      best = [];
      draw();
    };
    const next = () => keep(X.mark(X.units[id], seen.q + 1));
    const jump = () => {
      const last = best.at(-1), m = last ? X.nearer(X.units[id], Math.max(seen.q, last.q), last.gap) : X.mark(X.units[id], 1);
      if (m) keep(m);
      else says.textContent = last.gap ? "No nearer miss among the next 200 000 marks." : "Two marks have met. Nothing is nearer than that.";
    };
    side.append(choice(names(X.units), id, (k) => ((id = k), reset())), buttons([["Next mark", next], ["Next nearer miss", jump], ["Begin again", reset]]), says, el('<p class="quiet">The nearest misses so far:</p>'), list);
    box.append(side, el("<figcaption>Above the centimetres, in the middle the second ruler, and below the gap, enlarged.</figcaption>"));
    reset();
  },

  shrink(box) {
    const word = { 3: "triangle", 4: "square", 5: "pentagon", 6: "hexagon", 7: "heptagon", 8: "octagon", 12: "twelve-sided figure" };
    let n = 5, all;
    const svg = picture(box, "-260 -260 520 520", "A regular figure on squared paper, and the figures made from it");
    const side = el("<div></div>"), says = line();
    const length = (P) => Math.hypot(P[0][0] - P[1][0], P[0][1] - P[1][1]);
    const draw = () => {
      svg.replaceChildren();
      const big = Math.max(...all.map((P) => Math.hypot(...P[0]))), k = 235 / big;
      const lines = [];
      for (let i = -Math.ceil(260 / k); i <= 260 / k; i++) lines.push(`M${(i * k).toFixed(1)} -260V260M-260 ${(i * k).toFixed(1)}H260`);
      S("path", { d: lines.join(""), class: "paper" }, svg);
      const pts = (P) => P.map((p) => p.map((v) => (v * k).toFixed(1)).join()).join(" ");
      if (all.length > 1) {
        const P = all.at(-2), Q = all.at(-1);
        P.forEach((b, i) => S("polyline", { points: pts([P.at(i - 1), Q[i], P[(i + 1) % n]]), class: "helper" }, svg));
      }
      all.forEach((P, i) => S("polygon", { points: pts(P), class: i === all.length - 1 ? "figure figure--now" : "figure" }, svg));
      for (const p of all.at(-1)) S("circle", { cx: p[0] * k, cy: p[1] * k, r: 6, class: "now" }, svg);
      const s = length(all.at(-1)), steps = all.length - 1, c = 2 * Math.cos((2 * Math.PI) / n) - 1;
      const size = `The side is now $${s < 1e-9 ? 0 : +s.toFixed(3)}$ squares long.`;
      let t = `A regular ${word[n]} with sides of $10$ squares. Suppose that all its corners were crossings.`;
      if (steps && n === 6) t = "All fourth points fall on the centre. No smaller hexagon comes out.";
      else if (steps && n === 4) t = `The new points are the old corners, each one on the other side. ${size}`;
      else if (steps && n === 3) t = `The triangle becomes twice as large at each step. ${size}`;
      else if (steps) t = `Each step multiplies the size by $${Math.abs(c).toFixed(3)}$. ${size}${s < 1 ? " Two different crossings are never as near as that. So the corners were not all crossings." : ""}`;
      says.innerHTML = inline(t);
      go.disabled = steps > 5 || (n === 6 && steps > 0);
    };
    const reset = () => {
      all = [X.polygon(n, 5 / Math.sin(Math.PI / n))];
      draw();
    };
    const row = buttons([["Complete the parallelograms", () => (all.push(X.inner(all.at(-1))), draw())], ["Begin again", reset]]), go = row.firstChild;
    side.append(choice([3, 4, 5, 6, 7, 8, 12].map((k) => [k, `${k} corners`]), n, (k) => ((n = k), reset())), row, says);
    box.append(side);
    reset();
  },

  tails(box) {
    let id = "B", n = 1;
    const svg = picture(box, "0 0 520 300", "The rest after each step, multiplied by the denominator"), side = el("<div></div>"), says = line();
    const draw = () => {
      const s = X.sums[id], sx = (k) => 90 + (k - 1) * (410 / (s.steps - 1)), sy = (v) => 130 - Math.max(-6, Math.min(5, Math.log10(v))) * 22;
      svg.replaceChildren();
      for (const e of [4, 2, 0, -2, -4]) {
        S("line", { x1: 72, x2: 515, y1: sy(10 ** e), y2: sy(10 ** e), class: e ? "axis" : "one" }, svg);
        text(svg, 66, sy(10 ** e) + 6, e < 0 ? `0.${"0".repeat(-e - 1)}1` : 10 ** e, "end", "mark mark--small");
      }
      for (let k = 1; k <= n; k++) {
        const v = s.value(k);
        S("circle", { cx: sx(k), cy: sy(v), r: k === n ? 9 : 5, class: k === n ? "now" : "was" }, svg);
        if (v < 1e-6) text(svg, sx(k), 290, "↓");
      }
      says.innerHTML = inline(`${id === "A" || id === "B" ? `After ${n} ${n === 1 ? "term" : "terms"}` : `After the term with $${n}!$`} the denominator is $${long(s.den(n))}$. The rest, multiplied by it, is $${show(s.value(n))}$${id === "B" ? " exactly" : ""}.`);
      row.children[0].disabled = n === s.steps;
      row.children[1].disabled = n === 1;
    };
    const row = buttons([["One step further", () => (n++, draw())], ["One step back", () => (n--, draw())]]);
    side.append(choice(names(X.sums), id, (k) => ((id = k), (n = 1), draw())), row, says, el('<p class="quiet">The strong line is at 1. Upwards and downwards each line is a hundred times the one before.</p>'));
    box.append(side);
    draw();
  },

  refute(box) {
    let id = "ten", n = 1;
    const svg = picture(box, "0 0 520 260", "The size of the area for each n"), side = el("<div></div>"), says = line(), pair = el('<dl class="pair"></dl>');
    const input = slider("$n$", 1, 40, 1, 1, (v) => ((n = v), draw())), bar = input.querySelector("input");
    let need, curve;
    const load = () => {
      need = X.enough(X.claims[id].a);
      bar.max = need < 20 ? 12 : need + 20;
      n = 1;
      bar.value = 1;
      curve = Array.from({ length: +bar.max }, (_, i) => X.lnRefute(X.claims[id].a, i + 1) / Math.LN10);
      draw();
    };
    const draw = () => {
      const { a, b } = X.claims[id], top = Math.max(1, ...curve), low = Math.min(-1, ...curve), sx = (k) => 20 + ((k - 1) / (curve.length - 1)) * 480, sy = (v) => 20 + ((top - v) / (top - low)) * 220;
      svg.replaceChildren();
      S("rect", { x: 0, y: sy(0), width: 520, height: 260 - sy(0), class: "forbidden" }, svg);
      S("line", { x1: 0, x2: 520, y1: sy(0), y2: sy(0), class: "one" }, svg);
      text(svg, 6, sy(0) + 20, "between 0 and 1", "start", "mark mark--small");
      S("polyline", { points: curve.map((v, i) => `${sx(i + 1).toFixed(1)},${sy(v).toFixed(1)}`).join(" "), class: "curve" }, svg);
      S("circle", { cx: sx(n), cy: sy(curve[n - 1]), r: 9, class: "now" }, svg);
      const v = curve[n - 1], areaText = v > 6 || v < -4 ? `${(10 ** (v - Math.floor(v))).toFixed(2)} \\cdot 10^{${Math.floor(v)}}` : show(10 ** v, 4);
      pair.innerHTML = `<dt>${inline("The area $I_n$")}</dt><dd>${inline(`$${areaText}$`)}</dd><dt>${inline(`What it would be if ${X.claims[id].name}`)}</dt><dd>${inline(`$${long(X.whole(a, b, n))}$`)}</dd>`;
      says.innerHTML = inline(v < 0 ? `For $n = ${n}$ the area lies between $0$ and $1$. The claim says that it is a whole number. So the claim is false.` : `For $n = ${n}$ the area is not yet below $1$.`);
    };
    side.append(choice(names(X.claims), id, (k) => ((id = k), load())), input, buttons([["One less", () => step(-1)], ["One more", () => step(1)], ["The first n that refutes it", () => step(need - n)]]), pair, says);
    const step = (d) => {
      n = Math.max(1, Math.min(curve.length, n + d));
      bar.value = n;
      draw();
    };
    box.append(side);
    load();
  },

  combs(box) {
    const N = 150, all = X.digits(720), ends = [1, 5, 23, 119, 719];
    let cut = 5;
    const strip = el('<div class="digits-two"></div>'), says = line();
    const draw = () => {
      const who = X.block(cut) % 2 ? "u" : "v";
      const row = (name) => {
        const odd = name === "u";
        let html = `<span class="who">${inline(`$${name}$`)}</span><span class="d">${odd ? 1 : 0}.</span>`;
        for (let i = 1; i <= N; i++) {
          const mine = X.block(i) % 2 === (odd ? 1 : 0);
          html += `<span class="d${mine ? " d--mine" : ""}${name === who && i <= cut ? " d--cut" : ""}">${mine ? all[i - 1] : 0}</span>`;
        }
        return `<p>${html}<span class="d">…</span></p>`;
      };
      strip.innerHTML = row("u") + row("v");
      const zeros = ends[ends.indexOf(cut) + 1];
      says.innerHTML = inline(`Cut $${who}$ after the place $${cut}$. The fraction has the denominator $q = 10^{${cut}}$, and it is wrong by less than $10^{-${zeros}}$. That is less than $\\frac1{q^{${Math.floor(zeros / cut)}}}$.`);
    };
    box.append(el(`<figcaption>${inline("The digits of $\\sqrt2 = u + v$, dealt out in blocks. Green digits are dealt, and grey zeros fill the gaps.")}</figcaption>`), strip, choice([[1, "Cut after place 1"], [5, "5"], [23, "23"], [119, "119"]], cut, (k) => ((cut = k), draw())), says);
    draw();
  },

  equation(box) {
    const a = [17, -28, 8];
    let p = 3;
    const cache = {}, form = el('<div class="coeffs"></div>'), table = el('<dl class="pair"></dl>'), says = line();
    a.forEach((v, i) => {
      const f = el(`<label><input type="number" min="-9999" max="9999" step="1" value="${v}" aria-label="The coefficient of ${["1", "e", "e squared"][i]}"><span>${inline(["", "$e\\;+$", "$e^2\\;+$"][i])}</span></label>`);
      f.firstChild.addEventListener("input", (e) => {
        a[i] = Math.max(-9999, Math.min(9999, Math.trunc(+e.target.value || 0)));
        draw();
      });
      form.prepend(f);
    });
    form.append(el(`<span>${inline("$= 0$")}</span>`));
    const draw = () => {
      const { F, err } = (cache[p] ??= { F: X.hermite(p), err: [0, X.error(p, 1), X.error(p, 2)] });
      const s = a.reduce((t, v, i) => t + BigInt(v) * F[i], 0n), most = Math.abs(a[1] * err[1]) + Math.abs(a[2] * err[2]), size = Number(s < 0n ? -s : s);
      const left = a[0] + a[1] * Math.E + a[2] * Math.E ** 2;
      const rows = [["$F(0),\\ F(1),\\ F(2)$", F.map((v) => `$${long(v)}$`).join("<br>")], [`$S = ${a[0]}\\,F(0) ${a[1] < 0 ? "-" : "+"} ${Math.abs(a[1])}\\,F(1) ${a[2] < 0 ? "-" : "+"} ${Math.abs(a[2])}\\,F(2)$`, `$${long(s)}$`], ["The largest size of $S$, if the equation is true", `$${show(most)}$`]];
      table.innerHTML = rows.map(([x, y]) => `<dt>${inline(x)}</dt><dd>${y.split("<br>").map(inline).join("<br>")}</dd>`).join("");
      says.innerHTML = inline(!a.some(Boolean) ? "All coefficients are $0$. This equation is true, and says nothing about $e$." : size > most * 1.0001 ? `$S$ is larger than it could be. So the equation is false. (Its left side is $${show(left)}$.)` : `No contradiction with the prime $${p}$. Take a larger one.`);
    };
    box.append(el("<figcaption>An equation for e. Change the three numbers, and choose the prime from which F is made.</figcaption>"), form, choice([2, 3, 5, 7, 11, 13].map((q) => [q, `$p = ${q}$`]), p, (q) => ((p = q), draw())), table, says);
    draw();
  },

  race(box) {
    const N = 40, made = {};
    let id = "hump", n = 1;
    const svg = picture(box, "0 0 520 340", "What the denominators cost and what the small area gives, for each n"), side = el("<div></div>"), says = line();
    const draw = () => {
      const t = X.attempts[id], v = (made[id] ??= Array.from({ length: N }, (_, i) => ({ price: X.ln(t.price(i + 1)), gain: -t.lnArea(i + 1) })));
      const top = Math.max(...v.map((x) => Math.max(x.price, x.gain))), sx = (k) => 20 + ((k - 1) / (N - 1)) * 480, sy = (y) => 320 - (y / top) * 300, now = v[n - 1];
      svg.replaceChildren();
      S("line", { x1: 0, x2: 520, y1: 320, y2: 320, class: "axis" }, svg);
      S("polyline", { points: v.map((x, i) => `${sx(i + 1)},${sy(x.price).toFixed(1)}`).join(" "), class: "price" }, svg);
      S("polyline", { points: v.map((x, i) => `${sx(i + 1)},${sy(x.gain).toFixed(1)}`).join(" "), class: "gain" }, svg);
      S("line", { x1: sx(n), x2: sx(n), y1: 10, y2: 320, class: "axis" }, svg);
      S("circle", { cx: sx(n), cy: sy(now.price), r: 7, class: "price-now" }, svg);
      S("circle", { cx: sx(n), cy: sy(now.gain), r: 7, class: "now" }, svg);
      says.innerHTML = inline(`$n = ${n}$: the area is $${show(Math.exp(-now.gain))}$, the denominators cost $${long(t.price(n))}$, and the product is $${show(Math.exp(now.price - now.gain))}$.`);
    };
    side.append(choice(names(X.attempts), id, (k) => ((id = k), draw())), slider("$n$", 1, N, 1, n, (k) => ((n = k), draw())), says, el('<p class="quiet">Grey is the number by which one has to multiply. Green is one divided by the area. Upwards, equal steps are equal factors. The proof works if green wins.</p>'));
    box.append(side);
    draw();
  },
};
