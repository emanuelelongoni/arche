// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const used = (box, view, label) => {
  const svg = picture(box, view, label);
  svg.setAttribute("role", "group");
  return svg;
};
const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "tag mid") => (S("text", { x, y, class: cls }, to).textContent = text);
const seg = (to, p, q, cls) => S("line", { x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: cls }, to);
const dot = (to, [cx, cy], r, cls) => S("circle", { cx, cy, r, class: cls }, to);
const cell = (to, x, y, w, h, cls) => S("rect", { x, y, width: w, height: h, rx: 4, class: cls }, to);
const list = (a) => (a.length > 6 ? `${a.slice(0, 5).join(", ")}, \\dots, ${a.at(-1)}` : a.join(", "));

export const pieces = {
  sieve(box) {
    const svg = picture(box, "0 0 640 420", "The numbers from 1 to 200"), says = line(), tests = [2, 3, 5, 7, 11];
    let out = new Map([[1, 0]]), at = 60, last = "Nothing has been tested yet.";
    const draw = () => {
      svg.replaceChildren();
      for (let n = 1; n <= 200; n++) {
        const x = 2 + 42.4 * ((n - 1) % 15), y = 2 + 29.6 * Math.floor((n - 1) / 15);
        cell(svg, x, y, 39, 26, `cell ${out.has(n) ? `gone gone--${out.get(n)}` : ""} ${n === at ? "is-at" : ""}`);
        word(svg, [x + 19.5, y + 19], String(n), `tag mid small ${out.has(n) ? "pale" : ""}`);
      }
      const all = X.factor(at).map(([p, a]) => `$n_{${p}}$ can be $${list(X.allowed(at, p, a))}$`);
      say(says, `${last} Left: $${200 - out.size}$ numbers. For $${at}$: ${all.join("; ")}.`);
    };
    const test = (p) => () => {
      let k = 0;
      for (let n = 2; n <= 200; n++) if (!out.has(n) && (p < 11 ? X.alone(n, p) : X.factor(n).some(([q]) => q >= 11 && X.alone(n, q)))) out.set(n, p), k++;
      last = `The test with ${p < 11 ? `$${p}$` : "the primes from $11$ on"} crossed out $${k}$ more.`;
      draw();
    };
    box.append(says, buttons([...tests.map((p) => [p < 11 ? `Test with ${p}` : "With all primes from 11 on", test(p)]), ["Begin again", () => ((out = new Map([[1, 0]])), (last = "Nothing has been tested yet."), draw())]]), slider("Number", 2, 200, 1, at, (v) => ((at = Number(v)), draw())));
    draw();
  },

  turns(box) {
    const svg = picture(box, "0 0 640 340", "The circles into which one element divides the group"), says = line(), spot = Object.assign(document.createElement("div"), { className: "keys-spot" });
    let n = 12, i = 2;
    const draw = () => {
      svg.replaceChildren();
      const ds = X.divisors(n), d = ds[i], m = n / d, cols = Math.ceil(Math.sqrt((m * 640) / 340)), rows = Math.ceil(m / cols), w = 640 / cols, h = 340 / rows, r = Math.min(w, h) * 0.36;
      for (let k = 0; k < m; k++) {
        const o = [w * ((k % cols) + 0.5), h * (Math.floor(k / cols) + 0.5)], p = (j) => [o[0] + r * Math.sin((2 * Math.PI * j) / d), o[1] - r * Math.cos((2 * Math.PI * j) / d)];
        if (d > 1) S(d === 2 ? "line" : "circle", d === 2 ? { x1: p(0)[0], y1: p(0)[1], x2: p(1)[0], y2: p(1)[1], class: "ring" } : { cx: o[0], cy: o[1], r, class: "ring" }, svg);
        for (let j = 0; j < d; j++) dot(svg, d > 1 ? p(j) : o, 7, "ink");
      }
      const odd = ((d - 1) * m) % 2;
      say(says, `$g$ has the order $${d}$: $${m}$ ${m === 1 ? "circle" : "circles"} of length $${d}$. Each needs $${d - 1}$ ${d === 2 ? "exchange" : "exchanges"}, together $${m * (d - 1)}$. So $g$ is ${odd ? "odd" : "even"}.`);
    };
    const keys = () => spot.replaceChildren(choice(X.divisors(n).map((d, j) => [j, `Order ${d}`]), i, (v) => ((i = Number(v)), draw())));
    box.append(says, choice([6, 12, 15, 24, 30, 36].map((v) => [v, `${v} elements`]), n, (v) => ((n = Number(v)), (i = 1), keys(), draw())), spot);
    keys();
    draw();
  },

  room(box) {
    const svg = picture(box, "0 0 640 380", "The places of a group, filled by its elements"), says = line(), spot = Object.assign(document.createElement("div"), { className: "keys-spot" });
    let n = 132, set = {};
    const ps = () => X.factor(n).filter(([, a]) => a === 1).map(([p]) => p).reverse();
    const draw = () => {
      svg.replaceChildren();
      const bag = [["id", 1], ...ps().map((p, k) => [`p${k}`, set[p] * (p - 1)])], total = bag.reduce((s, [, k]) => s + k, 0), size = Math.max(n, total);
      const cols = Math.ceil(Math.sqrt((size * 640) / 350)), w = Math.min(640 / cols, 350 / Math.ceil(size / cols)), fill = bag.flatMap(([c, k]) => Array(k).fill(c));
      for (let k = 0; k < size; k++) cell(svg, w * (k % cols) + 1, w * Math.floor(k / cols) + 1, w - 3, w - 3, `cell ${fill[k] ?? "free"} ${k >= n ? "over" : ""}`);
      let x = 4;
      for (const [k, p] of ps().entries()) cell(svg, x, 358, 18, 18, `cell p${k}`), word(svg, [x + 25, 374], `order ${p}`, "tag small"), (x += 150);
      const rest = n - total, other = X.factor(n).filter(([, a]) => a > 1).map(([p, a]) => p ** a);
      say(says, `$1 ${ps().map((p) => `+ ${set[p]} \\cdot ${p - 1}`).join(" ")} = ${total}$ of $${n}$ places. ${rest < 0 ? `That is $${-rest}$ too many.` : `$${rest}$ ${rest === 1 ? "is" : "are"} left.${other.length ? ` ${rest + 1 < other[0] ? `That is too few for a subgroup with $${other[0]}$ elements.` : rest + 1 === other[0] ? `With $1$ that is just enough for one subgroup with $${other[0]}$ elements.` : `That is enough for more than one subgroup with $${other[0]}$ elements.`}` : rest ? " All primes have been used." : ""}`}`);
    };
    const keys = () => spot.replaceChildren(...ps().map((p) => choice(X.allowed(n, p, 1).map((k) => [k, `${k} of order ${p}`]), set[p], (v) => ((set[p] = Number(v)), draw()))));
    const begin = () => { set = Object.fromEntries(ps().map((p) => [p, 1])); keys(); draw(); };
    box.append(says, choice([30, 56, 60, 105, 132, 168].map((v) => [v, `${v} places`]), n, (v) => ((n = Number(v)), begin())), spot);
    begin();
  },

  witnesses(box) {
    const svg = used(box, "0 0 640 250", "The 22 numbers that are left"), says = line(), names = { half: "Half of it", room: "No room", few: "Few things", six: "Six things", two: "A prime and a power" };
    const nums = Array.from({ length: 200 }, (_, i) => i + 1).filter(X.passes), gone = new Map(), tried = new Map();
    let at = null;
    const draw = (focus) => {
      svg.replaceChildren();
      nums.forEach((n, i) => {
        const x = 4 + 79 * (i % 8), y = 6 + 82 * Math.floor(i / 8), g = group(svg, { class: "key", "data-at": n });
        cell(g, x, y, 72, 66, `cell ${gone.has(n) ? `gone why--${gone.get(n)}` : ""} ${n === at ? "is-at" : ""}`);
        word(g, [x + 36, y + 41], String(n), `tag mid big ${gone.has(n) ? "pale" : ""}`);
        press(g, `The number ${n}${gone.has(n) ? ", excluded" : ""}`, () => ((at = n), tell(), draw(n)));
      });
      if (focus) svg.querySelector(`[data-at="${focus}"]`).focus();
    };
    const parts = (n) => X.factor(n).map(([p, a]) => (a > 1 ? `${p}^${a}` : p)).join(" \\cdot ");
    const tell = (more = "") => say(says, at === null ? "Press one of the numbers." : `$${at} = ${parts(at)}$. ${X.factor(at).map(([p, a]) => `$n_{${p}}$: $${list(X.allowed(at, p, a).slice(1))}$`).join("; ")}. ${more}`);
    const why = (k) => () => {
      if (at === null) return;
      const ok = X.reasons[k](at);
      if (ok) gone.set(at, k);
      else tried.set(at, (tried.get(at) ?? new Set()).add(k));
      draw();
      tell(ok ? `Excluded: ${names[k].toLowerCase()}. Left: $${nums.length - gone.size}$.` : tried.get(at).size === 5 ? "All five reasons are silent." : `"${names[k]}" does not exclude it.`);
    };
    box.append(says, buttons([...Object.entries(names).map(([k, name]) => [name, why(k)]), ["Begin again", () => (gone.clear(), tried.clear(), (at = null), draw(), tell())]]));
    draw();
    tell();
  },

  share(box) {
    const svg = picture(box, "0 0 640 400", "The share of the numbers that pass the first test"), says = line();
    const marks = Array.from({ length: 101 }, (_, i) => Math.round(10 ** (2 + i / 25))), got = X.survivors(1e6, marks), top = 0.14;
    let i = 0;
    const at = (k, s) => [70 + (550 * k) / 100, 345 - (320 * s) / top];
    const draw = () => {
      svg.replaceChildren();
      for (const s of [0, 0.05, 0.1]) seg(svg, at(0, s), at(100, s), s ? "faint" : "axis"), word(svg, [60, at(0, s)[1] + 6], `${Math.round(100 * s)}%`, "tag end small");
      ["100", "1000", "10 000", "100 000", "1 000 000"].forEach((t, k) => word(svg, [at(25 * k, 0)[0] - (k === 4 ? 28 : 0), 374], t, "tag mid small"));
      S("polyline", { points: marks.map((n, k) => at(k, got[k] / n).join(",")).join(" "), class: "curve" }, svg);
      const s = got[i] / marks[i];
      seg(svg, at(i, 0), at(i, s), "now");
      dot(svg, at(i, s), 8, "chosen");
      say(says, `Up to $${marks[i]}$ there are $${got[i]}$ numbers that pass, about $${(100 * s).toFixed(1)}$ of $100$.`);
    };
    box.append(says, slider("N", 0, 100, 1, i, (v) => ((i = Number(v)), draw()), (v) => String(marks[v])));
    draw();
  },

  bag(box) {
    const svg = picture(box, "0 0 640 300", "How often each order was drawn"), says = line(), all = [1, 2, 3, 4, 5, 6, 7, 15];
    let isA, tally, n, over, right = 0, games = 0;
    const draw = (text) => {
      svg.replaceChildren();
      const top = Math.max(8, ...Object.values(tally));
      all.forEach((o, k) => {
        const x = 40 + 75 * k, c = tally[o] ?? 0, h = (210 * c) / top;
        seg(svg, [x - 26, 250], [x + 26, 250], "axis");
        if (c) S("rect", { x: x - 22, y: 250 - h, width: 44, height: h, class: "bar" }, svg), word(svg, [x, 240 - h], String(c), "tag mid small");
        word(svg, [x, 276], String(o));
      });
      say(says, text);
    };
    const fresh = () => ((isA = Math.random() < 0.5), (tally = {}), (n = 0), (over = false), draw("A new bag. Nothing has been drawn yet."));
    const pull = (k) => () => {
      if (over) return draw("This bag is open. Take a new one.");
      let o;
      for (let i = 0; i < k; i++) (o = X.draw(isA ? X.ordersA : X.ordersL, Math.random())), (tally[o] = (tally[o] ?? 0) + 1), n++;
      draw(k === 1 ? `An element of order $${o}$. Drawn so far: $${n}$.` : `Drawn so far: $${n}$.`);
    };
    const guess = (a) => () => {
      if (over) return draw("This bag is open. Take a new one.");
      (over = true), games++, a === isA && right++;
      draw(`${a === isA ? "Right" : "Wrong"}: it was ${isA ? "the group of rearrangements" : "the group $L$"}, and you drew $${n}$ ${n === 1 ? "element" : "elements"}. Right $${right}$ of $${games}$.`);
    };
    box.append(says, buttons([["Draw one", pull(1)], ["Draw ten", pull(10)], ["It is the rearrangements", guess(true)], ["It is L", guess(false)], ["A new bag", fresh]]));
    fresh();
  },

  pairs(box) {
    const svg = picture(box, "0 0 640 360", "Two rearrangements of five things, and the table of all pairs"), says = line(), seen = new Set();
    let i = 0, j = 9;
    const write = (g) => g.map((x, k) => (x > k ? `(${k + 1}\\,${x + 1})` : "")).join("");
    const draw = () => {
      svg.replaceChildren();
      const u = X.ones[i], v = X.twos[j], { order, z } = X.middle(u, v), at = (k) => [165 + 120 * Math.sin((2 * Math.PI * k) / 5), 172 - 120 * Math.cos((2 * Math.PI * k) / 5)];
      seen.add(`${i},${j}`);
      for (const [g, cls, side] of [[z, "link link--z", 0], [u, "link link--u", 6], [v, "link link--v", -6]]) g.forEach((x, k) => {
        if (x <= k) return;
        const p = at(k), q = at(x), l = Math.hypot(q[0] - p[0], q[1] - p[1]), d = [((q[1] - p[1]) / l) * side, (-(q[0] - p[0]) / l) * side];
        seg(svg, [p[0] + d[0], p[1] + d[1]], [q[0] + d[0], q[1] + d[1]], cls);
      });
      for (let k = 0; k < 5; k++) dot(svg, at(k), 19, "thing"), word(svg, [at(k)[0], at(k)[1] + 7], String(k + 1));
      for (let a = 0; a < 10; a++) for (let b = 0; b < 15; b++) {
        const two = X.moved(X.middle(X.ones[a], X.twos[b]).z) === 4, open = seen.has(`${a},${b}`);
        cell(svg, 362 + 27 * a, 12 + 21.5 * b, 24, 18.5, `cell ${open ? (two ? "mid-two" : "mid-one") : "free"} ${a === i && b === j ? "is-at" : ""}`);
      }
      const one = [...seen].filter((s) => X.moved(X.middle(X.ones[+s.split(",")[0]], X.twos[+s.split(",")[1]]).z) === 2).length;
      say(says, `$u = ${write(u)}$, $v = ${write(v)}$. $uv$ has the order $${order}$, and the middle is $z = ${write(z)}$. In the table: $${one}$ with one exchange, $${seen.size - one}$ with two.`);
    };
    box.append(says, slider("u", 1, 10, 1, i + 1, (v) => ((i = v - 1), draw())), slider("v", 1, 15, 1, j + 1, (v) => ((j = v - 1), draw())), buttons([["Fill the whole table", () => { for (let a = 0; a < 10; a++) for (let b = 0; b < 15; b++) seen.add(`${a},${b}`); draw(); }], ["Empty it", () => (seen.clear(), draw())]]));
    draw();
  },
};
