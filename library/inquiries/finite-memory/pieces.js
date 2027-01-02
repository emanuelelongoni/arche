// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
import * as X from "./math.js";

const toss = () => (Math.random() < 0.5 ? "0" : "1");
const times = (n, one, many) => `${n} ${n === 1 ? one : many}`;
/** An arrow head at (x, y) that points along the angle t. */
const head = (parent, x, y, t, cls = "tip") => S("polygon", { points: [0, 2.6, -2.6].map((d) => `${x + 11 * Math.cos(t + d)},${y + 11 * Math.sin(t + d)}`).join(" "), class: cls }, parent);
/** A bent arrow from one circle to another, with its letter. bend is the height of the arc over the chord. */
function arrow(svg, [x1, y1], [x2, y2], r, bend, letter, cls = "") {
  const d = Math.hypot(x2 - x1, y2 - y1), nx = (y2 - y1) / d, ny = -(x2 - x1) / d;
  const cx = (x1 + x2) / 2 + 2 * bend * nx, cy = (y1 + y2) / 2 + 2 * bend * ny;
  const from = Math.atan2(cy - y1, cx - x1), to = Math.atan2(y2 - cy, x2 - cx);
  const ax = x1 + r * Math.cos(from), ay = y1 + r * Math.sin(from), bx = x2 - (r + 11) * Math.cos(to), by = y2 - (r + 11) * Math.sin(to);
  S("path", { d: `M${ax},${ay} Q${cx},${cy} ${bx},${by}`, class: `way ${cls}` }, svg);
  head(svg, bx, by, to, `tip ${cls}`);
  const far = bend + Math.sign(bend) * (21 + 7 * Math.abs(nx) * (letter.length - 1));
  S("text", { x: (x1 + x2) / 2 + far * nx, y: (y1 + y2) / 2 + far * ny, class: "letter" }, svg).textContent = letter;
}
/** An arrow from a circle back to itself, above it. */
function loop(svg, [x, y], r, letter, cls = "", up = -1) {
  S("path", { d: `M${x - 13},${y + up * (r - 2)} C${x - 46},${y + up * (r + 52)} ${x + 46},${y + up * (r + 52)} ${x + 15},${y + up * (r + 9)}`, class: `way ${cls}` }, svg);
  head(svg, x + 16, y + up * (r + 10), up < 0 ? 1.95 : -1.95, `tip ${cls}`);
  S("text", { x, y: y + up * (r + 57), class: "letter" }, svg).textContent = letter;
}
function note(svg, [x, y], r, text, { yes, on } = {}) {
  S("circle", { cx: x, cy: y, r, class: on ? "note on" : "note" }, svg);
  if (yes) S("circle", { cx: x, cy: y, r: r - 6, class: on ? "ring on" : "ring" }, svg);
  S("text", { x, y: y + 1, class: on ? "sign on" : "sign" }, svg).textContent = text;
}

export const pieces = {
  voice(box) {
    const signs = ["○", "△", "□"], three = X.remainder(3);
    let way = "sheet", word = "", rest = [], sign = -1, over = false, told = null;
    const phone = el('<div class="phone"></div>'), says = line();
    const sheet = el('<div class="sheet"></div>');
    const more = buttons([["The next digit", () => { if (rest.length) word += rest.shift(); else over = true; draw(); }]]);
    const end = buttons([["It is divisible by $3$", () => ((told = true), draw())], ["It is not", () => ((told = false), draw())]]);
    const papers = signs.map((s, i) => {
      const b = el(`<button type="button">${s}</button>`);
      b.setAttribute("aria-label", `Write ${["a circle", "a triangle", "a square"][i]}`);
      b.addEventListener("click", () => ((sign = i), draw()));
      return b;
    });
    sheet.append(el("<span>Your sheet</span>"), ...papers);
    const circles = el('<div class="circles"></div>'), svg = picture(circles, "0 0 640 210", "Three notes with arrows for the digits 0 and 1");
    const at = [[120, 120], [320, 120], [520, 120]];
    const digits = buttons([["$0$", () => add("0")], ["$1$", () => add("1")], ["Begin again", () => ((word = ""), draw())]]);
    const add = (d) => { if (word.length < 20) word += d; draw(); };
    const start = () => ((word = ""), (rest = Array.from({ length: 5 + Math.floor(Math.random() * 8) }, toss)), (sign = -1), (over = false), (told = null), draw());
    const again = buttons([["Another number", start]]);
    const draw = () => {
      const free = way === "circles";
      for (const x of [phone, sheet, more, end, again]) x.hidden = free;
      circles.hidden = digits.hidden = !free;
      if (free) {
        svg.replaceChildren();
        const now = X.read(three, word);
        loop(svg, at[0], 34, "0");
        arrow(svg, at[0], at[1], 34, 16, "1");
        arrow(svg, at[1], at[0], 34, 16, "1");
        arrow(svg, at[1], at[2], 34, 16, "0");
        arrow(svg, at[2], at[1], 34, 16, "0");
        loop(svg, at[2], 34, "1");
        at.forEach((p, q) => note(svg, p, 34, q, { yes: q === 0, on: q === now }));
        const n = X.value(word);
        says.innerHTML = inline(word ? `$${word}$ is $${n}$, and the note is $${now}$. ${now ? "Not divisible by $3$." : "Divisible by $3$."}` : "The note at the beginning is $0$. It is also the only one that means yes.");
        return;
      }
      phone.innerHTML = over ? "<b>…</b><span>The voice has stopped.</span>" : word ? `<b>${word.at(-1)}</b><span>${times(word.length, "digit", "digits")} so far</span>` : "<b>…</b><span>The voice begins with the largest digit.</span>";
      papers.forEach((b, i) => b.setAttribute("aria-pressed", i === sign));
      more.children[0].disabled = over;
      for (const b of end.children) b.disabled = !over || told !== null;
      const n = X.value(word), yes = n % 3 === 0;
      says.innerHTML = inline(told === null ? (over ? "What do you say?" : sign < 0 ? "Your sheet is empty." : "Your sheet shows one sign. All else is forgotten.") : `${told === yes ? "Right." : "Wrong."} It was $${word}$, that is $${n}$, ${yes ? "and divisible by $3$" : "and not divisible by $3$"}.`);
    };
    box.append(choice([["sheet", "With a sheet"], ["circles", "With three circles"]], way, (v) => ((way = v), way === "sheet" ? start() : ((word = ""), draw()))), phone, circles, digits, more, sheet, end, says, again);
    start();
  },

  futures(box) {
    const m = X.six, more = X.words("01", 3), two = [0, 2];
    const rows = el('<div class="six"></div>'), grid = el('<div class="after"></div>'), says = line();
    const put = [0, 1].map((k) => {
      const r = el(`<div><span>${k ? "Second note" : "First note"}</span></div>`);
      const bs = Array.from({ length: 6 }, (_, q) => {
        const b = el(`<button type="button">${inline(`$r = ${q >> 1}$`)}<br>${inline(`$e = ${(q % 2) + 1}$`)}</button>`);
        b.addEventListener("click", () => ((two[k] = q), draw()));
        r.append(b);
        return b;
      });
      rows.append(r);
      return bs;
    });
    const draw = () => {
      put.forEach((bs, k) => bs.forEach((b, q) => b.setAttribute("aria-pressed", two[k] === q)));
      let first = null;
      grid.replaceChildren(...more.map((w) => {
        const [a, b] = two.map((q) => X.says({ ...m, start: q }, w));
        if (a !== b) first ??= w;
        return el(`<div class="${a !== b ? "differ" : ""}"><span>${w || "nothing"}</span><i class="${a ? "full" : ""}"></i><i class="${b ? "full" : ""}"></i></div>`);
      }));
      says.innerHTML = inline(two[0] === two[1] ? "That is the same note twice." : first === null ? "No row of at most three digits tells these two notes apart." : first === "" ? "They differ at once: one means yes and the other means no." : `If $${first}$ follows, the answers differ.`);
    };
    box.append(rows, says, grid);
    draw();
  },

  lucky(box) {
    const m = X.fromEnd(3), at = [[90, 130], [250, 130], [410, 130], [570, 130]];
    let word = "", on = m.start;
    const fig = el('<div class="circles"></div>'), svg = picture(fig, "0 0 640 220", "Four notes of a lucky machine"), says = line();
    const add = (l) => { if (word.length < 24) (word += l), (on = X.step(m, on, l)); draw(); };
    const draw = () => {
      svg.replaceChildren();
      loop(svg, at[0], 34, "a, b");
      ["a", "a, b", "a, b"].forEach((l, i) => arrow(svg, at[i], at[i + 1], 34, 1, l));
      at.forEach((p, q) => note(svg, p, 34, ["wait", "1st", "2nd", "3rd"][q], { yes: q === 3, on: on.includes(q) }));
      const yes = on.includes(3);
      says.innerHTML = inline(word ? `$${word}$ ${yes ? "is accepted: some way leads to the yes. The third letter from the end is an $a$." : "is not accepted: no way leads to the yes."}` : "At the beginning it waits. The double ring means yes.");
    };
    box.append(el("<figcaption>The numbers in the circles count from the end of the word: 1st means that the chosen a was the last letter.</figcaption>"), fig, says, buttons([["$a$", () => add("a")], ["$b$", () => add("b")], ["Begin again", () => ((word = ""), (on = m.start), draw())]]));
    draw();
  },

  pay(box) {
    const m = X.coins(3, 7);
    let word = "", on = m.start;
    const row = el('<div class="carries"></div>'), says = line();
    const cells = Array.from({ length: m.n }, (_, c) => { const d = el(`<div>${c}</div>`); row.append(d); return d; });
    const add = (l) => { if (word.length < 12) (word += l), (on = X.step(m, on, l)); draw(); };
    const draw = () => {
      cells.forEach((d, c) => (d.className = on.includes(c) ? "on" : ""));
      const big = [...word].reverse().join(""), n = X.value(big), ways = [];
      for (let y = 0; 7 * y <= n; y++) if ((n - 7 * y) % 3 === 0) ways.push([(n - 7 * y) / 3, y]);
      says.innerHTML = inline(
        !word ? "At the beginning the carry is $0$." : `The amount is $${big}$, that is $${n}$. ${on.includes(0) ? `The carry $0$ is possible: $${n} = 3 \\cdot ${ways[0][0]} + 7 \\cdot ${ways[0][1]}$.` : "The carry $0$ is not possible, so it cannot be paid."}`,
      );
    };
    box.append(el("<figcaption>Carries that are possible now</figcaption>"), row, says, buttons([["$0$", () => add("0")], ["$1$", () => add("1")], ["Begin again", () => ((word = ""), (on = m.start), draw())]]));
    draw();
  },

  maps(box) {
    const m = X.remainder(3), all = X.maps(m).map((x) => x.to.join()), found = {};
    let word = "";
    const fig = el('<div class="threads"></div>'), svg = picture(fig, "0 0 640 200", "Three threads that show where the word leads"), says = line(), shelf = el('<div class="shelf"></div>');
    const py = (q) => 40 + 60 * q, threads = (svg, w, x0, dx, cls = "") => {
      for (let q = 0; q < 3; q++) {
        let at = q, d = `M${x0},${py(q)}`;
        [...w].forEach((l, i) => {
          const to = m.go[l][at], x = x0 + i * dx;
          d += ` C${x + dx / 2},${py(at)} ${x + dx / 2},${py(to)} ${x + dx},${py(to)}`;
          at = to;
        });
        S("path", { d, class: `thread t${q} ${cls}` }, svg);
      }
    };
    const draw = () => {
      const to = X.map(m, word), key = to.join();
      found[key] ??= word;
      svg.replaceChildren();
      const dx = 70, x1 = 60 + word.length * dx;
      threads(svg, word, 60, dx);
      [...word].forEach((l, i) => (S("text", { x: 60 + dx * (i + 0.5), y: 190, class: "letter" }, svg).textContent = l));
      for (let q = 0; q < 3; q++) {
        S("text", { x: 34, y: py(q) + 1, class: "sign" }, svg).textContent = q;
        S("circle", { cx: 60, cy: py(q), r: 6, class: `dot t${q}` }, svg);
        S("circle", { cx: x1, cy: py(to[q]), r: 6, class: `dot t${q}` }, svg);
        S("text", { x: x1 + 26, y: py(q) + 1, class: "sign" }, svg).textContent = q;
      }
      shelf.replaceChildren(...all.map((k) => {
        const d = el(`<div class="${k === key ? "now" : ""}"></div>`);
        if (k in found) {
          const s = picture(d, "0 25 100 150", `The table ${k}`);
          k.split(",").forEach((t, q) => S("line", { x1: 12, y1: py(q), x2: 88, y2: py(+t), class: `thread t${q}` }, s));
          d.append(el(`<span>${found[k] || "nothing"}</span>`));
        }
        return d;
      }));
      const n = Object.keys(found).length;
      says.innerHTML = inline(`${word ? `$${word}$ sends` : "The empty word sends"} $0, 1, 2$ to $${to.join(", ")}$. ${n === 6 ? "All six pictures have been found." : `You have found ${times(n, "picture", "different pictures")}.`}`);
    };
    const add = (l) => { if (word.length === 7) word = ""; word += l; draw(); };
    box.append(fig, says, buttons([["$0$", () => add("0")], ["$1$", () => add("1")], ["Take one back", () => ((word = word.slice(0, -1)), draw())], ["Begin again", () => ((word = ""), draw())]]), shelf);
    draw();
  },

  lost(box) {
    const m = X.ring(4), at = [[210, 60], [430, 60], [430, 230], [210, 230]], best = X.reset(m).length;
    let word = "", on = [0, 1, 2, 3];
    const fig = el('<div class="circles"></div>'), svg = picture(fig, "0 0 640 290", "Four notes in a ring"), says = line();
    const add = (l) => { if (on.length > 1) (word += l), (on = X.pushed(m, on, l)); draw(); };
    const draw = () => {
      svg.replaceChildren();
      at.forEach((p, q) => arrow(svg, p, at[(q + 1) % 4], 34, q === 3 ? 14 : 1, q === 3 ? "a, b" : "a"));
      [0, 1, 2].forEach((q) => S("text", { x: at[q][0] + (q === 0 ? -70 : 70), y: at[q][1] + 1, class: "letter" }, svg).textContent = "b ↺");
      at.forEach((p, q) => note(svg, p, 34, q + 1, { on: on.includes(q) }));
      const k = word.length;
      says.innerHTML = inline(on.length === 1 ? `Only the note $${on[0] + 1}$ is possible, after ${times(k, "letter", "letters")}: $${word}$. ${k === best ? "Fewer are not enough." : "It can be done with fewer."}` : k ? `${times(k, "letter", "letters")}: $${word.length > 18 ? `\\dots ${word.slice(-18)}` : word}$. ${on.length} notes are still possible.` : "All four notes are possible.");
      for (const b of keys.children) if (b !== keys.lastElementChild) b.disabled = on.length === 1;
    };
    const keys = buttons([["$a$", () => add("a")], ["$b$", () => add("b")], ["Begin again", () => ((word = ""), (on = [0, 1, 2, 3]), draw())]]);
    box.append(fig, says, keys);
    draw();
  },

  cutting(box) {
    const sets = {
      blocks: { word: "aaaabbbb", cuts: [[0, 1], [0, 2], [1, 2], [1, 4], [0, 4], [2, 3]] },
      primes: { word: "10011", cuts: [[1, 3], [2, 4], [0, 2], [1, 2], [0, 4], [3, 4]] },
      third: { word: "caabb", cuts: [[0, 1]] },
    };
    let key = "blocks", cut = 0, k = 1;
    const show = el('<div class="cut"></div>'), says = line();
    const draw = () => {
      const { word, cuts } = sets[key], c = cuts[cut], w = X.repeat(word, c, k), mark = (s, cls) => (s ? `<span class="${cls}">${s}</span>` : "");
      show.innerHTML = `<p>${mark(word.slice(0, c[0]), "")}${mark(word.slice(...c), "circle")}${mark(word.slice(c[1]), "")}</p><p>${mark(word.slice(0, c[0]), "")}${mark(word.slice(...c), "circle").repeat(k)}${mark(word.slice(c[1]), "")}</p>`;
      const last = tools.children[0];
      last.disabled = cuts.length === 1;
      let s;
      if (key === "blocks") {
        const a = w.split("a").length - 1, b = w.length - a, ok = X.twoBlocks(w);
        s = `$${a}$ letters $a$ and $${b}$ letters $b$${a !== b ? "" : ok ? "" : ", but not in this order"}. ${ok ? "The machine says yes, and it is right." : "The machine says yes, and it is wrong."}`;
      } else if (key === "primes") {
        const n = X.value(w), ok = X.isPrime(n), f = X.factor(n);
        s = `This is $${n}$. ${ok ? "It is a prime number. The machine says yes, and it is right." : `${n < 2 ? "It is not a prime number." : `It is $${f} \\cdot ${n / f}$.`} The machine says yes, and it is wrong.`}`;
      } else s = `${k === 1 ? "Exactly one $c$, and as many $a$ as $b$." : k ? `There are $${k}$ letters $c$, so nothing is asked of the others.` : "There is no $c$, so nothing is asked of the others."} The machine says yes, and it is right.`;
      says.innerHTML = inline(s);
    };
    const knob = slider("Times", 0, 5, 1, k, (v) => ((k = v), draw()));
    const tools = buttons([["Another circle", () => ((cut = (cut + 1) % sets[key].cuts.length), draw())]]);
    box.append(choice([["blocks", "First $a$, then equally many $b$"], ["primes", "Prime numbers"], ["third", "A third set"]], key, (v) => ((key = v), (cut = 0), draw())), show, knob, says, tools);
    draw();
  },

  leave(box) {
    const begin = X.starts;
    let turn = 0, word = String(begin[0]), out = new Set(), why = "";
    const got = new Set(), row = el('<div class="number"></div>'), says = line(), list = el('<p class="ends"></p>');
    const draw = (focus) => {
      const end = !X.shorter(word).length;
      if (end) got.add(+word);
      row.replaceChildren(...[...word].map((d, i) => {
        const b = el(`<button type="button">${d}</button>`);
        b.setAttribute("aria-pressed", out.has(i));
        b.setAttribute("aria-label", `Digit ${i + 1}, ${d}${out.has(i) ? ", shall go" : ""}`);
        b.addEventListener("click", () => { why = ""; if (!out.delete(i)) out.add(i); draw(i); });
        return b;
      }));
      const left = [...word].filter((_, i) => !out.has(i)).join("");
      says.innerHTML = inline(why || (end ? `$${word}$ is a prime number, and no shorter one can be made of it.` : out.size ? `$${left || "\\text{Nothing}"}$ would be left.` : `$${word}$ is a prime number.`));
      list.innerHTML = got.size ? `You have ended at ${inline([...got].sort((a, b) => a - b).map((n) => `$${n}$`).join(", "))}.` : "You have not come to an end yet.";
      go.children[0].disabled = !out.size;
      if (focus !== undefined) row.children[focus]?.focus();
    };
    const go = buttons([
      ["Leave them out", () => {
        const left = [...word].filter((_, i) => !out.has(i)).join(""), n = +left;
        if (!left) why = "Then nothing is left.";
        else if (left[0] === "0") why = `$${left}$ begins with $0$.`;
        else if (!X.isPrime(n)) why = n < 2 ? `$${n}$ is not a prime number.` : `$${n} = ${X.factor(n)} \\cdot ${n / X.factor(n)}$ is not a prime number.`;
        else (word = left), (why = "");
        out = new Set();
        draw();
      }],
      ["Another prime", () => ((turn = (turn + 1) % begin.length), (word = String(begin[turn])), (out = new Set()), (why = ""), draw())],
    ]);
    box.append(row, says, go, list);
    draw();
  },
};
