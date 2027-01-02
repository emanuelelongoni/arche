// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider } from "../draw.js";
import * as X from "./math.js";

const say = (p, text) => (p.innerHTML = inline(text));
const word = (to, [x, y], text, cls = "small mid") => {
  const t = S("text", { x, y, class: cls }, to);
  t.textContent = text;
  return t;
};
const caption = (text) => el(`<figcaption>${inline(text)}</figcaption>`);

export const pieces = {
  ring(box) {
    let n = 7, k = 0;
    const svg = picture(box, "0 0 420 420", "The remainders on a circle, and where multiplying by ten leads"), says = line(), more = el('<p class="quiet"></p>');
    const draw = () => {
      svg.replaceChildren();
      const R = X.rings(n), at = (h, r = 160) => [210 + r * Math.sin((2 * Math.PI * h) / n), 210 - r * Math.cos((2 * Math.PI * h) / n)];
      k %= R.length;
      S("circle", { cx: 210, cy: 210, r: 160, class: "circle" }, svg);
      R[k].forEach((h, i) => {
        const [a, b] = [at(h), at(R[k][(i + 1) % R[k].length])], l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, e = [(b[0] - a[0]) / l, (b[1] - a[1]) / l], z = [b[0] - 9 * e[0], b[1] - 9 * e[1]];
        if (l < 2) return;
        S("line", { x1: a[0], y1: a[1], x2: z[0] - 8 * e[0], y2: z[1] - 8 * e[1], class: "way" }, svg);
        S("polygon", { points: [z, [z[0] - 14 * e[0] - 6 * e[1], z[1] - 14 * e[1] + 6 * e[0]], [z[0] - 14 * e[0] + 6 * e[1], z[1] - 14 * e[1] - 6 * e[0]]].map((q) => q.map((v) => v.toFixed(1)).join()).join(" "), class: "tip" }, svg);
      });
      for (let h = 0; h < n; h++) { const on = R[k].includes(h), [cx, cy] = at(h); S("circle", { cx, cy, r: on ? 7 : 4, class: on ? "lit" : "dim" }, svg); word(svg, at(h, 190).map((v, j) => v + 6 * j), h, on ? "tag tag--now" : "tag"); }
      const m = R[k][0];
      say(says, `$\\frac{${m}}{${n}} = 0.\\overline{${X.digits(m, n)}}$, with $${R[k].length}$ ${R[k].length === 1 ? "digit" : "digits"} in the period.`);
      say(more, R.length === 1 ? "This one ring contains all remainders that have no divisor in common with the number." : `Ring $${k + 1}$ of $${R.length}$, all of the same length.`);
    };
    box.append(says, choice([7, 11, 13, 17, 21, 27, 37].map((q) => [q, `$${q}$`]), n, (q) => ((n = q), (k = 0), draw())), buttons([["Next ring", () => (k++, draw())]]), more);
    draw();
  },

  factor(box) {
    let p = 11, k, tried;
    const says = line(), rows = el('<ol class="tries"></ol>');
    const draw = (text) => {
      rows.replaceChildren(...tried.slice(-6).map((c) => el(`<li class="${c.prime ? (c.rest === 1 ? "hit" : "") : "out"}">${inline(`$${c.q}$`)}<span>${c.prime ? inline(`$2^{${p}}$ leaves $${c.rest}$`) : "not a prime"}</span></li>`)));
      say(says, text);
    };
    const begin = () => ((k = 0), (tried = []), draw(`Is there a prime that divides $2^{${p}} - 1 = ${2 ** p - 1}$? A smallest one would be at most $${X.root(p)}$.`));
    const next = () => {
      if (tried.at(-1)?.rest === 1 && tried.at(-1).prime) return draw(`$2^{${p}} - 1 = ${tried.at(-1).q} \\cdot ${(2 ** p - 1) / tried.at(-1).q}$. It is found.`);
      if (2 * (k + 1) * p + 1 > X.root(p)) return draw(`The next candidate is larger than $${X.root(p)}$. So $2^{${p}} - 1 = ${2 ** p - 1}$ is a prime.`);
      tried.push(X.candidate(p, ++k));
      const c = tried.at(-1), n = tried.filter((x) => x.prime).length;
      draw(c.prime && c.rest === 1 ? `$${c.q}$ divides $2^{${p}} - 1$. That took $${n}$ ${n === 1 ? "trial" : "trials"}.` : `$${c.q} = ${2 * k} \\cdot ${p} + 1$ ${c.prime ? "is a prime, but does not divide" : "is not a prime and need not be tried"}. Trials so far: $${n}$.`);
    };
    box.append(says, rows, choice([11, 13, 17, 19, 23, 29, 37].map((q) => [q, `$${q}$`]), p, (q) => ((p = q), begin())), buttons([["Next candidate", next], ["Begin again", begin]]));
    begin();
  },

  lehmer(box) {
    let p = 7, at = 1;
    const says = line(), rows = el('<ol class="tries"></ol>'), P = [5, 7, 11, 13, 17, 19, 23, 31];
    const draw = () => {
      const l = X.list(p), M = 2 ** p - 1;
      rows.replaceChildren(...l.slice(Math.max(0, at - 6), at).map((s, i) => { const j = Math.max(0, at - 6) + i + 1; return el(`<li class="${j === p - 1 ? (s ? "out" : "hit") : ""}">${inline(`$s_{${j}}$`)}<span>${inline(`$${s}$`)}</span></li>`); }));
      say(says, at === p - 1 ? `Modulo $M = ${M}$ the step $p - 1 = ${p - 1}$ gives $${l[at - 1]}$. So $2^{${p}} - 1$ is ${l[at - 1] ? "not a prime" : "a prime"}.` : `Modulo $M = 2^{${p}} - 1 = ${M}$. Step $${at}$ of $${p - 1}$.`);
    };
    box.append(says, rows, choice(P.map((q) => [q, `$${q}$`]), p, (q) => ((p = q), (at = 1), draw())), buttons([["Square and take away two", () => ((at = Math.min(p - 1, at + 1)), draw())], ["To the end", () => ((at = p - 1), draw())]]));
    draw();
  },

  cat(box) {
    let N = 41, k = 0, pic = X.drawing(N), timer = null;
    const canvas = el('<canvas class="cat" width="480" height="480" role="img" aria-label="A picture of N times N points under the step"></canvas>'), says = line(), start = () => X.drawing(N);
    const draw = () => {
      const c = canvas.getContext("2d"), css = getComputedStyle(box), u = 480 / N;
      c.fillStyle = "#fff";
      c.fillRect(0, 0, 480, 480);
      c.fillStyle = css.getPropertyValue("--you").trim() || "#943a63";
      pic.forEach((v, i) => v && c.fillRect(Math.floor((i % N) * u), Math.floor(Math.floor(i / N) * u), Math.ceil(u), Math.ceil(u)));
      const home = pic.every((v, i) => v === start()[i]);
      say(says, `$${N}$ times $${N}$ points, after $${k}$ ${k === 1 ? "step" : "steps"}.${k && home ? " The picture is back." : ""}`);
    };
    const go = (n) => { for (let i = 0; i < n; i++) (pic = X.step(pic, N)), k++; draw(); };
    const back = () => {
      if (timer) return;
      let left = X.period(N) - (k % X.period(N));
      timer = setInterval(() => { go(1); if (--left <= 0 || !box.isConnected) clearInterval(timer), (timer = null); }, 60);
    };
    const begin = () => (clearInterval(timer), (timer = null), (k = 0), (pic = start()), draw());
    box.prepend(canvas);
    box.append(says, buttons([["One step", () => timer || go(1)], ["Go on until it is back", back], ["Begin again", begin]]), choice([20, 34, 41, 61, 74].map((n) => [n, `$N = ${n}$`]), N, (n) => ((N = n), begin())));
    draw();
  },

  rules(box) {
    let key = "six", x = 2, y = 5;
    const says = line(), cells = el('<div class="run"></div>');
    const draw = () => {
      const r = X.row(key, x, y, 24), at = r.findIndex((v, i) => i && i < 23 && v === x && r[i + 1] === y);
      cells.replaceChildren(...r.map((v, i) => el(`<span class="${at > 0 && i % at < 2 ? "again" : ""}">${v}</span>`)));
      say(says, at > 0 ? `This row is back after $${at}$ ${at === 1 ? "step" : "steps"}.` : "Among these $24$ numbers the first two do not come again as neighbours.");
    };
    box.append(says, cells, slider("First number", -9, 9, 1, x, (v) => ((x = v), draw())), slider("Second number", -9, 9, 1, y, (v) => ((y = v), draw())), caption("The next number is"), choice(Object.entries(X.RULES).map(([k, [t]]) => [k, t]), key, (k) => ((key = k), draw())));
    draw();
  },

  triple(box) {
    const o = [2, 3, 7], names = ["a", "b", "ab"];
    const says = line(), out = el('<div class="tables"></div>');
    const draw = () => {
      const t = X.triple(...o), M = [t.a, t.b, t.ab];
      out.replaceChildren(...M.map((A, i) => el(`<div>${inline(`$${names[i]} = \\begin{pmatrix} ${A[0]} & ${A[1]} \\\\ ${A[2]} & ${A[3]} \\end{pmatrix}$`)}<b>${inline(`order $${X.size(A, t.p)}$`)}</b></div>`)));
      say(says, `Modulo $p = ${t.p}$. The powers were calculated one after the other until $1$ or $-1$ came.`);
    };
    box.append(says, out, ...names.map((n, i) => slider(`Order of $${n}$`, 2, 9, 1, o[i], (v) => ((o[i] = v), draw()))));
    draw();
  },

  switches(box) {
    let w = "ab";
    const says = line(), table = el('<div class="rowsof"></div>');
    const draw = () => {
      const r = w ? X.back(w) : 1;
      let x = [0, 1, 0, 0, 1, 0, 1, 1, 0, 0];
      table.replaceChildren(...Array.from({ length: 6 }, (_, i) => { const e = el(`<p>${x.map((d) => `<b class="${d ? "one" : ""}">${d}</b>`).join("")}</p>`); e.setAttribute("aria-label", `After ${i} rounds: ${x.join(" ")}`); x = X.run(w, x); return e; }));
      say(says, w ? `The word is $${w}$, read from the right. All rows of ten digits are back after $${r}$ ${r === 1 ? "round" : "rounds"}.` : "Press the switches to write a word.");
    };
    const put = (s) => () => { if (w.length < 12) w = s + w; draw(); };
    box.append(says, table, caption("One row, and what becomes of it in the first five rounds. Put in front of the word:"), buttons([..."abcd"].map((s) => [s, put(s)])), buttons([["Begin again", () => ((w = ""), draw())]]));
    draw();
  },
};
