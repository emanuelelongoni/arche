// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, group } from "../draw.js";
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
const push = (node, label, act) => (press(node, label, act), node);
const round = (cx, cy, r, i, n) => [cx + r * Math.sin((2 * Math.PI * i) / n), cy - r * Math.cos((2 * Math.PI * i) / n)];
const many = (n, one, more) => `$${n}$ ${n === 1 ? one : more}`;

export const pieces = {
  wheels(box) {
    let m = 4, n = 6, k = 0;
    const says = line(), table = el('<div class="settings" role="img"></div>');
    const draw = () => {
      const met = new Map(X.settings(m, n).slice(0, k + 1).map((s, i) => [s.join(), i])), now = `${k % m},${k % n}`;
      table.style.gridTemplateColumns = `repeat(${n},minmax(0,1fr))`;
      table.setAttribute("aria-label", `${m} rows and ${n} columns, ${met.size} fields met`);
      table.replaceChildren(...Array.from({ length: 9 * n }, (_, i) => {
        const [a, b] = [Math.floor(i / n), i % n], key = `${a},${b}`;
        return el(`<i class="${a >= m ? "none" : key === now ? "now" : met.has(key) ? "met" : ""}"></i>`);
      }));
      say(says, `The wheels show $${k % m}$ and $${k % n}$. Met so far: $${met.size}$ of $${m * n}$ settings.${k && !(k % m) && !(k % n) ? " The lock is back." : ""}`);
    };
    const size = (f) => (v) => (f(v), (k = 0), draw());
    box.append(says, table, buttons([["Press the button", () => (k++, draw())], ["Go round", () => ((k = X.settings(m, n).length), draw())]]), slider("Places of the first wheel", 2, 9, 1, m, size((v) => (m = v))), slider("Places of the second wheel", 2, 9, 1, n, size((v) => (n = v))));
    draw();
  },

  tones(box) {
    const NAMES = ["C", "C♯", "D", "D♯", "E", "F", "F♯", "G", "G♯", "A", "A♯", "B"], on = new Set([0, 2, 3, 5, 7, 8, 11]);
    const svg = used(box, "0 0 840 400", "The twelve tones on two rings, in the order of the keys and in the order of fifths"), says = line(), more = el('<p class="quiet"></p>');
    const spots = [1, 7].map((step, side) => {
      const cx = side ? 630 : 210;
      S("circle", { cx, cy: 185, r: 150, class: "ring" }, svg);
      word(svg, [cx, 192], side ? "by fifths" : "by keys", "tag");
      return NAMES.map((_, i) => {
        const t = (i * step) % 12, [x, y] = round(cx, 185, 150, i, 12), g = group(svg);
        const c = S("circle", { cx: x, cy: y, r: 28, class: "tone" }, g), w = word(g, [x, y + 7], NAMES[t], "tag");
        return push(Object.assign(g, { t, c, w }), `${NAMES[t]}, ${side ? "by fifths" : "by keys"}`, () => (on.has(t) ? on.delete(t) : on.add(t), draw()));
      });
    }).flat();
    const draw = () => {
      spots.forEach((g) => { const a = on.has(g.t); g.setAttribute("aria-pressed", a); g.c.setAttribute("class", `tone${a ? " tone--on" : ""}`); g.w.setAttribute("class", `tag${a ? " tag--light" : ""}`); });
      const g = X.gaps(on, 12), s = new Set(g).size;
      say(says, g.length ? `${many(on.size, "tone", "tones")}. Steps by keys: $${g.join(", ")}$.` : `${many(on.size, "tone", "tones")}.`);
      say(more, g.length ? `Different steps: $${s}$.` : "");
    };
    box.append(says, more, buttons([["Take all away", () => (on.clear(), draw())]]));
    draw();
  },

  ruler(box) {
    let p = 13, s = 0;
    const svg = used(box, "0 0 440 440", "Two rings of numbers, one inside the other"), says = line(), body = group(svg), turn = slider("Turn the inner ring", 0, 11, 1, 0, (v) => ((s = v), draw())), input = turn.querySelector("input");
    const draw = () => {
      const r = X.powers(X.ROOT[p], p), n = r.length;
      body.replaceChildren();
      for (const q of [212, 162, 112]) S("circle", { cx: 220, cy: 220, r: q, class: "ring" }, body);
      r.forEach((v, i) => {
        const [x, y] = round(220, 220, 187, i, n), [u, w] = round(220, 220, 137, i + s, n);
        word(body, [x, y + 7], v, "tag");
        if (!i) S("circle", { cx: u, cy: w, r: 21, class: "tone tone--on" }, body);
        word(body, [u, w + 7], v, i ? "tag tag--you" : "tag tag--light");
      });
      word(body, [220, 227], `modulo ${p}`, "tag");
      say(says, `The $1$ of the inner ring stands under $${r[s]}$.`);
    };
    box.append(says, turn, choice([11, 13, 17, 19].map((q) => [q, `$${q}$`]), p, (q) => ((p = q), (s = 0), (input.max = q - 2), (input.value = 0), draw())));
    draw();
  },

  pings(box) {
    let key = "up", dx = 0, dy = 0;
    const svg = used(box, "0 0 420 420", "A row of ten tones and its shifted copy"), says = line(), body = group(svg);
    for (let i = 0; i <= 10; i++) S("path", { d: `M${10 + 40 * i} 10V410M10 ${10 + 40 * i}H410`, class: "mesh" }, svg);
    svg.append(body);
    const draw = () => {
      const t = X.TONES[key], at = (i, y) => [30 + 40 * i, 430 - 40 * y];
      body.replaceChildren();
      t.forEach((y, i) => { const [cx, cy] = at(i, y); S("circle", { cx, cy, r: 14, class: "tone" }, body); });
      t.forEach((y, i) => {
        const [cx, cy] = at(i + dx, y + dy);
        if (cx > 10 && cx < 410 && cy > 10 && cy < 410) S("circle", { cx, cy, r: 8, class: t[i + dx] === y + dy ? "copy copy--hit" : "copy" }, body);
      });
      say(says, dx || dy ? `Shifted by $${dx}$ to the right and $${dy}$ up: ${many(X.meet(t, dx, dy), "tone agrees", "tones agree")}.` : "Not shifted: all $10$ tones agree.");
    };
    box.append(says, slider("To the right", -9, 9, 1, 0, (v) => ((dx = v), draw())), slider("Up", -9, 9, 1, 0, (v) => ((dy = v), draw())), choice([["up", "one step up each time"], ["three", "three steps up, modulo $11$"], ["powers", "powers of $2$, modulo $11$"]], key, (k) => ((key = k), draw())));
    draw();
  },

  trick(box) {
    let at = 0, open = 0;
    const says = line(), hand = el('<div class="hand"></div>');
    const draw = () => {
      hand.replaceChildren(...Array.from({ length: 5 }, (_, j) => { const [suit, v, red] = X.card(X.window((at + j) % 31)); return el(`<span class="${red ? "red" : "black"}${j < open ? " open" : ""}" aria-label="${red ? "red" : "black"}${j < open ? `, ${v} ${suit}` : ""}">${j < open ? `${v}${suit}` : ""}</span>`); }));
      say(says, open ? `As digits the five colours are $${X.window(at).join("")}$.` : "Five cards are taken. Only their colours are told.");
    };
    box.append(says, hand, buttons([["Cut the pack", () => ((at = (at + 1 + Math.floor(Math.random() * 30)) % 31), (open = 0), draw())], ["Turn one card over", () => ((open = Math.min(5, open + 1)), draw())]]),
      caption("A key: the first digit gives the colour. The second gives the suit: $11$ is ♥, $10$ is ♦, $01$ is ♠, $00$ is ♣. The last three give the value from A to $8$ in fours, twos and ones, where $000$ stands for $8$."));
    draw();
  },

  register(box) {
    const c = [1, 0, 0, 0, 0];
    const says = line(), cells = el('<div class="cells"></div>'), list = el('<div class="words"></div>');
    const keys = c.map((_, i) => { const b = el(`<button type="button">${i + 1}</button>`); if (!i) b.disabled = true; b.addEventListener("click", () => ((c[i] = 1 - c[i]), draw())); cells.append(b); return b; });
    const draw = () => {
      keys.forEach((b, i) => (b.setAttribute("aria-pressed", !!c[i]), b.setAttribute("aria-label", `Cell ${i + 1}`)));
      const w = X.words(c);
      list.replaceChildren(...Array.from({ length: 31 }, (_, i) => el(`<span class="${w[i] ? "met" : ""}">${w[i] ? w[i].join("") : ""}</span>`)));
      say(says, `The new digit is the sum of ${c.some((v, i) => i && v) ? "the cells" : "the cell"} $${c.flatMap((v, i) => (v ? [i + 1] : [])).join(", ")}$. Words met before $10000$ comes again: $${w.length}$.`);
    };
    box.append(says, cells, list);
    draw();
  },

  shares(box) {
    let n = 12, d = 2, done = [];
    const svg = used(box, "0 0 420 420", "The hours of a clock"), says = line(), body = group(svg), steps = el('<div class="steps"></div>');
    const owner = () => { const o = Array(n).fill(-1); done.forEach(([a, e], i) => X.share(a, e, n).forEach((x) => (o[x] = i))); return o; };
    let note = "";
    const draw = () => {
      const o = owner();
      body.replaceChildren();
      S("circle", { cx: 210, cy: 210, r: 165, class: "ring" }, body);
      o.forEach((k, i) => {
        const [x, y] = round(210, 210, 165, i, n), g = group(body);
        S("circle", { cx: x, cy: y, r: n > 12 ? 19 : 26, class: k < 0 ? "tone" : `tone part--${k % 8}` }, g);
        word(g, [x, y + 6], i, `tag${k < 0 ? "" : " tag--light"}`);
        push(g, `Place ${i}`, () => { const s = X.share(i, d, n); if (s.some((q) => o[q] >= 0)) note = " That share is not free."; else (note = ""), done.push([i, d]); draw(); });
      });
      const free = o.filter((k) => k < 0).length, used = done.map(([, e]) => e);
      say(says, `${done.length ? `Steps used: $${used.join(", ")}$.` : "No share yet."} Free places: $${free}$.${note}`);
    };
    const offer = () => { d = 2; steps.replaceChildren(choice([2, 3, 4, 6, 8, 12, 24].filter((e) => n % e === 0).map((e) => [e, `$${e}$`]), d, (e) => ((d = e), (note = ""), draw()))); };
    offer();
    box.append(says, caption("Step"), steps, buttons([["Take the last share back", () => (done.pop(), (note = ""), draw())]]), caption("Hours"), choice([12, 24].map((q) => [q, `$${q}$`]), n, (q) => ((n = q), (done = []), (note = ""), offer(), draw())));
    draw();
  },

  leaves(box) {
    let a = 1000, N = 90;
    const svg = used(box, "0 0 420 420", "Leaves round a centre, each turned by the same angle"), says = line(), body = group(svg);
    const draw = () => {
      body.replaceChildren();
      for (let i = 0; i < N; i++) {
        const r = 13 * Math.sqrt(N - i - 0.5) * Math.sqrt(230 / N), t = (((i * a) % 3600) * Math.PI) / 1800;
        S("circle", { cx: (210 + r * Math.sin(t)).toFixed(1), cy: (210 - r * Math.cos(t)).toFixed(1), r: 6.5, class: "leaf" }, body);
      }
      const d = X.directions(a, N).length;
      say(says, `$${(a / 10).toFixed(1)}$ degrees. The $${N}$ leaves have $${d}$ ${d === 1 ? "direction" : "different directions"}. Lengths of the gaps between these: $${X.lengths(a, N).length}$.`);
    };
    box.append(says, slider("Angle", 900, 1800, 1, a, (v) => ((a = v), draw())), slider("Number of leaves", 2, 230, 1, N, (v) => ((N = v), draw())));
    draw();
  },
};
