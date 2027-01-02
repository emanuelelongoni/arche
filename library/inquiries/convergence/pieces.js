// The things the reader works with. Each gets an empty <figure> and fills it.
import { el, S, inline, picture, line, buttons, choice, slider } from "../draw.js";
import * as X from "./math.js";

const side = (...nodes) => {
  const d = el('<div class="side"></div>');
  d.append(...nodes);
  return d;
};
const seg = (parent, x1, y1, x2, y2, cls) => S("line", { x1, y1, x2, y2, class: cls }, parent);
const word = (parent, x, y, text, cls = "small") => {
  const t = S("text", { x, y, class: cls }, parent);
  t.textContent = text;
  return t;
};
const many = (n, one, more) => `${n} ${n === 1 ? one : more}`;

export const pieces = {
  phones(box) {
    let rule = "add", s = X.fresh(), moved = null;
    const says = line(), row = el('<ol class="phones__row"></ol>');
    const draw = () => {
      row.replaceChildren(...X.shown(s).map((n, i) => {
        const li = el(`<li class="${moved === i ? "phones__now" : ""}"><span>${X.names[i]}</span><b>${n}</b></li>`);
        li.append(buttons([["Buy an apple", () => (X.buy(s, i), (moved = i), draw())], ...[1, 2].map((d) => (i + d) % 3).sort().map((to) => [`Send to ${X.names[to]}`, () => (X.send(s, rule, i, to), (moved = to), draw())])]));
        return li;
      }));
      const same = new Set(X.shown(s)).size === 1;
      says.textContent = `${many(s.bought, "apple has", "apples have")} been bought. ${!s.bought ? "Nobody has sent anything." : same ? `All three phones show ${X.shown(s)[0]}.` : "The phones do not show the same."}`;
    };
    const again = () => ((s = X.fresh()), (moved = null), draw());
    box.append(
      choice([["add", "They add"], ["other", "Another rule"]], "add", (v) => ((rule = v), again())),
      row, says,
      buttons([["The last message arrives once more", () => s.last && (X.deliver(s, rule, s.last), (moved = s.last.to), draw())], ["Begin again", again]]),
    );
    draw();
  },

  share(box) {
    let u = 0;
    const svg = picture(box, "0 0 760 300", "The share of the numbers up to n that begin with the digit one"), says = line();
    const px = (v) => 60 + 670 * v, py = (v) => 250 - 210 * v;
    for (let k = 0; k <= 5; k++) seg(svg, px(k / 5), 40, px(k / 5), 250, "share__tick"), word(svg, Math.min(px(k / 5), 700), 282, ["1", "10", "100", "1000", "10 000", "100 000"][k], "share__num");
    seg(svg, 60, 250, 730, 250, "share__line");
    for (const [v, t] of [[0, "0"], [0.5, "½"]]) word(svg, 44, py(v) + 6, t, "share__num share__num--end"), seg(svg, 60, py(v), 730, py(v), "share__tick");
    const path = S("path", { class: "share__curve" }, svg), dot = S("circle", { r: 9, class: "share__dot" }, svg);
    const draw = () => {
      const n = X.placed(u), at = (m) => px(Math.log10(m) / 5), pts = [];
      let last = 0;
      for (let i = 0; i <= 500; i++) { const m = X.placed(i / 500); if (m !== last && m <= n) pts.push(m); last = m; }
      for (const k of [1, 10, 100, 1000, 1e4]) for (const m of [10 * k - 1, 2 * k - 1]) if (m >= 1 && m <= n) pts.push(m);
      path.setAttribute("d", pts.sort((a, b) => a - b).map((m, i) => `${i ? "L" : "M"}${at(m).toFixed(1)} ${py(X.share(m)).toFixed(1)}`).join(""));
      dot.setAttribute("cx", at(n));
      dot.setAttribute("cy", py(X.share(n)));
      says.textContent = `Of the numbers from 1 to ${n} exactly ${many(X.ones(n), "begins", "begin")} with the digit 1. That is a share of ${X.share(n).toFixed(4)}.`;
    };
    const s = slider("Up to", 0, 500, 1, 0, (v) => ((u = v / 500), draw()));
    const to = (v) => () => ((u = Math.log10(v) / 5), (s.querySelector("input").value = Math.round(u * 500)), draw());
    box.append(says, s, buttons([9, 19, 99, 199, 999, 1999].map((v) => [String(v), to(v)])));
    draw();
  },

  vote(box) {
    let said = X.sets.map(() => null);
    const says = line(), list = el('<ul class="vote__list"></ul>');
    const rows = X.sets.map(([name], i) => {
      const li = el(`<li><span>${name}</span></li>`), b = buttons([["Strong", () => set(i, 1)], ["Not strong", () => set(i, 0)]]);
      [...b.children].forEach((x, k) => x.setAttribute("aria-label", `${name}: ${k ? "not strong" : "strong"}`));
      li.append(b);
      list.append(li);
      return b;
    });
    const set = (i, v) => ((said[i] = said[i] === v ? null : v), draw());
    const draw = () => {
      rows.forEach((b, i) => [...b.children].forEach((x, k) => x.setAttribute("aria-pressed", said[i] === 1 - k)));
      const n = said.filter((v) => v !== null).length, ok = X.fits(said);
      const no = ok ? said.map((v, i) => (v === null && X.left(said, i).length === 1 ? i : -1)).filter((i) => i >= 0) : [];
      says.textContent = !n ? "You have not said anything yet." : !ok ? "These answers do not fit together. At most finitely many numbers obey all of them, and no finite set is strong. Take one back." : n === X.sets.length ? "All answers fit together." : `Your answers fit together. ${no.length ? `For ${many(no.length, "other set", "other sets")} you have no choice any more.` : "For every other set you can still choose."}`;
    };
    box.append(list, says, buttons([["Begin again", () => ((said = said.map(() => null)), draw())]]));
    draw();
  },

  draw(box) {
    let a = 3, b = 3, got = null, seed = 1;
    const svg = picture(box, "0 0 760 320", "All pairs of numbers, and the part in which Ada has the smaller one"), says = line();
    const draw = () => {
      svg.replaceChildren();
      const A = 10 ** a, B = 10 ** b, x0 = 200, w = 360, y1 = 270, h = 240;
      S("rect", { x: x0, y: y1 - h, width: w, height: h, class: "draw__ada" }, svg);
      // the line m = n in the square that holds all pairs
      const u = Math.min(1, B / A), v = Math.min(1, A / B);
      S("path", { d: `M${x0} ${y1}L${x0 + w * u} ${y1 - h * v}${A >= B ? "" : `L${x0 + w} ${y1 - h}`}L${x0} ${y1 - h}Z`, class: "draw__ben" }, svg);
      S("rect", { x: x0, y: y1 - h, width: w, height: h, class: "draw__edge" }, svg);
      word(svg, x0 + w / 2, 304, `Ada, up to ${A.toLocaleString("en").replace(/,/g, " ")}`, "draw__num");
      word(svg, x0 - 14, 150, "Ben, up to", "draw__num draw__num--end");
      word(svg, x0 - 14, 178, B.toLocaleString("en").replace(/,/g, " "), "draw__num draw__num--end");
      says.textContent = got ? `Of 1000 rounds Ada has won ${got.ada} and Ben ${got.ben}.${got.same ? ` Equal numbers: ${got.same}.` : ""}` : "Dark are the pairs with which Ben wins, light those with which Ada wins.";
    };
    const set = (f) => (v) => (f(v), (got = null), draw());
    box.append(says, side(slider("Ada's bound", 1, 6, 1, a, set((v) => (a = v))), slider("Ben's bound", 1, 6, 1, b, set((v) => (b = v)))), buttons([["Draw 1000 times", () => ((got = X.rounds(10 ** a, 10 ** b, 1000, X.dice(seed++))), draw())]]));
    draw();
  },

  sums(box) {
    let which = "parity", xs = [];
    const says = line(), cells = el('<ol class="sums__cells"></ol>'), list = el('<ol class="sums__list"></ol>');
    const nodes = X.range(100, 1).map((n) => {
      const li = el("<li></li>"), b = el(`<button type="button">${n}</button>`);
      b.addEventListener("click", () => ((xs = xs.includes(n) ? xs.filter((x) => x !== n) : xs.length < 4 ? [...xs, n].sort((p, q) => p - q) : xs), draw()));
      li.append(b);
      cells.append(li);
      return b;
    });
    const draw = () => {
      const f = X.colourings[which][1];
      nodes.forEach((b, i) => {
        b.className = f(i + 1) ? "sums__dark" : "sums__light";
        b.setAttribute("aria-pressed", xs.includes(i + 1));
        b.setAttribute("aria-label", `${i + 1}, ${f(i + 1) ? "dark" : "light"}`);
      });
      const all = X.sums(xs);
      list.replaceChildren(...all.map((s) => el(`<li class="${f(X.total(s)) ? "sums__dark" : "sums__light"}">${s.join(" + ")}${s.length > 1 ? ` = ${X.total(s)}` : ""}</li>`)));
      const dark = all.filter((s) => f(X.total(s))).length;
      says.textContent = !xs.length ? "Choose numbers by pressing them, at most four." : X.oneColour(f, xs) ? `${xs.length === 4 ? "Done. All fifteen sums are" : `So far everything is`} ${dark ? "dark" : "light"}.` : `Dark: ${dark}. Light: ${all.length - dark}.`;
    };
    box.append(choice(Object.entries(X.colourings).map(([k, [t]]) => [k, t]), which, (v) => ((which = v), (xs = []), draw())), cells, says, list, buttons([["Begin again", () => ((xs = []), draw())]]));
    draw();
  },

  field(box) {
    let w = "up", k = 0, cut = false;
    const COLS = 12, ROWS = 9;
    const svg = picture(box, "0 0 760 400", "A field of posts in columns, a light, a walker and a region near the light"), says = line();
    const at = ([c, h]) => [40 + (c - 1) * 50, 350 - (h - 1) * 36], inside = ([c, h]) => c <= COLS && h <= ROWS;
    const draw = () => {
      svg.replaceChildren();
      const [, step, gone] = X.walkers[w];
      for (const c of X.range(COLS, 1)) for (const h of X.range(ROWS, 1)) {
        const [x, y] = at([c, h]), off = cut && gone([c, h]);
        S("circle", { cx: x, cy: y, r: 8, class: off ? "field__gone" : cut ? "field__kept" : "field__post" }, svg);
      }
      for (const c of [1, 6, 12]) word(svg, at([c, 1])[0], 388, String(c), "field__num");
      for (const c of X.range(COLS, 1)) word(svg, at([c, 1])[0], 42, "⋮", "field__num");
      word(svg, 640, 200, "…", "field__num");
      S("circle", { cx: 685, cy: 50, r: 22, class: "field__light" }, svg);
      word(svg, 685, 102, "the light", "field__num");
      const went = X.range(k + 1).map(step).filter(inside);
      if (went.length > 1) S("path", { d: went.map((p, i) => `${i ? "L" : "M"}${at(p).join(" ")}`).join(""), class: "field__way" }, svg);
      const now = step(k);
      if (inside(now)) { const [x, y] = at(now); S("circle", { cx: x, cy: y, r: 14, class: "field__walker" }, svg); }
      says.textContent = cut
        ? { up: "The whole column 4 is taken away. All later columns are complete, and the walker is never inside.", low: "In each column one post is taken away. The walker is never inside.", slope: "In each column one post is taken away. The walker is never inside.", all: "The whole column 1 is taken away. All later columns are complete. The walker comes back to column 1 again and again, and is then outside." }[w]
        : inside(now) ? `After ${many(k, "step", "steps")} the walker is at the post ${now[1]} of the column ${now[0]}.` : `After ${k} steps the walker is outside the picture, at the post ${now[1]} of the column ${now[0]}.`;
    };
    const s = slider("Steps", 0, 40, 1, 0, (v) => ((k = v), draw()));
    const off = el('<div class="buttons"><button type="button" aria-pressed="false">Take posts away</button></div>'), b = off.firstElementChild;
    b.addEventListener("click", () => ((cut = !cut), b.setAttribute("aria-pressed", cut), draw()));
    box.append(choice(Object.entries(X.walkers).map(([id, [t]]) => [id, t]), w, (v) => ((w = v), draw())), says, s, off);
    draw();
  },
};
