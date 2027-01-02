// The things the reader works with. Each gets an empty <figure> and fills it.
import { inline, el, S, picture, line, buttons, choice, slider, press, focused } from "../draw.js";
import * as X from "./math.js";

const round = (n, cx, cy, r, ry = r) => X.range(n).map((i) => [cx + r * Math.sin((2 * Math.PI * i) / n), cy - ry * Math.cos((2 * Math.PI * i) / n)]);
const head = (svg, x, y, t, cls) => S("polygon", { points: [0, 2.6, -2.6].map((d) => `${x + 11 * Math.cos(t + d)},${y + 11 * Math.sin(t + d)}`).join(" "), class: `tip ${cls}` }, svg);
function arrow(svg, p, q, r, { cls = "", bend = 14, mid = [320, 180] } = {}) {
  if (p === q) {
    const t = Math.atan2(p[1] - mid[1], p[0] - mid[0]), at = (d, a) => [p[0] + d * Math.cos(t + a), p[1] + d * Math.sin(t + a)];
    const [a, b, c, d] = [at(r, -0.5), at(r + 44, -0.62), at(r + 44, 0.62), at(r + 10, 0.42)];
    S("path", { d: `M${a} C${b} ${c} ${d}`, class: `way ${cls}` }, svg);
    return head(svg, ...d, t + Math.PI + 0.1, cls);
  }
  const d = Math.hypot(q[0] - p[0], q[1] - p[1]), nx = (q[1] - p[1]) / d, ny = (p[0] - q[0]) / d;
  const c = [(p[0] + q[0]) / 2 + 2 * bend * nx, (p[1] + q[1]) / 2 + 2 * bend * ny];
  const from = Math.atan2(c[1] - p[1], c[0] - p[0]), to = Math.atan2(q[1] - c[1], q[0] - c[0]);
  const b = [q[0] - (r + 10) * Math.cos(to), q[1] - (r + 10) * Math.sin(to)];
  S("path", { d: `M${p[0] + r * Math.cos(from)},${p[1] + r * Math.sin(from)} Q${c} ${b}`, class: `way ${cls}` }, svg);
  head(svg, ...b, to, cls);
}
const word = { true: "true", false: "false", null: "?" }, kind = { true: "yes", false: "no", null: "open" };
/** A note: a round place that bears its call, with a ring round it if it complains. */
const note = (svg, [x, y], r, call, name, bad) => {
  const g = S("g", { class: `note ${kind[call]}${bad ? " bad" : ""}` }, svg);
  if (bad) S("circle", { cx: x, cy: y, r: r + 7, class: "cry" }, g);
  S("circle", { cx: x, cy: y, r }, g);
  S("text", { x, y: y - 9, class: "name" }, g).textContent = name;
  S("text", { x, y: y + 11 }, g).textContent = word[call];
  return g;
};
const keep = (box, draw) => {
  const old = focused(box)?.dataset?.key;
  draw();
  if (old !== undefined) box.querySelector(`[data-key="${old}"]`)?.focus();
};
const turn = (c) => (c === null ? true : c ? false : null);
const letters = "ABCDEFGH";

export const pieces = {
  ring(box) {
    let n = 5, says, call;
    const fig = el('<div class="net"></div>'), svg = picture(fig, "0 0 640 370", "Notes in a ring"), tell = line(), words = el('<div class="words"></div>');
    const fresh = (k) => ((n = k), (says = Array(n).fill(false)), (call = Array(n).fill(true)), draw());
    const draw = () => {
      svg.replaceChildren();
      const at = round(n, 320, 185, 205, 135), bad = X.range(n).filter((i) => !X.agrees(says, call, i));
      at.forEach((p, i) => arrow(svg, p, at[(i + 1) % n], 32, { mid: [320, 185] }));
      at.forEach((p, i) => {
        const g = note(svg, p, 32, call[i], letters[i], bad.includes(i));
        g.dataset.key = `n${i}`;
        press(g, `Note ${letters[i]}, called ${call[i]}`, () => ((call[i] = !call[i]), keep(box, draw)));
      });
      const old = focused(box)?.dataset?.key;
      words.replaceChildren(...says.map((s, i) => {
        const b = el(`<button type="button"><b>${letters[i]}</b> The next note is ${s ? "true" : "false"}.</button>`);
        b.dataset.key = `w${i}`;
        b.addEventListener("click", () => ((says[i] = !says[i]), draw()));
        return b;
      }));
      if (old?.[0] === "w") box.querySelector(`[data-key="${old}"]`)?.focus();
      const odd = says.filter((s) => !s).length % 2;
      tell.innerHTML = bad.length ? inline(bad.length === 1 ? `Only ${letters[bad[0]]} complains.` : `$${bad.length}$ notes complain: ${bad.map((i) => letters[i]).join(", ")}.`) : inline(`**This fits.** Nobody complains.${odd ? "" : " There is exactly one other fit."}`);
    };
    box.append(choice([3, 4, 5, 6].map((k) => [k, `$${k}$ notes`]), n, fresh), fig, tell, el("<figcaption>What is written on them</figcaption>"), words);
    fresh(5);
  },

  notes(box) {
    let k = 0, call;
    const fig = el('<div class="net"></div>'), svg = picture(fig, "0 0 640 360", "Notes with arrows to those on their lists"), tell = line();
    const fresh = () => ((call = X.riddles[k].map(() => null)), draw());
    const draw = () => {
      svg.replaceChildren();
      const list = X.riddles[k], n = list.length, at = round(n, 320, 180, 210, 135), bad = X.range(n).filter((i) => X.rightly(list, call, i) === false);
      list.forEach((l, i) => l.forEach((j) => arrow(svg, at[i], at[j], 32)));
      at.forEach((p, i) => {
        const g = note(svg, p, 32, call[i], letters[i], bad.includes(i));
        g.dataset.key = i;
        press(g, `Note ${letters[i]}, its list: ${list[i].map((j) => letters[j]).join(", ") || "empty"}, called ${word[call[i]]}`, () => ((call[i] = turn(call[i])), keep(box, draw)));
      });
      const open = call.filter((c) => c === null).length;
      tell.innerHTML = inline(bad.length ? `${bad.map((i) => letters[i]).join(", ")} ${bad.length === 1 ? "complains" : "complain"}.` : open === n ? "An arrow leads from each note to those that it calls false." : open ? "So far nobody complains." : "**This fits.**");
    };
    box.append(choice(X.riddles.map((_, i) => [i, `Collection $${i + 1}$`]), k, (v) => ((k = v), fresh())), fig, tell, buttons([["Take all calls back", fresh]]));
    fresh();
  },

  piles(box) {
    const games = { a: [1, 2, 3], b: [1, 2], c: [1, 3, 4], d: [2, 3] }, N = 15;
    let key = "a", call;
    const row = el('<div class="cards"></div>'), tell = line();
    const cells = X.range(N + 1).map((i) => {
      const b = el(`<button type="button"><small>${i}</small><b></b></button>`);
      b.addEventListener("click", () => ((call[i] = turn(call[i])), draw()));
      row.append(b);
      return b;
    });
    const fresh = () => ((call = Array(N + 1).fill(null)), draw());
    const draw = () => {
      const list = X.piles(N, games[key]), bad = X.range(N + 1).filter((i) => X.rightly(list, call, i) === false);
      cells.forEach((b, i) => {
        b.className = `${kind[call[i]]}${bad.includes(i) ? " bad" : ""}`;
        b.querySelector("b").textContent = word[call[i]];
      });
      const open = call.filter((c) => c === null).length;
      tell.innerHTML = inline(bad.length ? `${bad.length === 1 ? "The note" : "The notes"} $${bad.join("$, $")}$ ${bad.length === 1 ? "complains" : "complain"}.` : open === 0 ? "**All fit.** Whoever has to move from a pile with a true note loses against good play." : open === N + 1 ? "No note has been called anything yet." : "So far nobody complains.");
    };
    box.append(el("<figcaption>One may take away</figcaption>"), choice([["a", "$1$, $2$ or $3$"], ["b", "$1$ or $2$"], ["c", "$1$, $3$ or $4$"], ["d", "$2$ or $3$"]], key, (v) => ((key = v), fresh())), row, tell, buttons([["Take all calls back", fresh]]));
    fresh();
  },

  later(box) {
    const N = 8;
    let far = "none", call = Array(N).fill(true);
    const row = el('<div class="cards eight"></div>'), tell = line();
    const cells = X.range(N).map((i) => {
      const b = el(`<button type="button"><small>${i}</small><b></b></button>`);
      b.addEventListener("click", () => ((call[i] = !call[i]), draw()));
      row.append(b);
      return b;
    });
    const draw = () => {
      const should = X.range(N).map((i) => far === "none" && call.slice(i + 1).every((c) => !c)), bad = X.range(N).filter((i) => call[i] !== should[i]);
      cells.forEach((b, i) => ((b.className = `${kind[call[i]]}${bad.includes(i) ? " bad" : ""}`), (b.querySelector("b").textContent = word[call[i]])));
      tell.innerHTML = inline(
        bad.length ? `${bad.length === 1 ? "The note" : "The notes"} $${bad.join("$, $")}$ ${bad.length === 1 ? "complains" : "complain"}.`
          : far === "none" ? `The drawn ones are satisfied. But far out the note $${N}$ is called false, and all after it are false too. So it is right, and it complains.`
          : "The drawn ones are satisfied. But take one far out that is called true. All after it must be false. Then the very next one is right, and it complains.");
    };
    box.append(row, el("<figcaption>All those that are not drawn any more</figcaption>"), choice([["none", "are false"], ["some", "are not all false"]], far, (v) => ((far = v), draw())), tell);
    draw();
  },

  ground(box) {
    let key = "a", call, step, still;
    const fig = el('<div class="net"></div>'), svg = picture(fig, "0 0 640 400", "Notes that get their calls step by step"), tell = line();
    const fresh = () => ((call = X.nets[key].map(() => null)), (step = 0), (still = false), draw());
    const draw = () => {
      svg.replaceChildren();
      const list = X.nets[key], n = list.length, at = round(n, 320, 205, 215, 145);
      list.forEach((l, i) => l.forEach((j) => arrow(svg, at[i], at[j], 32, { mid: [320, 205] })));
      at.forEach((p, i) => note(svg, p, 32, call[i], letters[i], false));
      const open = X.range(n).filter((i) => call[i] === null).map((i) => letters[i]), f = X.fits(list).length;
      tell.innerHTML = inline(step === 0 ? "Nothing has been called anything." : !still ? `After step $${step}$. ${open.length ? "Perhaps more follows." : "Everything is decided."}` : open.length ? `Nothing more follows. ${open.join(", ")} ${open.length === 1 ? "has" : "have"} no ground. There ${f === 0 ? "is no fit" : f === 1 ? "is one fit" : `are $${f}$ fits`}.` : "Everything is decided.");
      more.children[0].disabled = still || !open.length;
    };
    const more = buttons([["One step", () => {
      const next = X.careful(X.nets[key], call);
      if (next.every((c, i) => c === call[i])) still = true;
      else (call = next), step++;
      draw();
    }], ["From the start", fresh]]);
    box.append(choice([["a", "First net"], ["b", "Second net"], ["c", "Third net"]], key, (v) => ((key = v), fresh())), fig, tell, more);
    fresh();
  },

  quote(box) {
    const list = {
      a: ["has five words", "These are three words. So the sentence is false."],
      b: ["is written in English", "These words are English. So the sentence is true."],
      c: ["has more than ten letters, all told", "There are more than ten. So the sentence is true."],
      d: ["gives a false sentence when it stands after its own quotation", "Put these words after their own quotation, as they say. What comes out is the sentence that stands above. It says of itself that it is false."],
      e: ["gives a sentence with more than twenty words when it stands after its own quotation", "It speaks about itself, and it counts itself. It has $30$ words. So it is true."],
    };
    let key = "a";
    const out = el('<blockquote class="quoted"></blockquote>'), tell = line();
    const draw = () => ((out.textContent = `“${list[key][0]}” ${list[key][0]}.`), (tell.innerHTML = inline(list[key][1])));
    box.append(el("<figcaption>Some words, put after their own quotation</figcaption>"), choice(Object.entries(list).map(([k, [s]]) => [k, s]), key, (v) => ((key = v), draw())), out, tell);
    draw();
  },

  degrees(box) {
    let n = 3, d;
    const fig = el('<div class="net"></div>'), svg = picture(fig, "0 0 640 300", "A ring of notes with degrees"), tell = line(), pulls = el('<div class="pulls"></div>');
    const fresh = (k) => {
      (n = k), (d = X.range(n).map((i) => (i === 0 ? 0.8 : 0.3)));
      pulls.replaceChildren(...X.range(n).map((i) => slider(letters[i], 0, 1, 0.05, d[i], (v) => ((d[i] = v), draw()))));
      draw();
    };
    const draw = () => {
      svg.replaceChildren();
      const list = X.range(n).map((i) => [(i + 1) % n]), at = round(n, 320, 155, 190, 105), bad = X.range(n).filter((i) => Math.abs(d[i] - X.degree(list, d, i)) > 1e-9);
      at.forEach((p, i) => n > 1 ? arrow(svg, p, at[(i + 1) % n], 32, { mid: [320, 155] }) : arrow(svg, p, p, 32, { mid: [320, 155] }));
      at.forEach(([x, y], i) => {
        const g = S("g", { class: `note open${bad.includes(i) ? " bad" : ""}` }, svg);
        if (bad.includes(i)) S("circle", { cx: x, cy: y, r: 39, class: "cry" }, g);
        S("circle", { cx: x, cy: y, r: 32 }, g);
        S("circle", { cx: x, cy: y, r: 32 * Math.sqrt(d[i]), class: "fill" }, g);
        S("text", { x, y: y + 1, class: d[i] > 0.45 ? "light" : "" }, g).textContent = d[i].toFixed(2).replace(/0$/, "");
      });
      tell.innerHTML = inline(bad.length ? `${bad.map((i) => letters[i]).join(", ")} ${bad.length === 1 ? "does" : "do"} not agree with what the next one has.` : `**This fits.** ${n % 2 ? "There is no other way." : "There are many others."}`);
    };
    box.append(choice([[1, "The liar"], [3, "Ring of $3$"], [4, "Ring of $4$"]], n, fresh), fig, tell, pulls);
    fresh(3);
  },
};
