// The missing word: colour the elements of a group so that the table of colours is still a table.
import { el, inline, md, say, store } from "./kit.js";
import { buttons, head, readings, text, verdict } from "./parts.js";

const perm = (names, P) => P.map((p) => P.map((q) => P.findIndex((r) => r.every((v, i) => v === p[q[i]]))));
const S3 = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2], [0, 2, 1], [2, 1, 0]];
const SQ = [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2], [1, 0, 3, 2], [3, 2, 1, 0], [0, 3, 2, 1], [2, 1, 0, 3]];
export const GROUPS = {
  clock: { name: "A clock with six hours", names: ["0", "1", "2", "3", "4", "5"], T: [...Array(6)].map((_, i) => [...Array(6)].map((_, j) => (i + j) % 6)), all: 2 },
  three: { name: "Exchanging three things", names: ["e", "r", "r²", "s", "t", "u"], T: perm(0, S3), all: 1 },
  square: { name: "The motions of a square", names: ["e", "r", "r²", "r³", "s", "t", "u", "v"], T: perm(0, SQ), all: 4 },
};
const COL = ["#1c4fd6", "#ffb000", "#e0442e", "#12a07a", "#8b4bd1", "#0f1720", "#e58bb5", "#8a939b"];
/** For each pair of colours the set of colours that their products have. */
export const products = (T, c) => {
  const out = {};
  T.forEach((r, i) => r.forEach((v, j) => (out[`${c[i]},${c[j]}`] ??= new Set()).add(c[v])));
  return out;
};
export const fits = (T, c) => Object.values(products(T, c)).every((s) => s.size === 1);

export function word(page) {
  const S = { g: "clock", c: {}, brush: 1, found: store.get("word", {}) };
  const root = el('<article class="exp"></article>');
  page.append(root);
  root.append(
    head("word", "A missing word", "There is something that you need, and it has no name yet. You make it, and you find out what it must satisfy. *The name comes last.*"),
    text("Here is the table of a group. It is too detailed. **Paint the elements, so that you may forget which one it was and remember only its colour.** But the colours must still multiply: blue times yellow must always give the same colour.", "lead"),
  );
  const box = el('<div class="word"><section><div class="word__pick"></div><div class="word__brush"></div><div class="word__table"></div></section><section class="word__small"></section></div>');
  root.append(box);
  const after = el("<div></div>");
  root.append(after);
  const $ = (s) => box.querySelector(s);
  const colours = () => (S.c[S.g] ??= GROUPS[S.g].names.map(() => 0));
  const shape = (c) => { const m = {}; let k = 0; return c.map((x) => (m[x] ??= k++)).join(""); };
  function draw() {
    const G = GROUPS[S.g], c = colours(), used = [...new Set(c)];
    $(".word__pick").replaceChildren(buttons(Object.entries(GROUPS).map(([k, g]) => [g.name, () => { S.g = k; draw(); }, k === S.g])));
    const br = el('<div class="brush"><span>Colour</span></div>');
    COL.slice(0, 6).forEach((x, i) => {
      const b = el(`<button type="button" style="background:${x}" aria-label="colour ${i + 1}" aria-pressed="${i === S.brush}"></button>`);
      b.addEventListener("click", () => { S.brush = i; draw(); });
      br.append(b);
    });
    $(".word__brush").replaceChildren(br);
    const t = el(`<div class="gt" style="grid-template-columns:repeat(${c.length + 1},minmax(0,1fr))"><span></span></div>`);
    const paint = (i) => {
      const b = el(`<button type="button" style="background:${COL[c[i]]}" aria-label="paint ${G.names[i]}">${G.names[i]}</button>`);
      b.addEventListener("click", () => { c[i] = S.brush; draw(); });
      return b;
    };
    G.names.forEach((_, i) => t.append(paint(i)));
    G.T.forEach((r, i) => { t.append(paint(i)); r.forEach((v) => t.append(el(`<i style="background:${COL[c[v]]}">${G.names[v]}</i>`))); });
    $(".word__table").replaceChildren(t);
    const P = products(G.T, c), ok = fits(G.T, c), trivial = used.length === 1 || used.length === c.length, clash = Object.values(P).filter((s) => s.size > 1).length;
    const small = $(".word__small");
    small.replaceChildren(
      el("<h2>What the colours remember</h2>"),
      el(`<div class="gt gt--small" style="grid-template-columns:repeat(${used.length + 1},minmax(0,58px))"><span></span>${used.map((x) => `<b style="background:${COL[x]}"></b>`).join("")}${used.map((x) => `<b style="background:${COL[x]}"></b>${used.map((y) => { const s = [...P[`${x},${y}`]]; return `<i class="${s.length > 1 ? "torn" : ""}" style="background:${s.length === 1 ? COL[s[0]] : `linear-gradient(135deg,${s.map((z, k) => `${COL[z]} ${(100 * k) / s.length}% ${(100 * (k + 1)) / s.length}%`).join(",")})`}"></i>`; }).join("")}`).join("")}</div>`),
      text(trivial && ok ? (used.length === 1 ? "With one colour everything fits, and nothing is left. Click the names of some elements to paint them." : "Every element has a colour of its own. It fits, and nothing is forgotten.") : ok ? "**It fits.** Every pair of colours has one colour as its product. You have made a smaller table out of a larger one." : `It does not fit yet. ${clash === 1 ? "One product of colours has" : `${clash} products of colours have`} more than one result. *Take a torn square and see which elements disagree.*`, "answer"),
    );
    if (ok && !trivial) {
      const had = (S.found[S.g] ??= []);
      if (!had.includes(shape(c))) had.push(shape(c)), store.set("word", S.found);
    }
    small.append(el(`<ul class="tally">${Object.entries(GROUPS).map(([k, g]) => `<li>${g.name}: <b>${S.found[k]?.length ?? 0}</b> of ${g.all}</li>`).join("")}</ul>`), el("<p>These are all the paintings that fit, apart from one colour for all and a colour for each.</p>"));
    if (!after.childElementCount && Object.values(S.found).flat().length >= 3) rest();
  }
  function rest() {
    after.append(
      say("word-what", "Look at the paintings that fit. What is common to them? Which elements have the colour of the one that changes nothing? And why do three colours not fit when three things are exchanged?", "Let $N$ be the elements that have the colour of $e$.\n\n- If $x$ and $y$ are in $N$, then $xy$ has the colour of $ee = e$. So $N$ is closed. And $x^{-1}$ has the colour of $x^{-1}x = e$, for one may put $x$ in the place of $e$. So $N$ is a *subgroup*.\n- For every $g$ the element $gxg^{-1}$ has the colour of $geg^{-1} = e$. So $N$ does not care from where one looks.\n- Two elements $x$ and $y$ have the same colour exactly if $x^{-1}y$ is in $N$. So $N$ decides the whole painting, and all colours are used equally often.\n\nWith three colours for the six exchanges, $N$ would have two elements, $e$ and one exchange $s$. But seen from elsewhere $s$ is another exchange, and that is not in $N$. $\\blacksquare$", { label: "Compare" }),
      text("**Now the words.** An $N$ of this kind is called a *normal subgroup*. The small table of colours is the *quotient group* $G/N$. You did not have to accept these definitions. You know what they are for, and that nothing weaker would do.", "lead"),
      readings("Where the readings take over", [
        ["dev.grp.cosets.normal-subgroups.blocks-that-multiply", "When do blocks multiply?", "your painting, with blocks in place of colours"],
        ["dev.grp.cosets.quotient-group.cosets-form-a-group", "How do the cosets form a group?", "what can be calculated in the small table"],
        ["dev.grp.homs.kernel.which-subgroups", "Which subgroups are kernels?", "every painting that fits is a map, and the other way round"],
      ]),
    );
  }
  draw();
  root.append(verdict("What this idea is good at", `It is for the questions that begin with *what is*. A definition is an answer, and it is hard to accept an answer when one has never had the question. The first four trials had no form for this.

**What it costs.** The need must come before the word, so the student must not have seen the definition yet. Who has already read it needs another way in.`));
}
