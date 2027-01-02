// The sentence: "When may two limits be exchanged?" One sentence, broken by examples and mended, three times.
import { calm, el, foot, inline, ledger, md, say, tex } from "./kit.js";

/* Specimens for the first two rounds: a sequence of functions on an interval, its slopes and its limit. */
const FUN = {
  power: { name: "$x^n$", from: 0, to: 1, f: (n, x) => x ** n, lim: (x) => (x < 1 ? 0 : 1), jump: [[1, 0, 1]] },
  flat: { name: "$\\frac{x}{n}$", from: 0, to: 1, f: (n, x) => x / n, lim: () => 0 },
  tent: { name: "a tent that moves to the left", from: 0, to: 1, f: (n, x) => Math.max(0, 1 - Math.abs((n + 1) * x - 1)), lim: () => 0 },
  sum: { name: "$1 + x + \\dots + \\frac{x^n}{n!}$", from: 0, to: 1, top: 2.8, f: (n, x) => { let t = 1, s = 1; for (let k = 1; k <= n; k++) s += t *= x / k; return s; }, lim: Math.exp },
  corner: { name: "$\\sqrt{x^2 + \\frac{1}{n^2}}$", from: -1, to: 1, low: 0, top: 1.45, f: (n, x) => Math.hypot(x, 1 / n), lim: Math.abs, df: (n, x) => x / Math.hypot(x, 1 / n), dlim: Math.sign, djump: [[0, 0, 0], [0, -1, null], [0, 1, null]] },
  steep: { name: "$\\frac{x}{1 + n^2x^2}$", from: -1, to: 1, low: -0.55, top: 0.55, f: (n, x) => x / (1 + n * n * x * x), lim: () => 0, df: (n, x) => (1 - n * n * x * x) / (1 + n * n * x * x) ** 2, dlim: () => 0, djump: [[0, 0, 1]] },
  waves: { name: "$\\frac{\\sin(n^2x)}{n}$", from: -1, to: 1, low: -1.1, top: 1.1, f: (n, x) => Math.sin(n * n * x) / n, lim: () => 0, df: (n, x) => n * Math.cos(n * n * x), dlim: null },
  square: { name: "$x^2 + \\frac{x}{n}$", from: -1, to: 1, low: -0.4, top: 2, f: (n, x) => x * x + x / n, lim: (x) => x * x, df: (n, x) => 2 * x + 1 / n, dlim: (x) => 2 * x },
};
/* Specimens for the third round: endless tables. */
const TAB = {
  coins: { name: "a coin, and a debt to its right", a: (i, j) => (i === j ? 1 : j === i + 1 ? -1 : 0), rows: (i) => 0, cols: (j) => (j === 0 ? 1 : 0), R: "0", C: "1" },
  halves: { name: "halves of halves", a: (i, j) => 2 ** -(i + j + 2), rows: (i) => 2 ** -(i + 1), cols: (j) => 2 ** -(j + 1), R: "1", C: "1" },
  mirror: { name: "$2$ on the diagonal, $-1$ beside it", a: (i, j) => (i === j ? 2 : Math.abs(i - j) === 1 ? -1 : 0), rows: (i) => (i ? 0 : 1), cols: (j) => (j ? 0 : 1), R: "1", C: "1" },
  signs: { name: "halves of halves with changing signs", a: (i, j) => (-1) ** (i + j) * 2 ** -(i + j + 2), rows: (i) => ((-1) ** i * 2 ** -(i + 1)) / 3, cols: (j) => ((-1) ** j * 2 ** -(j + 1)) / 3, R: "\\tfrac19", C: "\\tfrac19" },
};

const ROUNDS = [
  {
    key: "values",
    title: "Values",
    lead: "Functions $f_1, f_2, f_3, \\dots$ on $0 \\le x \\le 1$ have a limit at every point. All of them are continuous.",
    words: ["If continuous functions have a limit at every point", ", then", "the limit is continuous."],
    of: FUN,
    show: ["power", "flat", "tent", "sum"],
    verdicts: {
      power: [true, "For $x < 1$ the powers go to $0$, and at $x = 1$ they are all $1$. So the limit jumps at the last point. *The sentence is false.*"],
      flat: [false, "The limit is $0$ everywhere, and that is continuous. The sentence survives this one."],
      tent: [false, "Whoever stands still sees the tent pass by, and then nothing. So the limit is $0$ everywhere, and that is continuous. The sentence survives. But keep this specimen in mind."],
      sum: [false, "The limit is $e^x$, and it is continuous. The sentence survives this one."],
    },
    mends: [
      ["and at each point they only rise, or only fall", "power", "$x^n$ slips through. At each point the powers only fall, or stay."],
      ["and all their values lie between two bounds", "power", "$x^n$ slips through. All its values lie between $0$ and $1$."],
      ["and they do so *at one pace*", true, ""],
      ["and each of them has a slope everywhere", "power", "$x^n$ slips through. Its slope is $nx^{n-1}$."],
      ["and the limit has no jump, and does not tremble", null, "Now the sentence is true, and it says nothing. It promises what it was asked for."],
    ],
    gloss: "**At one pace:** for every $\\varepsilon > 0$ there is one $N$ such that $|f_n(x) - f(x)| < \\varepsilon$ for all $n \\ge N$ and *all* $x$. The usual word is *uniformly*.",
    ask: "To compare $f(x)$ with $f(a)$, go round by a late $f_n$: from $f(x)$ to $f_n(x)$, along the continuous $f_n$ to $f_n(a)$, and on to $f(a)$. Where does this need one pace?",
    proof: "*Proof.* Let $\\varepsilon > 0$. Choose $n$ so large that $|f_n(x) - f(x)| < \\varepsilon$ for *all* $x$. This $n$ we keep. Now $f_n$ is continuous at $a$, so there is a $\\delta > 0$ with $|f_n(x) - f_n(a)| < \\varepsilon$ if $|x - a| < \\delta$. For these $x$\n\n$$|f(x) - f(a)| \\le |f(x) - f_n(x)| + |f_n(x) - f_n(a)| + |f_n(a) - f(a)| < 3\\varepsilon . \\quad \\blacksquare$$\n\nWithout one pace we run in a circle. The choice of $n$ would depend on $x$, how close $x$ must be depends on $n$, and then $x$ has moved. For $x^n$ one can watch it: the closer $x$ is to $1$, the later the $n$ that brings $x^n$ down.",
    after: "Is the promise too large? Go back to the tent. Its limit is continuous, and it does not come at one pace, for each tent is as high as the first. So one pace is *enough*, and it is not necessary.",
  },
  {
    key: "slopes",
    title: "Slopes",
    lead: "Now we know what to promise. So let the functions come at one pace from the beginning, and ask for more. Above are the functions, below are their slopes.",
    words: ["If functions with slopes come to a limit at one pace", ", then", "their slopes come to the slope of the limit."],
    of: FUN,
    show: ["square", "corner", "steep", "waves"],
    verdicts: {
      square: [false, "The slopes $2x + \\frac1n$ go to $2x$, and that is the slope of $x^2$. The sentence survives."],
      corner: [true, "The largest error is $\\frac1n$, at $0$, so they come at one pace. The limit is $|x|$. At $0$ every slope is $0$, and the limit has *no slope at all*."],
      steep: [true, "No value is larger than $\\frac1{2n}$, so they come to $0$ at one pace. The slope of the limit is $0$ everywhere. But at $0$ each of them has the slope $1$."],
      waves: [true, "No value is larger than $\\frac1n$, so they come to $0$ at one pace. But the slope at $0$ is $n$, and it passes every bound."],
    },
    mends: [
      ["and all the slopes lie between two bounds", "corner", "The curves with the corner slip through. All their slopes lie between $-1$ and $1$."],
      ["and the limit has a slope everywhere", "steep", "$\\frac{x}{1 + n^2x^2}$ slips through. Its limit is $0$, and that has the slope $0$."],
      ["and the slopes, too, come to a limit *at one pace*", true, ""],
      ["and the slopes have a limit at every point", "steep", "$\\frac{x}{1 + n^2x^2}$ slips through. The slopes have the limit $1$ at $0$ and $0$ elsewhere. It is $x^n$ again: a limit with a jump."],
    ],
    gloss: "The pace is asked of the *slopes*. In fact this carries the heights with it: on a bounded interval it is then enough that the $f_n$ have a limit at one single point.",
    ask: "A slope is a limit of quotients. Fix $c$, and let $q_n(x) = \\frac{f_n(x) - f_n(c)}{x - c}$ for $x \\ne c$. Can you use the first sentence for the functions $q_n$?",
    proof: "*Proof.* Let $f$ be the limit of the $f_n$ and $g$ the limit of the $f_n'$. Give $q_n$ at $c$ the value $f_n'(c)$. Then $q_n$ is continuous at $c$: that is what a slope is.\n\nDo the $q_n$ come at one pace? The function $f_m - f_n$ has a slope of at most $r_{mn}$, the least upper bound of $|f_m' - f_n'|$. So by the mean value theorem it changes by at most $r_{mn}|x - c|$ between $c$ and $x$, and\n\n$$|q_m(x) - q_n(x)| \\le r_{mn} \\quad\\text{for all } x .$$\n\nSince the $f_n'$ come at one pace, $r_{mn}$ is as small as we like for all late $m$ and $n$. Let $m$ grow: the $q_n$ come at one pace to the quotient of $f$, with the value $g(c)$ at $c$. By the first sentence this limit is continuous at $c$. So the quotients of $f$ go to $g(c)$. $\\blacksquare$",
    after: "*It is the first sentence again.* Only the functions are others: quotients in the place of values. One bound for the slopes serves for long steps and for short ones.",
  },
  {
    key: "sums",
    title: "Sums",
    lead: "Now no functions at all. An endless table of numbers has a sum in every row and a sum in every column. One person adds the sums of the rows, the other the sums of the columns.",
    words: ["If every row and every column of a table has a sum", ", then", "both ways of adding everything give the same."],
    of: TAB,
    show: ["halves", "coins", "mirror", "signs"],
    verdicts: {
      halves: [false, "Both ways give $1$. The sentence survives."],
      coins: [true, "Every row holds a coin and a debt, and is worth $0$. So are all columns but the first. One person finds $0$ and the other $1$, *and nobody has made a mistake in adding*."],
      mirror: [false, "Both ways give $1$. No wonder, for the table is its own mirror image. The sentence survives, and one learns little."],
      signs: [false, "Both ways give $\\frac19$. The sentence survives."],
    },
    mends: [
      ["and no number in it is larger than $1$", "coins", "The coins slip through. All their entries are $1$, $-1$ or $0$."],
      ["and one bound serves for the sums of $|a_{ij}|$ over *all finite parts*", true, ""],
      ["and there are only finitely many entries that are not $0$ in each row and each column", "coins", "The coins slip through. There are at most two in each."],
      ["and both ways of adding everything have a result", "coins", "The coins slip through. The results are $0$ and $1$."],
    ],
    gloss: "**One bound:** there is a number $B$, and however many places one chooses, the sizes $|a_{ij}|$ of their entries add up to at most $B$. For the coins there is none.",
    ask: "With the bound, how much can lie outside of a large square? And why does this decide the question?",
    proof: "*Proof.* Let $S$ be the least bound for the sums of $|a_{ij}|$ over finite parts, and let $\\varepsilon > 0$. Some finite part has a sum above $S - \\varepsilon$. Take a square $Q$ that contains it. Whatever finite part one takes *outside of* $Q$, its sizes add up to less than $\\varepsilon$, for otherwise the two together would pass $S$.\n\nAdd by rows, and stop after many rows and in each row after many columns. What was counted outside of $Q$ is less than $\\varepsilon$. So all these results lie within $\\varepsilon$ of the sum over $Q$, and so does the total by rows, if there is one. There is one, because this holds for every $\\varepsilon$, and so the results settle. The same is true by columns. So the two totals differ by at most $2\\varepsilon$, for every $\\varepsilon > 0$. $\\blacksquare$",
    after: "Where is the pace? Add up only the first $n$ columns. What is still missing is at most $\\varepsilon$, *however many rows one has taken*. So again one of two limits comes at one pace. The debt of the coins, that makes the difference, always lies just outside of the square.",
  },
];

const FINAL = {
  parts: [
    ["Let the maps $f_n$ come to a limit $f$ ", null],
    ["at one pace", { of: "power", text: "Without this word: $x^n$ on $0 \\le x < 1$, and $x \\to 1$. Take first the limit in $n$, and you get $0$. Take first the limit in $x$, and you get $1$." }],
    [", and let ", null],
    ["each $f_n$ have a limit $L_n$ for $x \\to a$", { text: "Without this: let $f_n(x) = \\sin\\frac1x$ for every $n$, and $x \\to 0$. The pace could not be better, since nothing changes with $n$. But there are no $L_n$, and $f$ has no limit." }],
    [". Let ", null],
    ["nothing be missing", { text: "Without this, among the fractions only: let $x$ run through $1, \\frac12, \\frac13, \\dots$ with $x \\to 0$. Let $f_n(\\frac1m)$ be $\\sqrt2$ cut off after $n$ digits or after $m$, whichever is shorter. Everything is a fraction, all is at one pace, and $L_n$ is $\\sqrt2$ cut off after $n$ digits. Both limits would have to be $\\sqrt2$, and that is no fraction." }],
    [" from the space of the values. Then", null],
  ],
  tail: "\\lim_{x \\to a}\\ \\lim_{n \\to \\infty} f_n(x) \\;=\\; \\lim_{n \\to \\infty}\\ \\lim_{x \\to a} f_n(x)",
};

export function sentence(page) {
  const found = ledger("sentence", [
    ["values", "When is a limit of continuous functions continuous?", "If they come at one pace. Broken by $x^n$, mended by *one $N$ for all $x$*."],
    ["slopes", "When do the slopes go to the slope of the limit?", "If the slopes come at one pace. Broken by three curves, each in its own way."],
    ["sums", "When may one add by rows or by columns?", "If one bound serves for the sizes in all finite parts. Broken by a coin and a debt."],
    ["one", "What have the three in common?", "They are one sentence. Two limits may be exchanged if one of them comes at one pace, each member of the sequence has the other limit, and nothing is missing from the space."],
  ]);
  const root = el(`<article class="proofs">
    <header class="proofs__head"><h1>A sentence under repair</h1><p>When may two limits be exchanged?</p></header>
    <div class="rounds"></div></article>`);
  page.append(root);
  const rounds = root.querySelector(".rounds");
  const stops = [];
  ROUNDS.forEach((r, i) => stops.push(round(r, i)));
  last();
  root.append(found.box);
  root.append(
    foot({
      found: {
        title: "How such a sentence is found",
        text: `Nobody guesses "at one pace" at the first attempt. In 1821 Cauchy printed a theorem that is usually read as the first sentence of this page, without the pace. In 1826 Abel wrote that it "suffers exceptions", and he gave a series of sines. What exactly was missing became clear only in the 1840s and later. ([Sources and the later discussion](https://ncatlab.org/nlab/show/Cauchy+sum+theorem).)

The way is one that you can go again, with any sentence:

1. Say what you hope for, too boldly.
2. Look for the simplest thing that breaks it.
3. Mend it, and hold the same thing against the mended sentence.
4. Try to prove it. Where the proof stops, a word is missing.
5. When it is proved, strike out each word in turn. A word that nobody misses does not belong there.`,
      },
      readings: [
        ["dev.ana.exchange.limits.syrup-and-water", "Does it matter which limit is taken first?", "syrup and water without end, and the proof in any complete space"],
        ["dev.ana.exchange.derivative.stairs-and-diagonal", "May one differentiate a limit?", "why stairs can come as near to a diagonal as they like and stay too long"],
        ["dev.ana.exchange.double-sum.coins-and-debts", "May one add infinitely many numbers in any order?", "where the lost coin is, and a theorem that needs only one bounding series"],
      ],
      alone: `Limit, sum, integral, slope, largest value. Do any two of them one after the other, and you have a sentence that may be false. There are twenty-five. *Break the ones that can be broken, and mend them.* [All three assignments of this inquiry](Q:exchange#alone)`,
      near: [
        ["contraction", "Repeating a step", "There one factor must serve for all pairs of points. It is the same kind of promise."],
        ["series", "Sums without end", "What happens in one endless row, before there is a table."],
      ],
    }),
  );

  function round(r, index) {
    const box = el(`<section class="round" id="round-${r.key}">
      <p class="round__lead">${inline(r.lead)}</p>
      <div class="round__versions" aria-label="Earlier versions"></div>
      <p class="round__sentence" aria-live="polite"></p>
      <div class="round__bench"><div class="round__side"><p class="round__verdict" aria-live="polite"></p><div class="round__do"></div></div><div class="round__plot"><canvas></canvas></div></div>
      <div class="round__after"></div>
    </section>`);
    rounds.append(box);
    const S = { phase: "break", spec: null, mend: null, tried: [], versions: [] };
    const q = (s) => box.querySelector(s);
    const canvas = q("canvas"), verdict = q(".round__verdict"), todo = q(".round__do"), after = q(".round__after");
    const bench = isTable(r) ? tableBench(canvas) : curveBench(canvas, r.key === "slopes");
    const [head, join, claim] = r.words;
    const write = () => {
      const mended = S.mend !== null ? r.mends[S.mend] : null;
      const state = S.phase === "break" ? "" : S.phase === "mend" ? (mended ? (mended[1] === null ? "is-empty" : "is-broken") : "is-broken") : "is-whole";
      q(".round__sentence").className = `round__sentence ${state}`;
      q(".round__sentence").innerHTML = `<span>${inline(head)}</span>${mended ? ` <ins>${inline(mended[0])}</ins>` : ""}<span>${join}</span> <span class="claim">${inline(claim)}</span>`;
      q(".round__versions").innerHTML = S.versions.map((v) => `<p><s>${inline(v[0])}</s> <em>${inline(v[1])}</em></p>`).join("");
    };
    const specimen = (k, text) => {
      S.spec = k;
      bench.show(r.of[k]);
      if (text) verdict.innerHTML = inline(text);
    };
    const options = () => {
      todo.replaceChildren();
      if (S.phase === "break") {
        todo.append(el(`<p>${index ? "Is it true? Hold a specimen against it." : "Is this true? If you doubt it, *break it*. Hold a specimen against it.".replace(/\*([^*]+)\*/, "<i>$1</i>")}</p>`));
        const b = el('<div class="buttons"></div>');
        for (const k of r.show) {
          const x = el(`<button type="button" aria-pressed="${S.spec === k}">${inline(r.of[k].name)}</button>`);
          x.addEventListener("click", () => {
            const [breaks, text] = r.verdicts[k];
            specimen(k, text);
            if (breaks) {
              S.phase = "mend";
              S.breaker = k;
              S.versions = [[`${head}${join} ${claim}`, `broken by ${r.of[k].name}`]];
              write();
            }
            options();
          });
          b.append(x);
        }
        todo.append(b);
        return;
      }
      if (S.phase === "mend") {
        todo.append(el("<p>It is broken. <i>Mend it.</i> Which words would you put in?</p>"));
        const b = el('<div class="buttons buttons--ins"></div>');
        r.mends.forEach(([t], i) => {
          const x = el(`<button type="button" ${S.tried.includes(i) ? 'class="tried"' : ""}>${inline(t)}</button>`);
          x.addEventListener("click", () => mend(i));
          b.append(x);
        });
        todo.append(b);
        // The other specimens stay within reach.
        const more = el('<p class="round__more">Other specimens: </p>');
        r.show.forEach((k) => {
          const x = el(`<button type="button" class="link">${inline(r.of[k].name)}</button>`);
          x.addEventListener("click", () => specimen(k, r.verdicts[k][1]));
          more.append(x, " ");
        });
        todo.append(more);
      }
    };
    const mend = (i) => {
      const [t, by, text] = r.mends[i];
      S.mend = i;
      if (by === true) {
        S.phase = "whole";
        write();
        todo.replaceChildren();
        verdict.innerHTML = inline(r.gloss);
        todo.replaceChildren(el('<p class="mended">Mended.</p>'));
        bench.pace?.(r.of[r.key === "values" ? "sum" : r.key === "slopes" ? "square" : "halves"]);
        after.replaceChildren(say(`${r.key}-proof`, r.ask, `${r.proof}\n\n${r.after}`));
        found.find(r.key);
        root.dispatchEvent(new Event("mended"));
        return;
      }
      if (!S.tried.includes(i)) {
        S.tried.push(i);
        S.versions.push([t.replace(/^and /, "… and "), by === null ? "says nothing" : `lets ${r.of[by].name} through`]);
      }
      write();
      options();
      if (by) specimen(by, text);
      else verdict.innerHTML = inline(text);
    };
    write();
    options();
    verdict.innerHTML = inline(isTable(r) ? "Choose a table. A part of it will be drawn, with the sums of its rows and columns." : "Choose a sequence of functions. Then let $n$ grow.");
    bench.show(null);
    return bench.stop;
  }

  function last() {
    const box = el(`<section class="round round--last">
      <p class="round__lead">Three sentences were broken, and each time <i>one pace</i> mended them. Here is the sentence behind them. <b>Strike out what you think it can do without.</b></p>
      <p class="round__sentence is-whole"></p><div class="round__eq"></div>
      <p class="round__verdict" aria-live="polite"></p><div class="round__after"></div></section>`);
    rounds.append(box);
    const s = box.querySelector(".round__sentence"), v = box.querySelector(".round__verdict");
    let out = -1;
    const draw = () => {
      s.replaceChildren();
      FINAL.parts.forEach(([t, w], i) => {
        if (!w) s.append(el(`<span>${inline(t)}</span>`));
        else {
          const b = el(`<span role="button" tabindex="0" class="word" aria-pressed="${out === i}">${inline(t)}</span>`);
          b.addEventListener("keydown", (e) => {
            if (e.key !== "Enter" && e.key !== " ") return;
            e.preventDefault();
            b.click();
            s.querySelectorAll(".word")[(i - 1) / 2].focus();
          });
          b.addEventListener("click", () => {
            out = out === i ? -1 : i;
            draw();
            v.innerHTML = out < 0 ? "" : inline(w.text);
            found.find("one");
          });
          s.append(b);
        }
      });
      box.querySelector(".round__eq").innerHTML = tex(FINAL.tail, true);
      box.querySelector(".round__eq").classList.toggle("is-struck", out >= 0);
    };
    draw();
    box.querySelector(".round__after").append(
      say(
        "one",
        "Find the two limits in each of the three sentences. Which of them comes at one pace?",
        "- *Values.* The limit in $n$, and the limit $x \\to a$ that is meant when we say *continuous*. The first comes at one pace.\n- *Slopes.* The limit in $n$, and the limit of the quotients as the step shrinks. The bound for the slopes gives the first one pace, for all steps.\n- *Sums.* The number of rows and the number of columns. The bound for the sizes gives both one pace.\n\n*Proof of the sentence.* Late members differ by less than $\\varepsilon$ at every $x$, so late $L_n$ differ by at most $\\varepsilon$. They settle, and since nothing is missing they have a limit $L$. Now choose one late $n$, and then $x$ close to $a$. The way from $f(x)$ by $f_n(x)$ and $L_n$ to $L$ has three short steps. $\\blacksquare$",
        { label: "Compare" },
      ),
    );
  }
  return () => stops.forEach((f) => f?.());
}

const isTable = (r) => r.of === TAB;
function sharp(canvas) {
  const r = canvas.getBoundingClientRect(), d = Math.min(3, devicePixelRatio || 1);
  canvas.width = Math.round(r.width * d);
  canvas.height = Math.round(r.height * d);
  const c = canvas.getContext("2d");
  c.setTransform(d, 0, 0, d, 0, 0);
  c.clearRect(0, 0, r.width, r.height);
  return [c, r.width, r.height];
}
const RED = "#c8102e", INK = "#111", GREY = "#9a9a9a";

/** Curves for n = 1, 2, 3, …, with a slider for n. */
function curveBench(canvas, both) {
  let spec = null, n = 1, pace = false, raf = 0;
  const slide = el(`<label class="slide"><span>${tex("n = 1")}</span><input type="range" min="0" max="100" value="0" aria-label="n"></label>`);
  canvas.after(slide);
  const input = slide.querySelector("input");
  const count = (v) => Math.round(1 + (v / 100) ** 2 * 59);
  const draw = () => {
    const [c, W, H] = sharp(canvas);
    if (!W) return;
    slide.style.visibility = spec ? "" : "hidden";
    slide.querySelector("span").innerHTML = tex(`n = ${n}`);
    const panes = both ? [[0, H * 0.48], [H * 0.53, H * 0.47]] : [[0, H]];
    panes.forEach(([y0, h], k) => {
      const s = spec, from = s?.from ?? 0, to = s?.to ?? 1, low = k ? -2.3 : (s?.low ?? 0), top = k ? 2.3 : (s?.top ?? 1.08), pad = 14;
      const X = (x) => 8 + ((x - from) / (to - from)) * (W - 16), Y = (y) => y0 + h - pad - ((y - low) / (top - low)) * (h - 2 * pad);
      c.save();
      c.beginPath();
      c.rect(0, y0, W, h);
      c.clip();
      c.lineWidth = 1;
      c.strokeStyle = "#ccc";
      c.beginPath();
      c.moveTo(0, Y(0));
      c.lineTo(W, Y(0));
      if (from < 0) {
        c.moveTo(X(0), y0);
        c.lineTo(X(0), y0 + h);
      }
      c.stroke();
      if (both) {
        c.fillStyle = "#666";
        c.font = "italic 16px Literata, serif";
        c.fillText(k ? "slopes" : "values", 10, y0 + 18);
      }
      if (s) {
        const f = k ? s.df : s.f, lim = k ? s.dlim : s.lim;
        const curve = (g, step = W * 2) => {
          c.beginPath();
          for (let i = 0; i <= step; i++) {
            const x = from + ((to - from) * i) / step, y = Math.max(-1e4, Math.min(1e4, Y(g(x))));
            i ? c.lineTo(X(x), y) : c.moveTo(X(x), y);
          }
          c.stroke();
        };
        if (pace && lim) {
          c.fillStyle = "#c8102e1f";
          c.beginPath();
          const e = 0.09 * (top - low);
          for (let i = 0; i <= 200; i++) c.lineTo(X(from + ((to - from) * i) / 200), Y(lim(from + ((to - from) * i) / 200) + e));
          for (let i = 200; i >= 0; i--) c.lineTo(X(from + ((to - from) * i) / 200), Y(lim(from + ((to - from) * i) / 200) - e));
          c.fill();
        }
        c.strokeStyle = "#0000001c";
        c.lineWidth = 1.2;
        for (const m of [1, 2, 3, 5, 8, 13, 21, 34]) if (m < n) curve((x) => f(m, x), 400);
        c.strokeStyle = INK;
        c.lineWidth = 2.6;
        curve((x) => f(n, x));
        if (lim) {
          c.strokeStyle = RED;
          c.lineWidth = 2;
          c.setLineDash([2, 6]);
          c.lineCap = "round";
          const jumps = (k ? s.djump : s.jump) ?? [];
          if (jumps.length && jumps[0][0] === 0) {
            // A jump inside: draw the two sides apart.
            for (const [u, v] of [[from, -1e-6], [1e-6, to]]) {
              c.beginPath();
              for (let i = 0; i <= 200; i++) c.lineTo(X(u + ((v - u) * i) / 200), Y(lim(u + ((v - u) * i) / 200)));
              c.stroke();
            }
          } else {
            c.beginPath();
            for (let i = 0; i <= 400; i++) c.lineTo(X(from + ((to - from) * i) / 401), Y(lim(from + ((to - from) * i) / 401)));
            c.stroke();
          }
          c.setLineDash([]);
          for (const [x, open, full] of jumps) {
            c.lineWidth = 2;
            c.fillStyle = "#fff";
            c.beginPath();
            c.arc(X(x), Y(open), 4.5, 0, 7);
            c.fill();
            c.stroke();
            if (full !== null && full !== undefined) {
              c.fillStyle = RED;
              c.beginPath();
              c.arc(X(x), Y(full), 5, 0, 7);
              c.fill();
            }
          }
        }
      }
      c.restore();
    });
  };
  const run = () => {
    cancelAnimationFrame(raf);
    if (calm()) return (input.value = 60), (n = count(60)), draw();
    const t0 = performance.now();
    const go = (t) => {
      const u = Math.min(1, (t - t0) / 4200);
      input.value = 100 * u;
      n = count(100 * u);
      draw();
      if (u < 1) raf = requestAnimationFrame(go);
    };
    raf = requestAnimationFrame(go);
  };
  input.addEventListener("input", () => {
    cancelAnimationFrame(raf);
    n = count(+input.value);
    draw();
  });
  const size = new ResizeObserver(draw);
  size.observe(canvas);
  return {
    show(s) {
      spec = s;
      pace = false;
      if (s) run();
      else draw();
    },
    pace(s) {
      spec = s;
      pace = true;
      run();
    },
    stop() {
      cancelAnimationFrame(raf);
      size.disconnect();
    },
  };
}

/** The corner of an endless table, with the sums of its rows and columns. */
function tableBench(canvas) {
  let spec = null;
  const nice = (v) => {
    if (v === 0) return "";
    for (const d of [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192]) if (Math.abs(v * d - Math.round(v * d)) < 1e-9) return d === 1 ? String(Math.round(v)).replace("-", "−") : `${v < 0 ? "−" : ""}${Math.abs(Math.round(v * d))}/${d}`;
    return v.toFixed(3);
  };
  const draw = () => {
    const [c, W, H] = sharp(canvas);
    if (!W) return;
    const N = W < 460 ? 5 : 7, s = Math.min((W - 80) / (N + 0.6), (H - 60) / (N + 0.6)), x0 = 6, y0 = 6;
    c.textAlign = "center";
    c.textBaseline = "middle";
    for (let i = 0; i < N; i++)
      for (let j = 0; j < N; j++) {
        const x = x0 + j * s, y = y0 + i * s, v = spec ? spec.a(i, j) : 0;
        c.strokeStyle = "#ddd";
        c.lineWidth = 1;
        c.strokeRect(x, y, s, s);
        if (!v) continue;
        c.beginPath();
        c.arc(x + s / 2, y + s / 2, s * 0.42 * Math.min(1, Math.abs(v)) ** 0.35, 0, 7);
        c.fillStyle = v > 0 ? INK : "#fff";
        c.strokeStyle = v > 0 ? INK : RED;
        c.lineWidth = 2;
        c.fill();
        c.stroke();
        if (Math.abs(v) >= 0.06) {
          c.fillStyle = v > 0 ? "#fff" : RED;
          c.font = `${s * (Math.abs(v) < 1 ? 0.25 : 0.36)}px Literata, serif`;
          c.fillText(nice(v), x + s / 2, y + s / 2 + 1);
        }
      }
    if (!spec) return;
    c.fillStyle = GREY;
    c.font = "18px Literata, serif";
    c.fillText("…", x0 + N * s + 12, y0 + N * s + 6);
    c.fillStyle = INK;
    c.font = `600 ${Math.max(13, Math.min(18, s * 0.34))}px Literata, serif`;
    for (let i = 0; i < N; i++) {
      c.fillText(nice(spec.rows(i)) || "0", x0 + N * s + 42, y0 + (i + 0.5) * s);
      c.fillText(nice(spec.cols(i)) || "0", x0 + (i + 0.5) * s, y0 + N * s + 28);
    }
  };
  const totals = el('<p class="totals"></p>');
  canvas.after(totals);
  const size = new ResizeObserver(draw);
  size.observe(canvas);
  return {
    show(s) {
      spec = s;
      totals.innerHTML = s ? `The sums of the rows add up to ${tex(s.R)}, those of the columns to ${tex(s.C)}.` : "";
      draw();
    },
    stop: () => size.disconnect(),
  };
}
