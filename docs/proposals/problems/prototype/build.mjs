// Makes index.html from library/problems and the readings; the exercises of the ninth reading come from ../examples.yaml: node docs/proposals/problems/prototype/build.mjs (after `npm ci` in web/)
import { existsSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
const here = new URL("./", import.meta.url), need = createRequire(new URL("../../../../web/package.json", here));
const katex = need("katex"), { marked } = need("marked"), { parse } = need("yaml");
const read = (f) => readFileSync(new URL(f, here), "utf8");
const X = parse(read("../examples.yaml"));
const LIB = "../../../../library/";
const Y = parse(read(`${LIB}problems/paths/sums-squares.yaml`));
const SITE = "https://www.arche.academy";
const clusters = readdirSync(new URL(`${LIB}atoms`, here));
const atom = (id) => parse(read(`${LIB}atoms/${clusters.find((c) => existsSync(new URL(`${LIB}atoms/${c}/${id}.yaml`, here)))}/${id}.yaml`));
const title = (id) => /^title: (.*)$/m.exec(read(`../../../../library/developments/${id}.md`))[1];
/** Markdown with formulas. */
const md = (s) => {
  const f = [];
  const linked = s.replace(/\[\[([\w.-]+)(?:\|([^\]]+))?\]\]/g, (_, id, words) => `[${words ?? atom(id).title}](${SITE}/atom/${id})`).replace(/\]\(\//g, `](${SITE}/`);
  const t = linked.replace(/\$\$([\s\S]+?)\$\$|\$([^$]+)\$/g, (_, d, i) => `@@${f.push(katex.renderToString(d ?? i, { displayMode: !!d, output: "htmlAndMathml" })) - 1}@@`);
  return marked.parse(t).replace(/@@(\d+)@@/g, (_, i) => f[i]);
};
const field = (id, label) => `<label for="${id}">${label}</label><textarea id="${id}"></textarea>`;
const fold = (name, html) => (html ? `<details><summary>${name}</summary><div class="said">${html}</div></details>` : "");
const places = (ids) => ids.map((b) => `<a href="${SITE}/read/${b}">${title(b)}</a>`).join(" ");

/* The exercises at the end of each reading */
const exercisesOf = (dev) => {
  const end = read(`${LIB}developments/${dev}.md`).split(/^## Problems$/m)[1];
  return [...end.matchAll(/^::problem (\S+)$|^:::write (\S+)[^|\n]*\| ([^\n]+)\n([\s\S]*?)^:::$/gm)].map(([, id, , name, text]) => {
    if (id) return { title: atom(id).title, ask: atom(id).body, help: "", answer: atom(`${id}.solution`).body };
    const [ask, ...rest] = text.split(/^\+\+\+/m);
    const hint = rest.find((r) => r.startsWith(" hint"));
    return { title: name, ask, help: hint ? hint.slice(5) : "", answer: rest.find((r) => r !== hint) };
  });
};
const NEXT = "dev.nt.squares.next.fifteen-steps";
const READINGS = ["which.three-comes-twice", "ways.twenty-four-points", "halves.one-single-point", "descent.times-one-hundred-and-thirty", "three.a-line-through-a-sphere", "four.the-bad-case", "four-ways.eight-times", "circle.three-hundred-and-sixteen"].map((r) => `dev.nt.squares.${r}`).concat(NEXT);
const exercises = READINGS.map((dev, n) => `<details class="reading"><summary>${md(title(dev)).replace(/<\/?p>/g, "")}</summary><p class="why"><a href="${SITE}/read/${dev}">The reading</a>${dev === NEXT ? " is being rewritten, and these exercises are for the new version. The diameters, chances and the trap come from there." : ""}</p>${(dev === NEXT ? X.ladder : exercisesOf(dev))
  .map((l, i) => `<section class="item"><small>${i + 1}</small><h3>${md(l.title).replace(/<\/?p>/g, "")}</h3>${md(l.ask)}${field(`e${n}-${i}`, "Your answer")}${fold("A hint", l.help && md(l.help))}${fold("Compare with one good answer", md(l.answer))}</section>`)
  .join("")}</details>`).join("");

/* The hard problems */
const SIZES = { minutes: "some minutes", evening: "an evening", days: "some days" };
const LAB = `<h2>Try it</h2><svg id="lab" viewBox="-.5 -.5 21 13" aria-label="Squared paper with a circle"></svg>
<div class="row"><span class="count"><b id="n"></b> crossings inside</span><input id="r" type="range" min="0.05" max="5" step="0.01" aria-label="Radius"><button id="back">Centre on a crossing</button></div>`;
const short = (id) => id.split(".").pop();
const hard = Y.challenge.map((id) => {
  const h = parse(read(`${LIB}problems/${id}.yaml`)), p = atom(id), k = short(id);
  const html = `<div id="v-${k}" class="prob" data-k="${k}" hidden><p><a href="#problems">All five problems</a></p><h1>${p.title}</h1><div class="big">${md(p.body)}</div>
<h2>Your work</h2>${field(`work-${k}`, "It stays here until you come back.")}
<h2>If you are stuck</h2><p>Being stuck is the normal state here. Sleep on it first.</p>${field(`tried-${k}`, "Say in a sentence what you have tried. Then the first help opens.").replace("<textarea", '<textarea class="tried"')}
<button class="anyway">Help me anyway</button>
${h.helps.map((w, i) => `<div class="way"><div class="row"><button>${["A question back", "A smaller question", "The idea"][i]}</button></div><div class="said" hidden>${md(w)}</div></div>${i === 0 && h.lab ? `<div class="lab" hidden>${LAB}</div>` : ""}`).join("")}
<h2>When you have finished</h2><button class="finish main">Show a solution</button>
<div class="solution" hidden><div class="said">${md(atom(`${id}.solution`).body)}</div><h3>How one could find it</h3>${md(h.found)}<h3>And now?</h3>${md(h.next.ask)}${fold("The answer to this one", md(h.next.answer))}
<p class="state">It follows ${places(h.follows)}. We guess that it takes ${SIZES[h.size]}. ${h.origin}</p></div></div>`;
  return { k, title: p.title, ask: md(p.body), html };
});
const moves = Y.moves.map((m, i) => `<section class="item move"><small>${i + 1} of ${Y.moves.length}</small>${md(m.ask)}${field(`m-${m.id}`, "What would you try first? One line, no solution.")}<button>Compare</button><div class="said" hidden>${md(m.move)}<p class="state">${m.from.length ? `The tool comes from ${places(m.from)}` : "No reading was needed. You had this tool before you began."}</p></div></section>`).join("");
const review = Y.review.map((q) => `<section class="item"><h3>${q.title}</h3>${md(q.ask)}${field(`r-${q.id}`, "Your answer")}${fold("Compare with one good answer", `${md(q.answer)}<p class="state">It goes back to ${places(q.back)}</p>`)}</section>`).join("");
const P = { ...Y.paper, title: "Sums of squares" };
const question = (q, part, i) => `<section class="item" data-q="p${part}${i}" data-part="${part}">${q.title ? `<h3>${q.title}</h3>` : `<small>${i + 1}</small>`}${md(q.ask)}${field(`p${part}${i}`, "Your answer")}
<div class="late" hidden>${field(`q${part}${i}`, "After the time")}</div>
<div class="judge" hidden><div class="said">${md(q.answer)}</div><div class="row">${["Whole", "Nearly", "Begun", "Not tried"].map((w) => `<button data-q="p${part}${i}">${w}</button>`).join("")}</div><div class="to" hidden>${q.back.map((b) => `<a href="${SITE}/read/${b}">${title(b)}</a>`).join("")}</div></div></section>`;
const paper = `<div id="p-before"><h1>${P.title}</h1><p class="big">A paper of ${P.minutes} minutes, for somebody who has finished this path at least a week ago.</p>
<ul><li>Part one has four short questions. Try to answer all of them, in about 35 minutes.</li><li>Part two has three problems. Choose two. One whole answer is worth more than three beginnings.</li><li>No notes and no help. A pencil and paper are welcome.</li><li>When the time is over, nothing is taken from you. You can go on in a second field, and later you see what came before and what came after.</li></ul>
<div class="row"><button id="start" class="main">Begin</button><button id="quick">Only look: 90 minutes in 90 seconds</button></div></div>
<div id="p-work" hidden><div class="clock" id="clock"><span id="time" role="status"></span><button id="exact">Show the clock</button></div>
<div id="p-end" hidden><h1>How it went</h1><div id="sum" aria-live="polite"></div><button id="again">Put this paper away</button></div>
<h2>Part one</h2>${P.first.map((q, i) => question(q, 1, i)).join("")}<h2>Part two: choose two</h2>${P.second.map((q, i) => question(q, 2, i)).join("")}<button id="hand-in" class="main">Hand in</button></div>`;
const v = katex.version;
const html = `<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>Problems and papers, sums of squares</title>
<meta name="claude:search" content="Trial of the end of a path in a mathematics library, sums of squares: exercises for nine readings that get harder, five hard problems with pages of their own and help in steps, ten first moves, six review questions and a timed paper of 90 minutes.">
<meta name="viewport" content="width=device-width"><link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@${v}/dist/katex.min.css"><link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Newsreader:ital,wght@0,400;0,600;1,400&display=swap">
<style>${read("page.css")}</style></head><body>
<header><p>Archē, a draft to try. What you write stays in this browser.</p></header>
<nav><div><a href="#reading">Exercises</a><a href="#problems">Problems</a><a href="#moves">First moves</a><a href="#review">Review</a><a href="#paper">A paper</a></div></nav>
<main><div id="v-reading"><h1>At the end of each reading</h1><p class="why">Four to six exercises for each of the nine readings. They get harder from the first to the last, while the help gets less.</p>${exercises}</div>
<div id="v-problems" hidden><h1>Five problems</h1><p class="why">Nobody tells you how to begin. You are not expected to solve all of them, and none of them at the first try.</p>${hard.map((h) => `<section class="item"><h3><a href="#${h.k}">${h.title}</a></h3>${h.ask}</section>`).join("")}</div>
${hard.map((h) => h.html).join("\n")}
<div id="v-moves" hidden><h1>First moves</h1><p class="why">Questions from the whole path, in no order. Do not solve them. Say only what you would try first, and why.</p>${moves}</div>
<div id="v-review" hidden><h1>Review</h1><p class="why">Whoever has worked through the path should be able to solve most of these.</p>${review}</div>
<div id="v-paper" data-minutes="${P.minutes}" hidden>${paper}</div></main>
<script>${read("page.js")}</script></body></html>\n`;
writeFileSync(new URL("index.html", here), html);
console.log(html.length);
