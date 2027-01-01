// Makes index.html from ../examples.yaml: node docs/proposals/problems/prototype/build.mjs (after `npm ci` in web/)
import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
const here = new URL("./", import.meta.url), need = createRequire(new URL("../../../../web/package.json", here));
const katex = need("katex"), { marked } = need("marked"), { parse } = need("yaml");
const read = (f) => readFileSync(new URL(f, here), "utf8");
const X = parse(read("../examples.yaml"));
const title = (id) => /^title: (.*)$/m.exec(read(`../../../../library/developments/${id}.md`))[1];
/** Markdown with formulas. */
const md = (s) => {
  const f = [];
  const t = s.replace(/\$\$([\s\S]+?)\$\$|\$([^$]+)\$/g, (_, d, i) => `@@${f.push(katex.renderToString(d ?? i, { displayMode: !!d, output: "htmlAndMathml" })) - 1}@@`);
  return marked.parse(t).replace(/@@(\d+)@@/g, (_, i) => f[i]);
};
const field = (id, label) => `<label for="${id}">${label}</label><textarea id="${id}"></textarea>`;
const ladder = X.ladder.map((l, i) => `<section class="item"><small>${l.job}</small><h3>${l.title}</h3>${md(l.ask)}${field(`l${i}`, "Your answer")}
<details><summary>${i < 4 ? "A hint" : "A question back"}</summary>${md(l.help)}</details><details><summary>Compare with one good answer</summary><div class="said">${md(l.answer)}</div></details></section>`).join("");
const H = X.hard;
const problem = `<h1>${H.title}</h1><div class="big">${md(H.ask)}</div>
<h2>Try it</h2><svg id="lab" viewBox="-.5 -.5 21 13" aria-label="Squared paper with a circle"></svg>
<div class="row"><span class="count"><b id="n"></b> crossings inside</span><input id="r" type="range" min="0.05" max="5" step="0.01" aria-label="Radius"><button id="back">Centre on a crossing</button></div>
<h2>Your work</h2>${field("work", "It stays here until you come back.")}
<h2>If you are stuck</h2><p>Being stuck is the normal state here. Sleep on it first.</p>${field("tried", "Say in a sentence what you have tried. Then the first help opens.")}
<button id="anyway">Open it anyway</button>
${H.ways.map((w) => `<div class="way"><div class="row"><button>${w.name}</button></div><div class="said" hidden>${md(w.text)}</div></div>`).join("")}
<h2>When you have finished</h2><button id="finish" class="main">Show a solution</button>
<div id="solution" hidden><div class="said">${md(H.solution)}</div><h3>How one could find it</h3>${md(H.found)}<h3>And now?</h3>${md(H.next)}<details><summary>The answer to this one</summary>${md(H.next_answer)}</details>
<p class="state">We had guessed: ${H.size.toLowerCase()}. ${H.source}</p></div>`;
const moves = X.moves.map((m, i) => `<section class="item move">${md(m.ask)}${field(`m${i}`, "What would you try first? One line, no solution.")}<button>Compare</button><div class="said" hidden>${md(m.move)}<p class="state">This uses ${m.from}</p></div></section>`).join("");
const P = X.paper;
const question = (q, part, i) => `<section class="item" data-q="p${part}${i}" data-part="${part}">${q.title ? `<h3>${q.title}</h3>` : `<small>${i + 1}</small>`}${md(q.ask)}${field(`p${part}${i}`, "Your answer")}
<div class="late" hidden>${field(`q${part}${i}`, "After the time")}</div>
<div class="judge" hidden><div class="said">${md(q.answer)}</div><div class="row">${["Whole", "Nearly", "Begun", "Not tried"].map((w) => `<button data-q="p${part}${i}">${w}</button>`).join("")}</div><div class="to" hidden>${q.back.map((b) => `<a href="https://www.arche.academy/read/${b}">${title(b)}</a>`).join("")}</div></div></section>`;
const paper = `<div id="p-before"><h1>${P.title}</h1><p class="big">A paper of ${P.minutes} minutes, for somebody who has finished this path at least a week ago.</p>
<ul><li>Part one has four short questions. Try to answer all of them, in about 35 minutes.</li><li>Part two has three problems. Choose two. One whole answer is worth more than three beginnings.</li><li>No notes and no help. A pencil and paper are welcome.</li><li>When the time is over, nothing is taken from you. You can go on in a second field, and later you see what came before and what came after.</li></ul>
<div class="row"><button id="start" class="main">Begin</button><button id="quick">Only look: 90 minutes in 90 seconds</button></div></div>
<div id="p-work" hidden><div class="clock" id="clock"><span id="time" role="status"></span><button id="exact">Show the clock</button></div>
<div id="p-end" hidden><h1>How it went</h1><div id="sum" aria-live="polite"></div><button id="again">Put this paper away</button></div>
<h2>Part one</h2>${P.first.map((q, i) => question(q, 1, i)).join("")}<h2>Part two: choose two</h2>${P.second.map((q, i) => question(q, 2, i)).join("")}<button id="hand-in" class="main">Hand in</button></div>`;
const v = katex.version;
const html = `<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>Problems and papers, a prototype</title>
<meta name="claude:search" content="Prototype for a mathematics library: exercises at the end of a reading that get harder, one hard problem with a page of its own and a circle to move on squared paper, a set where one only names the first move, and a timed paper of 90 minutes on sums of squares.">
<meta name="viewport" content="width=device-width"><link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@${v}/dist/katex.min.css"><link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Newsreader:ital,wght@0,400;0,600;1,400&display=swap">
<style>${read("page.css")}</style></head><body>
<header><p>Archē, a prototype. What you write stays in this browser.</p></header>
<nav><div><a href="#reading">End of a reading</a><a href="#problem">A hard problem</a><a href="#moves">First moves</a><a href="#paper">A timed paper</a></div></nav>
<main><div id="v-reading"><h1>How far is it to the next sum of two squares?</h1><p class="why">These five exercises could stand at the end of the <a href="https://github.com/emanuelelongoni/arche/pull/3826">new version of this reading</a>, which is not online yet. The diameters, chances and the trap come from there. Each has a job of its own, and there is less help each time.</p>${ladder}<section class="item"><small>When you want more</small><h3><a href="#problem">${H.title}</a></h3><p>A problem. Nobody tells you how to begin.</p></section></div>
<div id="v-problem" hidden>${problem}</div>
<div id="v-moves" hidden><h1>First moves</h1><p class="why">Five questions from a whole path, mixed. Do not solve them. Say only what you would try first, which is the part that an exercise below its own theorem never asks for.</p>${moves}</div>
<div id="v-paper" data-minutes="${P.minutes}" hidden>${paper}</div></main>
<script>${read("page.js")}</script></body></html>\n`;
writeFileSync(new URL("index.html", here), html);
console.log(html.length);
