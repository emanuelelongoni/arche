// The start page: four panels, each in the look of its own trial.
import { el, inline, md } from "./kit.js";

const TRI = [[-78, 44], [84, 14], [-22, -78]], MID = [-4, -4];
const shape = (f, cls) => `<g class="fig ${cls}">${TRI.map((p, i) => `<polygon class="f${i}" points="${[p, TRI[(i + 1) % 3], MID].map((q) => f(q).map((x) => x.toFixed(1)).join()).join(" ")}"/>`).join("")}</g>`;
const sheet = () => {
  const t = (80 * Math.PI) / 180, n = [-Math.sin(t), Math.cos(t)];
  const put = ([x, y]) => [0.9 * x - 105, 0.9 * y + 8];
  const over = (p) => { const [x, y] = put(p), d = 2 * (x * n[0] + y * n[1]); return [x - d * n[0], y - d * n[1]]; };
  return `<svg viewBox="-230 -110 460 220" aria-hidden="true"><line x1="${-200 * Math.cos(t)}" y1="${-200 * Math.sin(t)}" x2="${200 * Math.cos(t)}" y2="${200 * Math.sin(t)}" class="crease c0"/>${shape(put, "fig--front")}${shape(over, "fig--back")}</svg>`;
};
const broken = () => `<div><p class="hm__was"><s>If continuous functions have a limit at every point, then the limit is continuous.</s> <em>broken by ${inline("$x^n$")}</em></p><p class="hm__sentence">If continuous functions have a limit at every point <ins>and they come at one pace</ins>, then the limit is continuous.</p></div>`;
const trays = () => {
  const row = (y, f) => [30, 85, 140, 195, 250].map((x) => `<line x1="${x}" y1="${y + 16}" x2="${f(x)}" y2="${y + 66}" class="go"/><circle cx="${x}" cy="${y + 16}" r="4.5" class="dot"/><circle cx="${f(x)}" cy="${y + 66}" r="4.5" class="dot"/>`).join("");
  const tray = (x, y, inner, cls = "") => `<g transform="translate(${x} ${y})"><rect width="280" height="82" class="hm__tray ${cls}"/>${inner}</g>`;
  return `<svg viewBox="-4 -4 588 182" aria-hidden="true">${tray(0, 0, row(0, (x) => 140 + (x - 140) / 2))}${tray(300, 0, '<text x="140" y="48" text-anchor="middle">nothing, for ever</text>', "is-shut")}${tray(0, 92, row(0, (x) => 280 - x))}${tray(300, 92, row(0, (x) => x))}</svg>`;
};
const CLOTH = [0, 1, 2, 3, 1, 0, 3, 2, 2, 3, 0, 1, 3, 2, 1, 0];
const table = () => `<div class="hm__table"><div class="hm__cloth" aria-hidden="true">${CLOTH.map((v, i) => `<i class="k${v}${i === 10 || i === 11 || i === 14 || i === 15 ? " gap" : ""}">${i === 10 || i === 11 || i === 14 || i === 15 ? "" : "eabc"[v]}</i>`).join("")}</div><p>${inline("**Case 1.** $bb = e$.")}<br>${inline("Nothing else is left for $bc = a$, $cb = a$, $cc = e$.")}</p></div>`;

const FORMS = [
  ["mirrors", "Nothing but mirrors", "What can be done to the plane without changing any distance?", sheet, "The sheet", "You fold a sheet of paper. The folds you make are the proof.", "Good for questions that ask what can be done, or what a thing looks like."],
  ["sentence", "A sentence under repair", "When may two limits be exchanged?", broken, "The sentence", "A bold sentence is broken by an example. You mend it, and the page proves it.", "Good for questions that begin with *when may one*."],
  ["cabinet", "The empty compartments", "When does repeating a step lead to a solution?", trays, "The cabinet", "You sort examples into 27 trays. Nine stay empty, and each of those is a theorem.", "Good for questions about which conditions force something."],
  ["cases", "Fill in the table", "How many groups have a given number of elements?", table, "The table", "You choose a place in a table. The page writes down what follows, until it is a proof.", "Good for questions that ask how many there are, or which."],
];

export function home(page) {
  const root = el(`<article class="hm">
    <header class="hm__head"><h1>In a treatise somebody tells you. In an inquiry <i>you find out.</i></h1>
      <div>${md("Here are four trials of a new form for inquiries. Each takes a question that Archē already has and carries one thing through it. Try them, and say which should go on.")}</div></header>
    <div class="hm__four">${FORMS.map(([k, title, q, pic, name, what, good]) => `<a class="hm__card hm__card--${k}" href="#${k}"><h2>${title}</h2><p class="hm__q">${q}</p><div class="hm__pic">${pic()}</div><p class="hm__what"><b>${name}.</b> ${what}</p><p class="hm__good">${inline(good)}</p></a>`).join("")}</div>
    <section class="hm__notes"><div><h2>What is different</h2>${md("Today an inquiry page lists its readings and gives the answer first. It says little that its parts do not say.\n\nIn these four you begin in the middle of doing something. The answer comes when you have reached it. What you write is kept beside our proof, in this browser only. A list of what you have found fills up as you go, and at the end come the readings, each with a reason to open it.")}</div>
    <div><h2>What to know before you trust them</h2>${md("They are drafts by Opus 5.6. The proofs are complete on the page as far as we can see. But no theorem here has been certified in Lean for these texts, and nobody has reviewed them independently.\n\nSome of the links lead to pages that may not be online yet.")}</div></section></article>`);
  page.append(root);
}
