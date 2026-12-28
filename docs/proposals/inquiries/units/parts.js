// What the five experiments share beside the kit of the first trials.
import { el, inline, md } from "./kit.js";
import { line } from "./home.js";

export const buttons = (list) => {
  const row = el('<div class="buttons"></div>');
  for (const [name, act, state] of list) {
    const b = el(`<button type="button"${state === undefined ? "" : ` aria-pressed="${state}"`}>${inline(name)}</button>`);
    b.addEventListener("click", act);
    row.append(b);
  }
  return row;
};
export const text = (s, cls = "") => el(`<div class="${cls}">${md(s)}</div>`);
/** The head of an experiment: its idea in a sentence, and where the readings stand. */
export const head = (key, title, idea) => el(`<header class="hd"><h1>${title}</h1><div>${md(idea)}<div class="hd__line">${line(key)}</div></div></header>`);
export const reading = (id, name, why) => `<li><a href="https://www.arche.academy/read/${id}" target="_blank" rel="noopener">${inline(name)}</a><span>${inline(why)}</span></li>`;
export const readings = (title, list) => el(`<section class="after"><h2>${title}</h2><ul class="foot__list">${list.map((r) => reading(...r)).join("")}</ul></section>`);
export const verdict = (title, s) => el(`<section class="verdict"><h2>${title}</h2>${md(s)}</section>`);
