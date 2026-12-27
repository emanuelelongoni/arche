// What the pieces of all inquiries share: drawing, buttons, sliders, numbers. Add here only what several inquiries need.
import { inline, el } from "./kit.js";
export { inline, el, store, calm, glide } from "./kit.js";

const NS = "http://www.w3.org/2000/svg";
export const S = (tag, at = {}, parent) => {
  const n = document.createElementNS(NS, tag);
  for (const k in at) n.setAttribute(k, at[k]);
  parent?.append(n);
  return n;
};
export const picture = (box, view, label) => S("svg", { viewBox: view, role: "img", "aria-label": label }, box);
export const line = () => el('<p class="says" aria-live="polite"></p>');
/** A row of buttons: [text, action]. */
export const buttons = (list) => {
  const row = el('<div class="buttons"></div>');
  for (const [text, act] of list) {
    const b = el(`<button type="button">${inline(text)}</button>`);
    b.addEventListener("click", act);
    row.append(b);
  }
  return row;
};
/** One of several: [value, text]. */
export const choice = (list, first, act) => {
  const row = buttons(list.map(([v, text]) => [text, () => set(v)]));
  const set = (v, quiet) => {
    [...row.children].forEach((b, i) => b.setAttribute("aria-pressed", list[i][0] === v));
    if (!quiet) act(v);
  };
  set(first, true);
  row.set = set;
  return row;
};
export const slider = (label, min, max, step, value, act) => {
  const s = el(`<label class="slider"><span>${inline(label)}</span><input type="range" min="${min}" max="${max}" step="${step}" value="${value}"></label>`);
  s.querySelector("input").addEventListener("input", (e) => act(+e.target.value));
  return s;
};
/** Something drawn that can be pressed, with the keyboard too. */
export const press = (node, label, act) => {
  node.setAttribute("role", "button");
  node.setAttribute("tabindex", "0");
  node.setAttribute("aria-label", label);
  node.classList.add("press");
  node.addEventListener("click", act);
  node.addEventListener("keydown", (e) => {
    if (e.key === "Enter" || e.key === " ") {
      e.preventDefault();
      act();
    }
  });
};
export const num = (x, d = 10) => (Math.abs(x) >= 1e6 ? x.toExponential(3) : x.toFixed(d)).replace("-", "−");
export const group = (parent, at) => S("g", at, parent);
