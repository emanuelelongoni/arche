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
/** A point that can be pulled, or moved with the arrow keys by `step`. `label` and `at` are functions. Call the `draw` of what comes back after each change. `to` gets its new place in the units of the picture and may refuse it. */
export function grip(svg, { label, cls, step, at, to }) {
  const g = S("g", { role: "group", tabindex: 0, class: `grip ${cls}` }, svg);
  S("circle", { r: 34, class: "grip__far" }, g);
  S("circle", { r: 13, class: "grip__dot" }, g);
  g.draw = () => {
    const [x, y] = at();
    g.setAttribute("transform", `translate(${x} ${y})`);
    g.setAttribute("aria-label", label());
  };
  const place = (e) => {
    const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse());
    return [p.x, p.y];
  };
  g.addEventListener("pointerdown", (e) => {
    g.setPointerCapture(e.pointerId);
    g.classList.add("held");
  });
  g.addEventListener("pointermove", (e) => g.classList.contains("held") && to(place(e)));
  for (const end of ["pointerup", "pointercancel"]) g.addEventListener(end, () => g.classList.remove("held"));
  g.addEventListener("keydown", (e) => {
    const d = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    if (!d) return;
    e.preventDefault();
    const [x, y] = at();
    to([x + d[0] * step, y + d[1] * step]);
  });
  return g;
}
export const num = (x, d = 10) => (Math.abs(x) >= 1e6 ? x.toExponential(3) : x.toFixed(d)).replace("-", "−");
export const group = (parent, at) => S("g", at, parent);
/** What has the focus where `node` stands: a piece on the site is in a shadow tree, and the document does not see into it. */
export const focused = (node) => node.getRootNode().activeElement;
