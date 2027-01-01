// The small things that every view of the desk is made of.

/** An element: h("a.button", {href, onclick}, ...children). Text is always set as text. */
export function h(what, props = {}, ...children) {
  const [tag, ...classes] = what.split(".");
  const el = document.createElement(tag);
  if (classes.length) el.className = classes.join(" ");
  for (const [k, v] of Object.entries(props)) {
    if (v === undefined || v === null || v === false) continue;
    if (k in el && k !== "list") el[k] = v;
    else el.setAttribute(k, v === true ? "" : v);
  }
  el.append(...children.flat(9).filter((c) => c !== null && c !== undefined && c !== false));
  return el;
}

const set = new Map(); // each formula is set once, then copied
const formula = (tex) => {
  if (!set.has(tex)) {
    const span = h("span");
    katex.render(tex, span, { throwOnError: false });
    set.set(tex, span);
  }
  return set.get(tex).cloneNode(true);
};
/** Words with formulas between dollar signs. */
export const rich = (words) => (words.includes("$") ? words.split(/(\$[^$]+\$)/).map((part) => (/^\$[^$]+\$$/.test(part) ? formula(part.slice(1, -1)) : part)) : words);

export const n = (x) => x.toLocaleString("en-GB");
export const many = (x, one, more = `${one}s`) => `${n(x)} ${x === 1 ? one : more}`;
export const upper = (s) => s[0].toUpperCase() + s.slice(1);
export const web = (url) => (/^(https:\/\/|\/(?!\/))/.test(url) ? url : undefined);
export const get = (what) => fetch(`/_desk/api/${what}`).then((r) => (r.ok ? r.json() : null)).catch(() => null);

/** Text as it is compared in a search: small letters, no accents, no marks of a formula. */
export const fold = (s) => s.normalize("NFD").replace(/[\u0300-\u036f$\\{}]/g, "").toLowerCase();
/** Whether every word that was typed stands in the text. */
export const fits = (typed) => { const all = fold(typed).split(/\s+/).filter(Boolean); return (text) => all.every((w) => text.includes(w)); };
