// The country behind a page: the terrain fills it, and what the page says stands before it.
import { Terrain, plant } from "./terrain.js";
import { lightNow, onLight } from "../../lib/light";

const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
let planted = null;
/** Clouds and the pennant are pictures of their own, which the browser moves without drawing anything again. */
const CLOUD = `<path class="under" d="M40 74h108a13 13 0 0 1 0 26H40a13 13 0 0 1 0-26z"/><path d="M26 34h34a18 18 0 0 1 30-14h20a20 20 0 0 1 20 16h34a12 12 0 0 1 8 22H22a12 12 0 0 1 4-24z"/>`;
const sky = () => `<div class="sky" aria-hidden="true">${[1, 2, 3, 4].map(() => `<svg viewBox="0 0 190 104">${CLOUD}</svg>`).join("")}</div>`;
const PENNANT = `<svg class="pennant" viewBox="-4 -4 36 48" aria-hidden="true" hidden><path d="M2 40V2" class="pole pole--edge"/><path d="M2 40V2" class="pole"/><path class="cloth" d="M2 2q10-2 26 9q-15 3-26 10z"/></svg>`;

export const COUNTRY = "The whole library as a country of mountains. What stands higher rests on more. A tree is a chapter, a bough a reading, a leaf a definition or a theorem. Up and down choose a name, Enter goes there, minus goes back.";
/** The markup of the country. It lies behind everything else in its section, which has the class scene. */
export const country = (label = COUNTRY) =>
  `<figure id="demo" class="wood"><canvas tabindex="0" role="application" aria-label="${label}"></canvas>${sky()}<div class="where" aria-live="polite"></div>${PENNANT}</figure>`;

/** Forgets what is planted, for a page that has fetched the library anew. */
export const clear = () => ((planted = null), (Terrain.last = null));

export const home = () => Terrain.last && (Terrain.last.path = []);

/** Draws the country in a section. `before` are the elements that stand in front of it, and `way`
 * gives the button that leads to a goal, or nothing. */
export function mountScene(section, D, { before = [], way, ...hooks }, signal) {
  const canvas = section.querySelector("canvas");
  const pennant = section.querySelector(".pennant");
  /** The room that is left: beside what stands before the land on a wide window, above or below it on a narrow one. */
  let foot = 0;
  const beside = () => getComputedStyle(section).display === "grid";
  const room = (W, H) => {
    const inn = { l: 0, r: 0, t: 12, b: 10 },
      box = canvas.getBoundingClientRect();
    for (const e of before) {
      if (!e?.offsetHeight) continue;
      const r = e.getBoundingClientRect();
      if (beside()) inn.l = Math.max(inn.l, r.right - box.left + 16);
      else if (r.top + r.bottom < box.top + box.bottom) inn.t = Math.max(inn.t, r.bottom - box.top + 6);
      else inn.b = Math.max(inn.b, box.bottom - r.top + 10);
    }
    if (beside()) inn.t = 40;
    else if (inn.t < 58) inn.t = 58;
    // A card that fills the window leaves the land behind it.
    if (H - inn.t - inn.b < 200) inn.t = inn.b = 10;
    foot = inn.b;
    return inn;
  };
  // Where one is, with the way back.
  const where = section.querySelector(".where");
  let last = "";
  const say = (p) => {
    if (String(p) === last) return;
    last = String(p);
    if (!p.length) return where.replaceChildren();
    const t = planted.trees[p[0]],
      b = p.length > 1 && t.boughs[p[1]],
      w = p.length > 2 && b.twigs[p[2]];
    const g = w ? w.reading !== undefined && `reading-${w.reading}` : b ? b.q !== undefined && `question-${D.inquiries[b.q].id}` : `subject-${D.subjects[t.s].id}`;
    const crumbs = [["The whole library", ""], [t.text, p[0]], ...(b ? [[b.text, p.slice(0, 2)]] : []), ...(w ? [[w.text, p]] : [])],
      up = crumbs.at(-2);
    where.innerHTML = `<button type="button" class="up" data-path="${up[1]}" aria-label="Back to ${esc(up[0])}">←</button><span class="crumb">${crumbs.map(([x, q], i) => (i === crumbs.length - 1 ? `<b>${esc(x)}</b>` : `<button type="button" class="link" data-path="${q}">${esc(x)}</button><span class="sl"> / </span>`)).join("")}</span>${(g && way(g)) || (b?.fern ? '<span class="quiet">not told in a reading yet</span>' : "")}`;
  };
  where.addEventListener(
    "click",
    (e) => {
      const b = e.target.closest("[data-path]");
      if (!b) return;
      G.go(b.dataset.path ? b.dataset.path.split(",").map(Number) : []);
      canvas.focus({ preventScroll: true });
    },
    { signal },
  );
  const G = new Terrain(canvas, D, (planted ??= plant(D)), {
    ...hooks,
    hour: lightNow(),
    room,
    keep: () => (foot > 20 ? [[0, canvas.clientHeight - foot, canvas.clientWidth, canvas.clientHeight]] : []),
    moved: (path, flag) => {
      pennant.toggleAttribute("hidden", !flag);
      if (flag) pennant.style.cssText = `height:${(flag.size * 1.2).toFixed(1)}px;transform:translate(${(flag.x - flag.size * 0.15).toFixed(1)}px,${(flag.y - flag.size * 1.1).toFixed(1)}px)`;
      section.classList.toggle("deep", path.length > 0);
      say(path);
    },
  });
  onLight((l) => G.setHour(l), signal);
  return G;
}
/** The place of an entry or a reading in the country. */
export const placeOf = (key) => planted?.where.get(key);
