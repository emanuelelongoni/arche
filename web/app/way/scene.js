// The country behind a page: the terrain fills it, and what the page says stands before it.
import { Terrain, plant } from "./terrain.js";

const KEY = "arche-light";
const LIGHTS = [
  ["morning", "Morning", "#ffdca8"],
  ["day", "Day", "#86c0bd"],
  ["evening", "Evening", "#e79a86"],
  ["night", "Night", "#1e3a52"],
];
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => "&#" + c.charCodeAt(0) + ";");
let hour = null,
  planted = null;
/** The light somebody chose last in this browser. */
const light = () => {
  if (hour) return hour;
  try {
    hour = localStorage.getItem(KEY);
  } catch {}
  return (hour = LIGHTS.some(([l]) => l === hour) ? hour : "day");
};

export const COUNTRY = "The whole library as a country of mountains. What stands higher rests on more. A tree is a chapter, a bough a reading, a leaf a definition or a theorem. Up and down choose a name, Enter goes there, minus goes back.";
/** The markup of the country. It lies behind everything else in its section, which has the class scene. */
export const country = (label = COUNTRY) =>
  `<figure id="demo" class="wood"><canvas tabindex="0" role="application" aria-label="${label}"></canvas><div class="where" aria-live="polite"></div><div class="sun" role="group" aria-label="Light">${LIGHTS.map(([l, name, colour]) => `<button type="button" data-sun="${l}" aria-label="${name}" aria-pressed="${l === light()}"><i style="background:${colour}"></i></button>`).join("")}</div></figure>`;

/** Forgets what is planted, for a page that has fetched the library anew. */
export const clear = () => ((planted = null), (Terrain.last = null));

export const home = () => Terrain.last && (Terrain.last.path = []);

/** Draws the country in a section. `before` are the elements that stand in front of it, and `way`
 * gives the button that leads to a goal, or nothing. */
export function mountScene(section, D, { before = [], way, ...hooks }, signal) {
  const canvas = section.querySelector("canvas");
  section.dataset.sun = light();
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
    hour: light(),
    room,
    keep: () => (foot > 20 ? [[0, canvas.clientHeight - foot, canvas.clientWidth, canvas.clientHeight]] : []),
    moved: (path) => {
      section.classList.toggle("deep", path.length > 0);
      say(path);
    },
  });
  section.querySelector(".sun").addEventListener(
    "click",
    (e) => {
      const b = e.target.closest("button");
      if (!b) return;
      hour = b.dataset.sun;
      try {
        localStorage.setItem(KEY, hour);
      } catch {}
      section.dataset.sun = hour;
      section.querySelectorAll("[data-sun]").forEach((x) => x.setAttribute("aria-pressed", x === b));
      G.setHour(hour);
    },
    { signal },
  );
  return G;
}
/** The place of an entry or a reading in the country. */
export const placeOf = (key) => planted?.where.get(key);
