// Draws the sign of Archē and writes its files here: node design/brand/make.mjs
//
// The rule is the old one for drawing a labyrinth. A cross, a dot in each corner, and between them `k - 1` angles in each corner;
// then the ends are joined two by two over the top. k = 1 gives three rounds, the sign. k = 2 gives the seven rounds of the
// tablet from Pylos. What is drawn is not the walls but the path, which keeps to the middle between them.
// Lengths are in distances between two walls, y goes up, and the seed is the square from (-k, -k) to (k, k).
import { writeFileSync } from "node:fs";

const INK = "#1B3A2B", FRUIT = "#DB8A2A", LIGHT = "#F1F6EA", FRUIT_ON_DARK = "#F2AE4E";
export const LINE = 0.54, DOT = 0.42;

// A piece of the path: from p to q, straight or on a circle of radius r, clockwise as seen or not.
const straight = (p, q) => ({ p, q });
const arc = (x, y, r, a, b) => {
  const at = (t) => [x + r * Math.round(Math.cos((t * Math.PI) / 180)), y + r * Math.round(Math.sin((t * Math.PI) / 180))];
  return { p: at(a), q: at(b), r, clockwise: a > b };
};
const back = (path) => path.map((s) => ({ ...s, p: s.q, q: s.p, clockwise: !s.clockwise })).reverse();
const turned = (s) => ({ ...s, p: [s.p[1], -s.p[0]], q: [s.q[1], -s.q[0]] });

/** Over everything, from the place `left` steps round the seed to the left of the top middle to the one a step further on the right. */
function over(k, left) {
  const right = left + 1, path = [];
  if (left - 3 * k > 0) path.push(arc(-k, -k, left - 3 * k, 0, -90));
  if (left > k) path.push(arc(-k, k, left - k, 270, 180));
  path.push(arc(0.5, k, left + 0.5, 180, 0));
  if (right > k) path.push(arc(k, k, right - k, 0, -90));
  if (right - 3 * k > 0) path.push(arc(k, -k, right - 3 * k, 270, 180));
  return path;
}
/** Through a corner of the seed, from the gap at `g` steps clockwise round it to the other gap of the same lane. */
function through(k, g) {
  const quarter = Math.floor(g / (2 * k)), u = g - quarter * 2 * k, a = Math.min(u, 2 * k - u), c = a + 0.5;
  let path = [straight([a, k], [a, c]), arc(c, c, 0.5, 180, 270), straight([c, a], [k, a])].filter((s) => s.r || s.p[0] !== s.q[0] || s.p[1] !== s.q[1]);
  if (u > k) path = back(path);
  for (let i = 0; i < quarter; i++) path = path.map(turned);
  return { path, to: (quarter + 1) * 2 * k - u };
}
/** The path from the foot to the middle, and the rounds in the order in which it takes them, counted from outside. */
export function labyrinth(k, foot) {
  const round = 8 * k, path = [straight([-0.5, -k - foot], [-0.5, -k])], rounds = [];
  for (let g = 4 * k + 0.5; ; ) {
    const lane = through(k, g);
    path.push(...lane.path);
    if (lane.to === 0.5) return { path, rounds };
    const onLeft = lane.to > 4 * k, left = onLeft ? round - lane.to : lane.to - 1;
    path.push(...(onLeft ? over(k, left) : back(over(k, left))));
    rounds.push(4 * k - left - 0.5);
    g = onLeft ? left + 1 : round - left;
  }
}
const n = (x) => String(+x.toFixed(2)), point = ([x, y]) => `${n(x)} ${n(-y)}`;
export const draw = (path) => `M${point(path[0].p)}` + path.map((s) => (s.r ? `A${n(s.r)} ${n(s.r)} 0 0 ${s.clockwise ? 1 : 0} ${point(s.q)}` : `L${point(s.q)}`)).join("");

const sign = (k, foot, line, fruit) =>
  `<path d="${draw(labyrinth(k, foot).path)}" fill="none" stroke="${line}" stroke-width="${LINE}" stroke-linecap="round" stroke-linejoin="round"/>` + (fruit ? `<circle cx=".5" cy="${-k}" r="${DOT}" fill="${fruit}"/>` : "");
const file = (name, box, inside, label = ' role="img" aria-label="Archē"') => writeFileSync(new URL(name, import.meta.url), `<svg xmlns="http://www.w3.org/2000/svg" viewBox="${box}"${label}>${inside}</svg>\n`);

if (process.argv[1]?.endsWith("make.mjs")) {
  const BOX = "-3 -4.4 7 7";
  file("mark.svg", BOX, sign(1, 1.2, INK, FRUIT));
  file("mark-dark.svg", BOX, sign(1, 1.2, LIGHT, FRUIT_ON_DARK));
  file("mark-one-colour.svg", BOX, sign(1, 1.2, "currentColor"));
  file("mark-seven.svg", "-8 -10.4 17 17", sign(2, 1.6, INK, FRUIT));
  // The browser's tab may be light or dark.
  file("../../web/app/icon.svg", BOX, `<style>path{stroke:${INK}}circle{fill:${FRUIT}}@media(prefers-color-scheme:dark){path{stroke:${LIGHT}}circle{fill:${FRUIT_ON_DARK}}}</style>${sign(1, 1.2, INK, FRUIT)}`, "");
  // The phone cuts its own corners.
  file("tile.svg", "-4.75 -6.15 10.5 10.5", `<path fill="${INK}" d="M-4.75-6.15h10.5v10.5h-10.5z"/>${sign(1, 1.2, LIGHT, FRUIT_ON_DARK)}`);
}
