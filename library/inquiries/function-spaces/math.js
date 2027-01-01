// The mathematics of the pieces, without a page.
const hyp = Math.hypot;
export const range = (n) => [...Array(n).keys()];

// ---- three judges: the original is flat, the copy has n teeth of the height h that take up the share p of the paper
export const toothed = (n, h, p) => ({ gap: h, area: (p * h) / 2, length: 1 - p + 2 * n * hyp(h, p / (2 * n)) });
export const teeth = (n, h, p) => [[0, 0], ...range(n).flatMap((i) => [[(i + 0.5 - p / 2) / n, 0], [(i + 0.5) / n, h], [(i + 0.5 + p / 2) / n, 0]]), [1, 0]];
/** Content up to the first bound and furious from the second one on. The tolerance is for the rounding of the machine. */
const mood = (v, good, bad) => (v <= good + 1e-9 ? 0 : v >= bad - 1e-9 ? 2 : 1);
export const moods = ({ gap, area, length }) => [mood(gap, 0.05, 0.5), mood(area, 0.05, 0.25), mood(length, 1.1, 2)];
/** The three numbers for the cards, with so many decimals that each stands on the right side of its bounds. */
export const judgeNumbers = ({ gap, area, length }) => [[gap, 2, 0.05, 0.5], [area, 3, 0.05, 0.25], [length, 2, 1.1, 2]].map(([v, d, good, bad]) => {
  while (d < 12 && mood(+v.toFixed(d), good, bad) !== mood(v, good, bad)) d++;
  return v.toFixed(d);
});
export const judgeWords = (m) => (m.includes(0) && m.includes(2) ? "One judge is content, and another one is furious." : m.every((x) => x === 0) ? "All three are content." : m.includes(0) ? "One at least is content. Nobody is furious." : m.includes(2) ? "Nobody is content." : "Nobody is content, and nobody is furious.");

// ---- the leash
export const lines = { person: [[0, 1.3], [2, 2.3], [4.4, 1.1], [6.2, 1.9], [8, 1.3]], dog: [[0, 0.5], [3.9, 0.9], [2.3, 2.9], [5, 2.7], [5.9, 0.1], [8, 0.6]] };
/** The place after the share s of the whole length. A line without length has one place only. */
export function along(P, s) {
  const d = P.slice(1).map((p, i) => hyp(p[0] - P[i][0], p[1] - P[i][1]));
  let rest = s * d.reduce((a, b) => a + b, 0), here = P[0];
  for (let i = 0; i < d.length; i++) {
    if (!d[i]) continue;
    const u = Math.min(1, rest / d[i]);
    here = P[i].map((v, k) => v + (P[i + 1][k] - v) * u);
    if (rest <= d[i]) break;
    rest -= d[i];
  }
  return here;
}
export const apart = (s, t, L = lines) => {
  const p = along(L.person, s), q = along(L.dog, t);
  return hyp(p[0] - q[0], p[1] - q[1]);
};
/** The shortest leash for hopping from stone to stone, by the table. */
export function hops(d) {
  const c = [];
  d.forEach((row, i) => {
    c.push([]);
    row.forEach((v, j) => {
      const before = [i && c[i - 1][j], j && c[i][j - 1], i && j && c[i - 1][j - 1]].filter((_, k) => [i, j, i && j][k]);
      c[i].push(before.length ? Math.max(v, Math.min(...before)) : v);
    });
  });
  return c.at(-1).at(-1);
}
const fine = 160;
export const shortest = (L = lines) => hops(range(fine + 1).map((i) => range(fine + 1).map((j) => apart(i / fine, j / fine, L))));
/** The shares of the length at which a line has its corners. */
const corners = (P) => {
  const d = P.slice(1).map((p, i) => hyp(p[0] - P[i][0], p[1] - P[i][1])), all = d.reduce((x, y) => x + y, 0);
  return d.slice(0, -1).map((_, i) => d.slice(0, i + 1).reduce((x, y) => x + y, 0) / all);
};
const bends = { person: corners(lines.person), dog: corners(lines.dog) };
/** Whether the leash is long enough on the whole straight step, if it is long enough at its start. Between two corners the gap is a convex function of the time, so the corners and the end decide. */
export function allows([s, t], [x, y], leash) {
  const cuts = [1, ...bends.person.map((c) => (c - s) / (x - s)), ...bends.dog.map((c) => (c - t) / (y - t))].filter((u) => u > 0 && u <= 1);
  return cuts.every((u) => apart(s + (x - s) * u, t + (y - t) * u) <= leash);
}
/** Walk from [s, t] towards the goal, never back, in small steps that the leash allows. Each step is added to the way. */
export function pull([s, t], [a, b], leash, way = []) {
  const goal = [Math.min(1, Math.max(s, a)), Math.min(1, Math.max(t, b))], h = 0.004;
  for (let k = 0; k < 600; k++) {
    const S = goal[0] - s <= h ? goal[0] : s + h, T = goal[1] - t <= h ? goal[1] : t + h;
    const next = [[S, T], [S, t], [s, T]].find(([x, y]) => (x > s || y > t) && allows([s, t], [x, y], leash));
    if (!next) break;
    way.push(([s, t] = next));
  }
  return [s, t];
}
/** The place on the way in words. The end is named only if it is reached. */
export const shareWords = (s) => (s === 1 ? "at the end of the way" : s >= 0.99 ? "just before the end of the way" : `at ${Math.round(100 * s)} percent of the way`);
export const leashWords = ([s, t], leash) => {
  const now = `The two are ${apart(s, t).toFixed(2)} apart, and the leash is ${leash.toFixed(2)} long.`;
  if (s === 1 && t === 1) return `${now} Both have arrived. Does a shorter leash do as well?`;
  const S = Math.min(1, s + 0.004), T = Math.min(1, t + 0.004), free = [[S, t], [s, T], [S, T]].some(([a, b]) => (a > s || b > t) && allows([s, t], [a, b], leash));
  return free ? now : `${now} A whole small step is too much for both. Pull more finely, begin again, or take a longer leash.`;
};

// ---- the report: n = 8 parts, her walk by slopes on 16 parts of the hour
export const walks = [
  [0.2, 0.2, 1, 1, 1, 0.6, -1, -1, -1, -0.6, -0.6, -0.6, -0.6, -0.6, -1, -1],
  [0.6, -0.6, -0.6, 0.2, 0.2, 0.2, -1, -1, -1, 0.6, 0.6, 0.6, 0.6, 0.6, 0.2, 1],
  [0.2, 0.2, 0.6, 0.6, 0.6, 1, 1, 1, 1, 1, 0.2, 1, 1, -1, -1, -0.2],
];
export const place = (slopes, t) => slopes.reduce((sum, v, i) => sum + v * Math.max(0, Math.min(1 / 16, t - i / 16)), 0);
export const reported = (answers, t) => answers.reduce((sum, yes, i) => sum + (yes ? 1 : -1) * Math.max(0, Math.min(1 / 8, t - (i + 1) / 8)), 0);
export const errorOf = (slopes, answers) => Math.max(...range(16 * (answers.length + 1) + 1).map((k) => Math.abs(place(slopes, k / 128) - reported(answers, k / 128))));
/** The question of the proof: is she at the end of the part at c or above it? */
export function byRule(slopes, late = true) {
  const out = [];
  for (let k = 1; k < 8; k++) out.push(place(slopes, (k + (late ? 1 : 0)) / 8) >= reported(out, k / 8) - 1e-12);
  return out;
}
export const reportWords = (slopes, answers) => {
  const e = errorOf(slopes, answers), ok = e <= 0.125 + 1e-9, said = answers.length ? `Your answers: ${answers.map((a) => (a ? "yes" : "no")).join(", ")}.` : "The first eighth of the hour is told without an answer.";
  if (!ok) return `${said} The error has become ${e.toFixed(4)}. Go back until it is at most one eighth, and give the other answer there.`;
  return `${said} The error is ${e.toFixed(4)} at most so far.${answers.length === 7 ? " You are done, with seven answers." : ""}`;
};

// ---- tacking: north from 0 to 1, in 200 small steps
export const channels = {
  wide: { name: "straight", half: 0.2, mid: () => 0 },
  narrow: { name: "straight and narrow", half: 0.1, mid: () => 0 },
  bent: { name: "bent", half: 0.07, mid: (t) => 0.13 * Math.sin(6.6 * t) },
};
const M = 200;
const inside = (c, k, x) => Math.abs(x - c.mid(k / M)) <= c.half + 1e-9;
/** From the small step k at x in the direction dir: at most `most` small steps, not over the bank. */
export function sail(c, [k, x], dir, most = M) {
  while (most-- > 0 && k < M && inside(c, k + 1, x + dir / M)) (k++, (x += dir / M));
  return [k, x];
}
/** The turns if one goes on to the bank each time, beginning to one side or to the other; Infinity if this comes to a stop. For the three channels these are the fewest turns: check.mjs compares them with all courses that turn at small steps. */
export function fewest(c) {
  return Math.min(...[1, -1].map((dir) => {
    let at = [0, 0], turns = 0, stuck = 0;
    for (;;) {
      const next = sail(c, at, dir);
      stuck = next[0] === at[0] ? stuck + 1 : 0;
      at = next;
      if (at[0] === M) return turns;
      if (stuck === 2) return Infinity;
      (turns++, (dir = -dir));
    }
  }));
}
export const tackWords = (c, k, turns, dir) => {
  const way = `${turns} ${turns === 1 ? "turn" : "turns"} so far, ${k ? `about ${((Math.SQRT2 * k) / M).toFixed(2)}` : "0"} miles sailed, ${k ? (k / M).toFixed(3) : "0"} miles to the north (${k} ${k === 1 ? "step" : "steps"}).`;
  if (k < M) return `${way} You are sailing to the ${dir > 0 ? "north-east" : "north-west"}.`;
  return `You have arrived with ${turns} ${turns === 1 ? "turn" : "turns"}, after about 1.41 miles. ${turns > fewest(c) ? "It can be done with fewer turns." : "In such steps nobody can do it with fewer turns."}`;
};

// ---- the forest: a walk with five points
export const lengthOf = (P) => P.slice(1).reduce((sum, p, i) => sum + hyp(p[0] - P[i][0], p[1] - P[i][1]), 0);
/** The least width. It occurs across a side of the hull, so the directions across all lines through two different points are enough. The places are measured from the first point, so that small walks lose no digits. */
export function narrowest(P) {
  let best = { width: Infinity };
  const across = P.flatMap((p, i) => P.slice(i + 1).map((q) => [p[1] - q[1], q[0] - p[0]])).map(([x, y]) => [x, y, hyp(x, y)]).filter((v) => v[2] > 0).map(([x, y, r]) => [x / r, y / r]);
  for (const [c, s] of across.length ? across : [[0, 1]]) {
    const v = P.map((p) => (p[0] - P[0][0]) * c + (p[1] - P[0][1]) * s), lo = Math.min(...v), hi = Math.max(...v), first = P[0][0] * c + P[0][1] * s;
    if (hi - lo < best.width) best = { width: hi - lo, dir: [c, s], lo: first + lo, hi: first + hi };
  }
  return best;
}
export const needed = (P) => lengthOf(P) / narrowest(P).width;
export const forestWords = (P) => {
  const w = narrowest(P).width;
  if (w < 1e-9) return "This walk is too narrow for the picture to measure. If all five points lie on one line, it has no width at all in one direction, and it fits into every strip, however long it is.";
  const n = needed(P), size = n.toFixed(3);
  if (w < 0.02) return `This walk is very narrow. Made larger until it is 1 mile wide in its narrowest direction, it is ${size} miles long.`;
  return `Made larger or smaller until it is 1 mile wide in its narrowest direction, this walk is ${size} miles long. ${n < 2.285 ? "That is very close to the best walk." : n < 2.309 ? "That is better than two sides of the triangle." : "Can you make it shorter?"}`;
};

// ---- a moment late
const cap = ([x, y], most) => {
  const r = hyp(x, y);
  return r > most ? [(x * most) / r, (y * most) / r] : [x, y];
};
export const rinks = {
  round: { name: "round", start: [1, 0], sign: ([x, y]) => ((k) => cap([k * x - 2 * Math.PI * y, k * y + 2 * Math.PI * x], 9))(5 * (1 - x * x - y * y)) },
  waves: { name: "waves", start: [-1.8, 0], sign: ([x, y]) => [3.6, 5 * Math.sin(4 * x + 2 * y)] },
};
const STEPS = 1200;
/** The movement with the delay, as STEPS + 1 places. For the delay 0 the midpoint rule. */
export function skate({ start, sign }, delay) {
  const lag = Math.round(delay * STEPS), out = [start], h = 1 / STEPS;
  for (let k = 0; k < STEPS; k++) {
    const p = out[k];
    let v;
    if (lag) {
      const a = sign(out[Math.max(0, k - lag)]), b = sign(out[Math.max(0, k + 1 - lag)]);
      v = a.map((u, i) => (u + b[i]) / 2);
    } else v = sign(sign(p).map((u, i) => p[i] + (u * h) / 2));
    out.push(p.map((u, i) => u + h * v[i]));
  }
  return out;
}
export const greatestGap = (P, Q) => Math.max(...P.map((p, k) => hyp(p[0] - Q[k][0], p[1] - Q[k][1])));
export const lateWords = (delay, gap) => `She is ${delay.toFixed(2)} late. The greatest gap between her and somebody who obeys at once is about ${gap.toFixed(2)}.`;

// ---- two clocks: slow by r seconds a day, watched for T days, hands of the length 1
export const lagAngle = (r, T) => (2 * Math.PI * r * T) / 43200;
export const clockGap = (r, T) => 2 * Math.sin(Math.min(Math.PI, lagAngle(r, T)) / 2);
/** The hands have been opposite as soon as the slow clock is behind by six hours, 21 600 seconds. */
export const opposite = (r, T) => r * T >= 21600;
/** The error and the time in words, and the numbers that are said, with d digits. */
const saidRate = (r, d) => +r.toPrecision(d), saidTime = (T, d) => +(T < 365.25 ? T : T / 365.25).toPrecision(d + 1);
export const rateWords = (r, d = 2) => ((n) => (n < 1 ? `${n} of a second` : `${n} ${n === 1 ? "second" : "seconds"}`))(saidRate(r, d));
export const daysWords = (T, d = 2) => ((v, unit) => `${v} ${unit}${v === 1 ? "" : "s"}`)(saidTime(T, d), T < 365.25 ? "day" : "year");
/** So many digits that the numbers that are said lead to the same verdict. */
export const clockDigits = (r, T, allowed) => {
  const verdict = (r, T) => (opposite(r, T) ? 2 : clockGap(r, T) <= allowed ? 0 : 1);
  let d = 2;
  while (d < 15 && verdict(saidRate(r, d), saidTime(T, d) * (T < 365.25 ? 1 : 365.25)) !== verdict(r, T)) d++;
  return d;
};
export const clockWords = (r, T, allowed) => {
  const g = clockGap(r, T), ok = g <= allowed;
  const n = clockDigits(r, T, allowed);
  let d = 3;
  while (!ok && +g.toFixed(d) <= allowed) d++;
  return `Slow by about ${rateWords(r, n)} a day. During about ${daysWords(T, n)} the greatest gap between the tips is ${g < 0.001 ? "less than 0.001" : !opposite(r, T) && +g.toFixed(d) === 2 ? "just under 2" : g.toFixed(d)}, measured in hands. ${ok ? `That is as close as you ask, ${allowed.toFixed(2)} at most.${T < 36000 ? " Now look ten times as long." : ""}` : opposite(r, T) ? "The hands have been opposite. No gap can be larger." : `You allow only ${allowed.toFixed(2)}. Make the clock better.`}`;
};

// ---- the screw: the gap between the movement for z and the movement for 0, at the time t, for z >= 0. At z = 0 all gaps are 0. The times are those of the corners of the drawn line; for the clock its zeros and greatest values are among them.
export const families = {
  clock: { name: "the slow clock", gap: (z, t) => 2 * Math.abs(Math.sin((z * t) / 2)), upTo: (z, T) => 2 * Math.sin(Math.min(Math.PI, z * T) / 2), ever: (z) => (z ? 2 : 0), times: (z) => [...range(201).map((k) => k / 20), ...range(Math.floor((10 * z) / Math.PI)).map((k) => ((k + 1) * Math.PI) / z)].sort((a, b) => a - b) },
  outing: { name: "the short outing", gap: (z, t) => (z ? Math.max(0, 1 - Math.abs(t - z) / z) : 0), upTo: (z, T) => (z ? Math.min(1, T / z) : 0), ever: (z) => (z ? 1 : 0), times: (z) => [0, z, 2 * z, 10] },
};
/** The place of the screw, rounded as it is said. */
export const screwAt = (v) => +(10 ** -v).toPrecision(2);
export const gapWords = (g) => (g < 1e-12 ? "0" : g < 0.001 ? "below 0.001" : g < 2 && g.toFixed(3) === "2.000" ? "just under 2" : g.toFixed(3));
