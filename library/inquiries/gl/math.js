// The mathematics of the pieces and every sentence they say. check.mjs tests it by numbers.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const many = (n, thing) => `${["No", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine"][n] ?? n} ${thing}${n === 1 ? "" : "s"}`;
const minus = (x) => String(x).replace("-", "−");
export { minus };

// Matrices as lists of rows
export const mul = (a, b) => a.map((r) => b[0].map((_, j) => r.reduce((s, x, k) => s + x * b[k][j], 0)));
export const on = (a, v) => a.map((r) => r.reduce((s, x, k) => s + x * v[k], 0));
export const trace = (a) => a.reduce((s, r, i) => s + r[i], 0);
export const det2 = ([[a, b], [c, d]]) => a * d - b * c;
export const inv2 = (m) => {
  const e = det2(m);
  return [[m[1][1] / e, -m[0][1] / e], [-m[1][0] / e, m[0][0] / e]].map((r) => r.map((x) => x + 0));
};
export const conj = (p, g) => mul(mul(p, g), inv2(p)).map((r) => r.map((x) => Math.round(x) + 0));

// Two stars. Directions are [right, up, towards us]
const len = (v) => Math.hypot(...v);
const unit = (v) => v.map((x) => x / len(v));
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
/** The turn about `axis` by `phi`, as a matrix. */
export const turn = (axis, phi) => {
  const [x, y, z] = unit(axis), c = Math.cos(phi), s = Math.sin(phi), k = 1 - c;
  return [[c + x * x * k, x * y * k - z * s, x * z * k + y * s], [y * x * k + z * s, c + y * y * k, y * z * k - x * s], [z * x * k - y * s, z * y * k + x * s, c + z * z * k]];
};
export const chart = [[0, 0.1], [0.42, 0.5], [-0.38, 0.55], [-0.62, 0.05], [0.6, -0.12], [0.2, -0.45], [-0.3, -0.4], [0.05, 0.75], [-0.05, -0.72]].map(([x, y]) => [x, y, Math.sqrt(1 - x * x - y * y)]);
export const links = [[7, 1], [1, 4], [4, 5], [5, 8], [0, 2], [2, 3], [3, 6], [0, 5]];
export const lost = turn([0.5, 0.35, 0.8], 0.95);
/** The shortest turn from a to b. */
export const bring = (a, b) => turn(cross(a, b), Math.acos(Math.min(1, dot(a, b))));
/** Star i is brought to its ring. How many degrees about it are still wanting? */
export const wanting = (i, q) => {
  const m = mul(bring(on(q, chart[i]), chart[i]), q), j = i ? 0 : 1, flat = (v) => v.map((x, k) => x - dot(v, chart[i]) * chart[i][k]);
  const a = flat(on(m, chart[j])), b = flat(chart[j]);
  return { m, phi: ((Math.atan2(dot(cross(a, b), chart[i]), dot(a, b)) * 180) / Math.PI + 360) % 360 };
};
export const home = (q) => chart.filter((c) => dot(unit(on(q, c)), c) > Math.cos((1.2 * Math.PI) / 180)).length;
export const starWords = (held, n, two) =>
  held === null
    ? "No star stands in its ring. Press one."
    : n === 9
      ? two ? "Two stars were enough. All nine stand in their rings." : "All nine stars stand in their rings. This turn was the right one."
      : `The star that you pressed is in its ring${n > 1 ? `, and so ${n === 2 ? "is one other" : `are ${n - 1} others`}` : ", and no other is"}. ${two ? "" : "Turning about it does not take it away from there."}`;

// Asking for arrows
export const hidden = [[[1, -1], [1, 1]], [[0, 1], [-2, 1]], [[2, -1], [-1, 0]], [[-1, 0], [1, 1]], [[1, 1], [-1, 1]], [[1, -2], [0, 1]]];
export const wish = [3, 2];
export const flat = (a, b) => a[0] * b[1] - a[1] * b[0] === 0;
export const enough = (asked) => asked.some((a) => asked.some((b) => !flat(a, b)));
const at = ([x, y]) => `(${minus(x)}, ${minus(y)})`;
export const askWords = (asked, g) => {
  if (!asked.length) return "Press an arrow tip on the left. On the right you see where it goes.";
  const v = asked.at(-1), old = asked.slice(0, -1);
  return `${at(v)} goes to ${at(on(g, v))}. ${old.length && !enough(old) && old.every((a) => flat(a, v)) ? "It lies on the line that you asked for already, and there you knew everything." : enough(old) ? "You could have known this before." : `${many(asked.length, "question")} so far.`}`;
};
export const guessWords = (asked, g, spot) => {
  const right = String(on(g, wish)) === String(spot), n = asked.length;
  if (!right) return enough(asked) ? "It is not there. Two of your arrows make a path to the hollow point. Go the same path on the right." : "It is not there. From what you have asked nobody could know it.";
  return enough(asked) ? (n === 2 ? "Right, and with two questions." : `Right. You asked ${n} questions. Would fewer have done?`) : "Right, but this was luck. From what you have asked nobody could know it.";
};

// Cards: numbers 0 to 26, written with three digits in base three
export const card = (i) => [Math.floor(i / 9), Math.floor(i / 3) % 3, i % 3];
export const index = ([a, b, c]) => 9 * a + 3 * b + c;
const mod3 = (x) => ((x % 3) + 3) % 3;
export const third = (i, j) => index(card(i).map((x, k) => mod3(-x - card(j)[k])));
export const renaming = (rnd = Math.random) => {
  for (;;) {
    const m = range(3).map(() => range(3).map(() => Math.floor(rnd() * 3))), s = range(3).map(() => Math.floor(rnd() * 3));
    const names = range(27).map((i) => index(on(m, card(i)).map((x, k) => mod3(x + s[k]))));
    if (new Set(names).size === 27 && names.filter((x, i) => x === i).length < 4) return names;
  }
};
/** All cards whose new name follows from those asked for. */
export const follows = (asked) => {
  const know = new Set(asked);
  for (let more = true; more; ) {
    more = false;
    for (const i of [...know]) for (const j of [...know]) if (i !== j && !know.has(third(i, j))) know.add(third(i, j)), (more = true);
  }
  return know;
};
const SIGNS = [["one", "two", "three"], ["blue", "red", "yellow"], ["disc", "square", "triangle"]];
export const cardName = (i) => {
  const [n, c, s] = card(i);
  return `${SIGNS[0][n]} ${SIGNS[1][c]} ${SIGNS[2][s]}${n ? "s" : ""}`;
};
export const cardWords = (asked, known) =>
  !asked.length ? "No name is known yet. Press a card." : known === 27 ? `You know all $27$ names. You asked for ${asked.length}.` : `You asked for ${asked.length}. You know ${known} ${known === 1 ? "name" : "names"} of $27$.`;

// Random arrows with n places
const word = (n, rnd) => range(n).reduce((s) => 2n * s + (rnd() < 0.5 ? 1n : 0n), 0n);
export const extra = (n, rnd = Math.random) => {
  const tops = new Map();
  let used = 0;
  while (tops.size < n) {
    used++;
    let v = word(n, rnd);
    while (v) {
      const k = v.toString(2).length, w = tops.get(k);
      if (!w) {
        tops.set(k, v);
        break;
      }
      v ^= w;
    }
  }
  return used - n;
};
export const expected = (n) => range(n).reduce((s, j) => s + 1 / (2 ** (j + 1) - 1), 0);
export const chanceWords = (list, n) =>
  !list.length ? `The arrows have $${n}$ places. At least $${n}$ of them are needed.` : list.length === 1 ? `This time $${n + list[0]}$ arrows came until a basis was there. ${list[0] ? `So $${list[0]}$ ${list[0] === 1 ? "was" : "were"} too many.` : "None was too many."}` : `Tried $${list.length}$ times with $${n}$ places. On the average $${(list.reduce((s, x) => s + x, 0) / list.length).toFixed(2)}$ arrows were too many. At worst it was $${Math.max(...list)}$.`;

// The plane over the field with four elements 0, 1, 2 = ω, 3 = ω + 1
const TIMES = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]];
const LINES = [[1, 0], [0, 1], [1, 1], [1, 2], [1, 3]];
/** The number of the line through 0 on which a point lies, −1 for the point 0. */
export const lineOf = ([x, y]) => (x || y ? LINES.findIndex(([a, b]) => TIMES[x][b] === TIMES[y][a]) : -1);
const four = ([a, b, c, d], [x, y]) => [TIMES[a][x] ^ TIMES[b][y], TIMES[c][x] ^ TIMES[d][y]];
const exchange = [0, 1, 3, 2];
/** Every rearrangement of the lines that a matrix makes, with the exchange of ω and ω + 1 before it or not. */
export const fiveWays = (() => {
  const all = new Map();
  for (let i = 0; i < 256; i++) {
    const m = [i & 3, (i >> 2) & 3, (i >> 4) & 3, i >> 6];
    if (!(TIMES[m[0]][m[3]] ^ TIMES[m[1]][m[2]])) continue;
    for (const swap of [false, true]) {
      const go = (p) => four(m, swap ? p.map((x) => exchange[x]) : p), key = LINES.map((l) => lineOf(go(l))).join("");
      if (!all.has(key)) all.set(key, { go, swap });
    }
  }
  return all;
})();
/** The lines 0, 1, 2 go to the three given ones. Where do 3 and 4 go, by a matrix? */
export const lastTwo = (first) => range(5).filter((x) => !first.includes(x)).map((x, _, two) => [...first, x, two.find((y) => y !== x)]).find((p) => !fiveWays.get(p.join("")).swap);
export const fiveWords = (first, swapped) => (first.length < 3 ? `Press the line to which line $${first.length + 1}$ goes.` : swapped ? "The last two have changed places. No matrix does this. It is done by first exchanging $\\omega$ and $\\omega + 1$ in both coordinates, and then a matrix." : "The last two lines had no choice. A matrix does this, and the rearrangement is even.");

// The keyhole. A room is a start and a rule a(k+2) = p a(k+1) + q a(k)
export const rooms = [{ a: [2, 1], p: 1, q: 1 }, { a: [3, 1], p: 2, q: -3 }, { a: [0, 1], p: -1, q: -1 }, { a: [1, 3], p: 3, q: 1 }, { a: [1, 2], p: 2, q: 0 }, { a: [1, -1], p: -2, q: 1 }];
export const shown = ({ a, p, q }, n) => {
  const s = [...a];
  while (s.length < n) s.push(p * s.at(-1) + q * s.at(-2));
  return s;
};
export const guessed = (seen, p, q) => seen.map((_, k) => (k < 2 ? null : p * seen[k - 1] + q * seen[k - 2]));
export const fits = (seen, p, q) => guessed(seen, p, q).every((x, k) => x === null || x === seen[k]);
export const rules = range(49).map((i) => [(i % 7) - 3, Math.floor(i / 7) - 3]);
export const holeWords = (seen, p, q) => {
  const n = rules.filter((r) => fits(seen, ...r)).length;
  if (seen.length === 2) return "Two numbers are seen. Every rule still fits. Look once more.";
  const all = `Of the $49$ rules on the two sliders ${n === 1 ? "one fits" : `$${n}$ fit`}.`;
  return `${fits(seen, p, q) ? "Your rule fits all that you have seen." : "Your rule does not fit."} ${all}${seen.length > 4 && n > 1 && fits(seen, p, q) ? " They all go on in the same way." : ""}`;
};

// Three slides on squares. The picture has the places −10…10
export const R = 10;
export const paint = (x, y) => (y < -5 ? 1 : y < -1 && Math.abs(x) <= 8 + (y + 1) ? 3 : x === 0 && y < 9 ? 3 : x > 0 && y >= 0 && y < 9 && x <= 8 - y ? 2 : x < 0 && y >= 0 && y < 7 && -x <= (7 - y) * 0.7 ? 4 : 0);
export const squares = range(441).map((i) => [(i % 21) - R, Math.floor(i / 21) - R]);
export const slid = (list, k, angle) => {
  const t = Math.tan(angle / 2), s = Math.sin(angle);
  return list.map(([x, y]) => (k === 1 ? [x, y + Math.round(s * x)] : [x - Math.round(t * y), y]));
};
export const slideWords = (k, angle, list) => {
  const turned = squares.filter(([x, y], i) => Math.hypot(list[i][0] - (x * Math.cos(angle) - y * Math.sin(angle)), list[i][1] - (x * Math.sin(angle) + y * Math.cos(angle))) < 1.5).length;
  return ["The photograph has $441$ squares.", "The rows have been pushed sideways. The middle row stays.", "Now the columns have been pushed up and down.", `The rows again, and the photograph is turned. All $441$ squares are still there, and ${turned === 441 ? "each is" : `$${turned}$ of them are`} less than one and a half squares from the exact place.`][k];
};

// Two movements in three rooms
const small = (rnd) => Math.floor(rnd() * 5) - 2;
const P = [[[2, 1], [1, 1]], [[1, 1], [0, 1]], [[1, 0], [-1, 1]], [[1, -1], [1, 0]], [[1, 2], [0, 1]], [[1, 0], [2, 1]]];
const big = (g) => Math.max(...g.flat().map(Math.abs));
export const threeRooms = (rnd = Math.random) => {
  const pick = () => P[Math.floor(rnd() * P.length)];
  for (;;) {
    const A = [[small(rnd), small(rnd)], [small(rnd), small(rnd)]], B = [[small(rnd), small(rnd)], [small(rnd), small(rnd)]], p = pick(), q = pick(), r = pick();
    const same = [conj(p, A), conj(p, B)], odd = [conj(q, A), conj(q, conj(r, B))];
    const D = mul(A, B), E = mul(B, A);
    if (!det2(D.map((row, i) => row.map((x, j) => x - E[i][j]))) || trace(D) === trace(mul(...odd)) || Math.abs(det2(D)) !== 1) continue;
    if (Math.max(...same.map(big), ...odd.map(big)) > 6 || String(same) === String([A, B])) continue;
    const list = [[A, B], same, odd], o = Math.floor(rnd() * 3);
    [list[2], list[o]] = [list[o], list[2]];
    return { list, odd: o };
  }
};
export const value = (word, [a, b]) => trace([...word].map((c) => (c === "A" ? a : b)).reduce(mul));
export const five = (t, d, s, e, m) => {
  // products of 1, A, B, AB from the right by A and by B, as [1, A, B, AB]
  const byB = ([x, y, z, w]) => [-z * e, -w * e, x + z * s, y + w * s];
  const byA = ([x, y, z, w]) => {
    // B A = −AB + sA + tB + (m − ts), and AB A = A(BA) with A² = tA − d
    const c = m - t * s;
    return [-d * y + c * z - d * s * w, x + t * y + s * z + (t * s + c) * w, t * z + d * w, -z];
  };
  return (word) => {
    const [x, y, z, w] = [...word].reduce((v, c) => (c === "A" ? byA(v) : byB(v)), [1, 0, 0, 0]);
    return 2 * x + t * y + s * z + m * w + 0;
  };
};
export const pairWords = (word, vals, tried) => (!word ? "Build a word. Its trace is shown in every room." : new Set(vals).size === 1 ? `The word ${word} has the same trace in all three rooms.` : `The word ${word} tells one room from the other two.`);
export const oddWords = (right, seen) => (right ? (seen ? "Yes. This room holds another pair." : "Yes, but no word that you tried has shown it.") : "No. This room and one other hold the same pair under different names.");
