// The mathematics of the pieces, without a page.
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const mod = (x, n) => ((x % n) + n) % n;
export const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
/** The divisor g of the text: g = m for a = 0. */
export const common = (a, m) => gcd(a, m) || m;
export const frac = (p, q) => {
  if (!p) return "0";
  const g = gcd(p, q), s = p < 0 ? "-" : "", n = Math.abs(p) / g;
  return q / g === 1 ? `${s}${n}` : `${s}\\frac{${n}}{${q / g}}`;
};
/** The columns of the first piece, in an order that tells nothing. */
export const hidden = [2, 5, 0, 3, 1, 4];
/** Does the turn by t places with the lift l/12 bring the column a with six places to itself? */
export const fits = (a, t, l) => mod(l - 2 * t * a, 12) === 0;
export const columnWords = (a, t, l) => {
  const how = `${t ? "Turned by one place" : "Not turned"}, lifted by $${frac(l, 12)}$.`;
  if (!t && !l) return "Nothing has been done yet.";
  if (!fits(a, t, l)) return `${how} The full balls do not cover the hollow ones.`;
  return `${how} Every ball covers a ball.${t ? " Do other lifts fit too?" : " A whole step always fits. Now turn as well."}`;
};

/** The motion that leads k places on in the column a with m places, with its only lift from 0 up to, but not including, one step: how often until it is over the same place, and how many steps higher it is then. */
export const motion = (m, a, k) => {
  const lift = mod(k * a, m), times = m / gcd(k, m);
  return { lift, times, up: (times * lift) / m };
};
export const motionWords = (m, a, k) => {
  const { lift, times, up } = motion(m, a, k), first = `${k} ${k === 1 ? "place" : "places"} on, and a lift by $${frac(lift, m)}$.`;
  if (!k) return "No turn and no lift. Nothing has moved.";
  return up ? `${first} After ${times} times it is over the same place, but ${up} ${up === 1 ? "step" : "steps"} higher. So it never comes back.` : `${first} A pure turn. After ${times} times nothing has moved.`;
};
/** The heights of all balls from 0 up to `top`, in parts of 1/m. */
export const heights = (m, a, top) => [...new Set(range(m).flatMap((k) => range(top + 1).map((n) => mod(k * a, m) + n * m)))].filter((h) => h <= top * m).sort((x, y) => x - y);
/** How many places on is the ball that stands next higher? */
export const higher = (m, a) => range(m).slice(1).find((k) => mod(k * a, m) === common(a, m) % m) ?? 1;

/** The carry of a choice s of numbers over the places 0..n-1: whole steps. */
export const carry = (s, c, d) => (s[c] + s[d] - s[(c + d) % s.length]) / s.length;
export const carries = (s) => range(s.length).flatMap((c) => range(s.length).filter((d) => carry(s, c, d)).map((d) => [c, d])).length;
export const next = (d, place) => (d === place ? place - 10 : d === place - 10 ? place + 10 : place);
export const digitWords = (s) => {
  const n = carries(s);
  return `${n} of the 100 pairs have a carry.${n === 45 && s.every((d, i) => d === i) ? " These are the usual digits." : n === 25 ? " Can it be done with fewer?" : ""}`;
};

export const addWords = (a, b) => {
  const c = mod(a + b, 6);
  return c ? `The third column climbs by $${frac(c, 6)}$ from place to place.` : "The third column is flat. It can be brought to itself by a turn without a lift.";
};

// the vote: over each of n places stands t[c] steps above c times the screw, and n times the screw is a steps
export const over = (t, a, c, d) => t[c] + t[d] - t[(c + d) % t.length] + (c + d >= t.length ? a : 0);
export const bad = (t, a) => range(t.length).flatMap((c) => range(t.length).filter((d) => over(t, a, c, d))).length;
export const opinion = (t, a, c, u) => t[(c + u) % t.length] - t[u] - (c + u >= t.length ? a : 0);
/** The most frequent opinion on the place c, how many places have it, and whether another one is as frequent. Then the opinion with the smallest offset wins, that is, the one nearest to c times the screw, and after that the one that is read first, in the order of the places. */
export const poll = (t, a, c) => {
  const n = new Map();
  for (const u of range(t.length)) n.set(opinion(t, a, c, u), (n.get(opinion(t, a, c, u)) ?? 0) + 1);
  const [first, second] = [...n].sort((x, y) => y[1] - x[1] || Math.abs(x[0]) - Math.abs(y[0]));
  return [...first, second?.[1] === first[1]];
};
export const vote = (t, a) => range(t.length).map((c) => poll(t, a, c));
export const shareWords = (t, a) => {
  const n = t.length, b = bad(t, a), all = n * n;
  return b ? `${b} of the ${all} pairs have a carry. This is ${b * 9 < 2 * all ? "less" : b * 9 === 2 * all ? "exactly as much" : "more"} than two ninths, which would be ${(2 * all) / 9}.`.replace("exactly as much than", "exactly as much as") : `None of the ${all} pairs has a carry.`;
};
export const voteWords = (t, a) => {
  const v = vote(t, a), r = v.map((x) => x[0]), n = bad(r, a), least = Math.min(...v.map((x) => x[1])), ties = v.filter((x) => x[2]).length;
  return `The places have voted. The weakest winner has ${least} of ${t.length} votes. ${ties ? `For ${ties} ${ties === 1 ? "place" : "places"} several opinions were equally frequent. Then the height nearest to the thick line was taken, and among those equally near the one that was read first. ` : ""}${n ? `The new choice has a carry in ${n} pairs.` : "The new choice has no carry at all."}`;
};

// ribbons: a motion is [sign of x, sign of y, shift in quarters of a step]
export const moves = { long: [1, -1, 0], glide: [1, -1, 2], upright: [-1, 1, 0], turn: [-1, -1, 0], beside: [-1, -1, 2] };
/** All motions modulo whole steps that follow from the chosen ones. */
export const closure = (names) => {
  const all = [[1, 1, 0]], has = (g) => all.some((h) => h.every((x, i) => x === g[i]));
  for (let i = 0; i < all.length; i++) for (const n of names) {
    const [e, d, p] = moves[n], [f, c, q] = all[i], g = [e * f, d * c, mod(e * q + p, 4)];
    if (!has(g)) all.push(g);
  }
  return all;
};
export const kinds = ["shifts only", "with the long reflection", "with a glide", "with upright mirrors", "with half turns", "with all four places and a pure long reflection", "with all four places and only glides over “long”"];
/** The number of the kind, from 0 to 6, and whether half a step was a shift too. */
export const kind = (names) => {
  const all = closure(names), place = (e, d) => all.some((g) => g[0] === e && g[1] === d), pure = all.some((g) => g[0] === 1 && g[1] === -1 && g[2] === 0), half = all.some((g) => g[0] === 1 && g[1] === 1 && g[2] === 2);
  const [l, u, t] = [place(1, -1), place(-1, 1), place(-1, -1)];
  return { half, n: l && u ? (pure ? 5 : 6) : l ? (pure ? 1 : 2) : u ? 3 : t ? 4 : 0 };
};
export const ribbonWords = (names, found) => {
  const { n, half } = kind(names);
  return `A ribbon ${kinds[n]}.${half ? " A shift by half a step fits too, so its step is only half as long. The marks keep the old measure: ¼ is now half a new step from 0." : ""} You have found ${found.size} ${found.size === 1 ? "kind" : "kinds"}.`;
};

// halving
/** Name, gifts, and what one has if nothing changes any more (from the third day on), for lists that are known to stay constant. Of the last list only the days that are shown are fixed, so nothing is said about later days. */
export const lists = [["1, 1, 0, 0, 0, …", (k) => +(k <= 2), 0], ["1, 0, 1, 0, 1, …", (k) => k % 2], ["1, 1, 1, 1, 1, …", () => 1, 1], ["0, 1, 1, 0, 1, …", (k) => +[2, 3, 5, 8, 9, 11, 12].includes(k)]];
/** What one has after each day, until it cannot be halved; at most `days` days. */
export const game = (b, gift, days) => {
  const out = [b];
  for (let k = 1; k <= days; k++) {
    const x = out[k - 1] + gift(k);
    if (mod(x, 2)) break;
    out.push(x / 2);
  }
  return out;
};
export const DAYS = 12;
export const gameWords = (b, [, gift, rest]) => {
  const g = game(b, gift, DAYS), n = g.length - 1;
  if (n === DAYS) return `You last all ${DAYS} days that are shown.${g[DAYS] === rest ? " Nothing changes any more." : " How will it go on?"}`;
  const x = g[n] + gift(n + 1);
  return `You last ${n} ${n === 1 ? "day" : "days"}. On day ${n + 1} you have $${g[n]}${gift(n + 1) ? " + 1" : ""}${gift(n + 1) ? ` = ${x}` : ""}$, and this is odd.`;
};
