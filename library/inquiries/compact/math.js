// What the pieces calculate and say. Plain functions, so that check.mjs can test them.
export const many = (n, one, more = `${one}s`) => `${big(n)} ${n === 1 ? one : more}`;
export const big = (n) => String(Math.round(n)).replace(/\B(?=(\d{3})+$)/g, " ");

// ---- the box of balls: box[m] is how many balls bear the number m
export const boxOf = (m) => Array.from({ length: 6 }, (_, i) => (i === m ? 1 : 0));
/** Take out balls with the number m, one or all, and put in k balls with the number m - 1 for each. */
export function take({ box, steps }, m, k, all) {
  const n = all ? box[m] : Math.min(1, box[m]), next = [...box];
  next[m] -= n;
  if (m > 1) next[m - 1] += n * k;
  return { box: next, steps: steps + n };
}
export const full = (box) => box.reduce((s, x) => s + x, 0);
export const ballWords = ({ box, steps }) => (full(box) ? `${many(steps, "step")} so far. In the box ${full(box) === 1 ? "is" : "are"} ${many(full(box), "ball")}.` : `The box is empty after ${many(steps, "step")}. The game is over.`);

// ---- questions about streams. A question gets a function that looks at a place, counted from 1.
export const questions = {
  hidden: { text: "Read the first three places as a number $n$ in base two. Is there a $1$ at the place $4 + n$, and a $1$ at the first place, too?", ask: (at) => { const n = 4 * at(1) + 2 * at(2) + at(3); return at(4 + n) === 1 && at(1) === 1; } },
  three: { text: "Are the first three places all different from one another?", ask: (at) => at(1) !== at(2) && at(1) !== at(3) && at(2) !== at(3) },
  five: { text: "Are there five ones among the first eight places, and nowhere two of them side by side?", ask: (at) => { let ones = 0; for (let i = 1; i <= 8; i++) if (at(i)) { if (i > 1 && at(i - 1)) return false; ones++; } return ones === 5; } },
  mirror: { text: "Do the places $1$ to $6$ read the same backwards, with exactly four ones, and is the place $7$ different from the place $1$?", ask: (at) => { let ones = 0; for (let i = 1; i <= 3; i++) { if (at(i) !== at(7 - i)) return false; ones += 2 * at(i); } return ones === 4 && at(7) !== at(1); } },
};
export const newSearch = () => ({ told: [], runs: 0, looks: 0, answer: null, over: false, seen: [] });
/** Ask once more. `told` is the list of [place, digit] in the order in which they were looked at. */
export function askOnce(s, ask) {
  if (s.over) return s;
  const told = s.told.map((x) => [...x]);
  if (s.runs) {
    while (told.length && told.at(-1)[1] === 1) told.pop();
    told.at(-1)[1] = 1;
  }
  const at = (i) => {
    let hit = told.find(([p]) => p === i);
    if (!hit) told.push((hit = [i, 0]));
    return hit[1];
  };
  const answer = ask(at);
  return { told, runs: s.runs + 1, looks: Math.max(s.looks, told.length), answer, over: answer || told.every(([, d]) => d === 1) };
}
export const searchWords = (s) => {
  if (!s.runs) return "Nobody has asked yet.";
  const asked = `Asked ${s.runs === 1 ? "once" : `${s.runs} times`}, and never read more than ${many(s.looks, "different place")}.`;
  if (s.answer) return `Yes. Each stream with these places has the answer yes. ${asked}`;
  return s.over ? `No. The search is over: no stream has the answer yes. ${asked}` : `No. ${asked}`;
};

// ---- umbrellas
const third = 1 / 3;
export const sizes = {
  equal: { name: "All equal", r: () => 0.2, spots: [] },
  left: { name: "Smaller towards the left", r: (x) => (x === 0 ? 0.04 : x / 2), spots: [0] },
  third: { name: "Smaller towards one third", r: (x) => (x === third ? 0.03 : Math.abs(x - third) / 2), spots: [third] },
  none: { name: "Nobody at one third", r: (x) => (x === third ? 0 : Math.abs(x - third) / 2), spots: [third] },
};
/** Somebody in the piece from u to v whose umbrella covers it, or null. */
export function keeper({ r, spots }, size, u, v) {
  const list = [...spots.filter((x) => x >= u && x <= v), (u + v) / 2, ...Array.from({ length: 9 }, (_, i) => u + (i * (v - u)) / 8)];
  let best = null;
  for (const x of list) {
    const spare = size * r(x) - Math.max(x - u, v - x);
    if (spare > 1e-12 && (!best || spare > best.spare)) best = { x, r: size * r(x), spare };
  }
  return best;
}
export const wholeStreet = (kind, size) => [{ u: 0, v: 1, by: keeper(kind, size, 0, 1) }];
export const cutAgain = (list, kind, size) => list.flatMap((p) => {
  if (p.by) return [p];
  const m = (p.u + p.v) / 2;
  return [[p.u, m], [m, p.v]].map(([u, v]) => ({ u, v, by: keeper(kind, size, u, v) }));
});
export const umbrellaWords = (list, kind, cuts) => {
  const open = list.filter((p) => !p.by).length;
  if (!open) return `Done. ${list.length === 1 ? "One person is" : `${list.length} people are`} enough, one for each piece.`;
  if (cuts >= 14) return "One can go on for ever: the piece at one third is always without its person.";
  return `${many(list.length, "piece")}. ${open === 1 ? "One of them has" : `${open} of them have`} no keeper yet.`;
};

// ---- the hinge: two fixed sides and the angle between them, in degrees
export const sides = [190, 140];
export const triangle = (deg) => 0.5 * sides[0] * sides[1] * Math.sin((deg * Math.PI) / 180);
export const hingeWords = (deg) => {
  const share = (100 * triangle(deg)) / triangle(90);
  return `The angle at P is ${deg}°. The triangle has ${deg === 90 ? "100" : `about ${share.toFixed(share > 99 ? 2 : 1)}`} % of the largest area that it can have. The length of the fence and the areas of the sickles are the same as before.`;
};

// ---- forms on squared paper; the large square goes from 0 to 1
export const egg = Array.from({ length: 48 }, (_, i) => {
  const w = (2 * Math.PI * i) / 48;
  return [0.3 * Math.cos(w) * (1 + 0.18 * Math.sin(w)), 0.21 * Math.sin(w) + 0.05 * Math.cos(w)];
});
export const moved = (form, [x, y], size) => form.map(([a, b]) => [x + size * a, y + size * b]);
/** Does the form without dents meet the square with the corner (x, y) and the side h? */
export function meets(form, x, y, h) {
  const corners = [[x, y], [x + h, y], [x + h, y + h], [x, y + h]], apart = (nx, ny) => {
    const p = form.map(([a, b]) => a * nx + b * ny), q = corners.map(([a, b]) => a * nx + b * ny);
    return Math.max(...p) < Math.min(...q) - 1e-12 || Math.max(...q) < Math.min(...p) - 1e-12;
  };
  if (apart(1, 0) || apart(0, 1)) return false;
  for (let i = 0; i < form.length; i++) {
    const [a, b] = form[i], [c, d] = form[(i + 1) % form.length];
    if (apart(d - b, a - c)) return false;
  }
  return true;
}
export const table = (form, n) => Array.from({ length: n * n }, (_, k) => meets(form, (k % n) / n, Math.floor(k / n) / n, 1 / n));
const toSegment = ([x, y], [a, b], [c, d]) => {
  const l = (c - a) ** 2 + (d - b) ** 2, t = Math.max(0, Math.min(1, ((x - a) * (c - a) + (y - b) * (d - b)) / l));
  return Math.hypot(x - a - t * (c - a), y - b - t * (d - b));
};
const inside = (p, form) => form.every(([a, b], i) => {
  const [c, d] = form[(i + 1) % form.length];
  return (c - a) * (p[1] - b) - (d - b) * (p[0] - a) >= 0;
});
const reach = (K, L) => Math.max(...K.map((p) => (inside(p, L) ? 0 : Math.min(...L.map((q, i) => toSegment(p, q, L[(i + 1) % L.length]))))));
/** How far two forms without dents are from each other; it is enough to look at the corners. */
export const distance = (K, L) => Math.max(reach(K, L), reach(L, K));
export const cellWords = (a, b, n, d) => {
  const wrong = a.filter((x, i) => x !== b[i]).length, side = `1/${n}`;
  return `${wrong ? `${many(wrong, "square")} ${wrong === 1 ? "is" : "are"} met by only one of the forms.` : "Both forms have the same table."} The squares have the side ${side}, and the distance of the forms is ${d === 0 ? "0" : d < 0.0005 ? "positive and less than 0.0005" : `about ${d.toFixed(3)}`}.`;
};

// ---- endless texts, as far as one likes
export const texts = {
  morse: { name: "First text", letter: (() => (i) => { let n = i, s = 0; while (n) (s ^= n & 1), (n >>= 1); return s; })() },
  gold: { name: "Second text", letter: (() => { let w = [0]; return (i) => { while (w.length <= i) w = w.flatMap((x) => (x ? [0] : [0, 1])); return w[i]; }; })() },
  rare: { name: "Third text", letter: (i) => { let n = 1, at = 0; while (at + n < i) (at += n + 1), n++; return i === at + n ? 1 : 0; } },
};
export const beginning = (name, n) => Array.from({ length: n }, (_, i) => texts[name].letter(i));
/** The places among the first n letters at which the part begins. */
export function places(letters, start, length) {
  const part = letters.slice(start, start + length).join(""), all = letters.join(""), out = [];
  for (let i = all.indexOf(part); i >= 0; i = all.indexOf(part, i + 1)) out.push(i);
  return out;
}
export const wait = (list) => list.slice(1).reduce((m, x, i) => Math.max(m, x - list[i]), 0);
export const returnWords = (letters, start, length) => {
  const part = letters.slice(start, start + length).join(""), say = (n) => {
    const w = wait(places(letters.slice(0, n), start, length));
    return w ? `${big(w)} letters` : "not known, for it comes only once";
  };
  return `The part ${part}. The longest wait from one place to the next is, among the first 1 000 letters: ${say(1000)}; among the first 10 000: ${say(10000)}.`;
};

// ---- the road
/** The cost of a road that is level, climbs evenly from a to b by 2, and is level again. */
export const cost = (a, b, even) => (even ? 4 / (b - a) : (4 * (b ** 3 - a ** 3)) / (3 * (b - a) ** 2));
/** At the same price everywhere only the straight road costs 2, so no other cost is shown as 2. */
const price = (v, even) => (even && v === 2 ? "exactly 2" : even && v.toFixed(4) === "2.0000" ? "a little above 2" : `about ${v.toFixed(4)}`);
export const roadWords = (a, b, even, best) => `This road costs ${price(cost(a, b, even), even)}. Your cheapest so far: ${price(best, even)}. Costs are rounded to four decimal places.`;
/** ε as a part of r, in percent. */
export const partWords = (eps) => `${(100 * eps) % DISC ? "about " : ""}${Math.round((100 * eps) / DISC)} %`;

// ---- the point q between k and d, for a disc of the radius DISC about 0
export const DISC = 70;
export const oval = (v) => [205 * Math.cos(v) + 10, -118 * Math.sin(v)];
export const squeezed = (turn, eps, tilt) => {
  const v = (turn * Math.PI) / 180, k = oval(v), across = Math.atan2(-Math.sin(v) / 118, Math.cos(v) / 205) + (tilt * Math.PI) / 180;
  const n = [Math.cos(across), Math.sin(across)], p = k.map((c) => c * (1 - eps / DISC));
  return { k, p, n, d: n.map((c) => c * DISC), q: p.map((c, i) => c + eps * n[i]) };
};
export const insideOval = ([x, y]) => ((x - 10) / 205) ** 2 + (y / 118) ** 2 <= 1 + 1e-9;
