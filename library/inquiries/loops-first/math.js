// What the pieces calculate. No drawing here, so that check.mjs can test it.

const TAU = 2 * Math.PI;
export const say = (x, n = 2) => {
  const t = n ? x.toFixed(n).replace(/\.?0+$/, "") : x.toFixed(0);
  return (t === "-0" ? "0" : t).replace("-", "−");
};
/** With "about" before it, if it had to be rounded to two places. */
const told = (x) => `${Math.abs(x * 100 - Math.round(x * 100)) > 1e-6 ? "about " : ""}${say(x)}`;
const mod = (a, n) => ((a % n) + n) % n;

// ---- closed lines, as lists of points of the square from 0 to 1, with y upwards
const curve = (f, n = 240) => Array.from({ length: n }, (_, i) => f((TAU * i) / n));
export const lines = {
  ring: { name: "Ring", points: curve((t) => [0.5 + 0.34 * Math.sin(t), 0.5 + 0.34 * Math.cos(t)].map((v, i) => (i ? v : 1 - v))) },
  eight: { name: "Eight", points: curve((t) => [0.5 + 0.4 * Math.sin(t), 0.5 + 0.38 * Math.sin(2 * t)]) },
  loop: { name: "Ring with a loop", points: curve((t) => [0.44 + 0.17 * (Math.cos(t) + 1.6 * Math.cos(2 * t)), 0.5 + 0.17 * (Math.sin(t) + 1.6 * Math.sin(2 * t))]) },
  flower: { name: "Flower", points: curve((t) => [0.5 + 0.16 * Math.cos(t) + 0.26 * Math.cos(-2 * t), 0.5 + 0.16 * Math.sin(t) + 0.26 * Math.sin(-2 * t)]) },
};

/** The same number of points at equal distances along the line. */
export const even = (pts, n = 240) => {
  const len = [0];
  pts.forEach((p, i) => {
    const q = pts[(i + 1) % pts.length];
    len.push(len[i] + Math.hypot(q[0] - p[0], q[1] - p[1]));
  });
  const all = len.at(-1);
  if (!(all > 0)) return Array.from({ length: n }, () => [...pts[0]]);
  let k = 0;
  return Array.from({ length: n }, (_, i) => {
    const s = (all * i) / n;
    while (len[k + 1] <= s) k++;
    const p = pts[k], q = pts[(k + 1) % pts.length], u = (s - len[k]) / (len[k + 1] - len[k] || 1);
    return [p[0] + u * (q[0] - p[0]), p[1] + u * (q[1] - p[1])];
  });
};

/** A finger is not a car: each point becomes a mean of its neighbours. */
export const smooth = (pts, times = 14) => {
  let out = pts;
  const n = pts.length;
  for (let k = 0; k < times; k++) out = out.map((p, i) => [0, 1].map((c) => (out[(i + n - 1) % n][c] + 2 * p[c] + out[(i + 1) % n][c]) / 4));
  return out;
};
export const fromFinger = (pts) => even(smooth(even(pts))).map((p) => p.map((v) => Math.round(v * 1e7) / 1e7));
/** Can one make a line of this stroke? It needs three different points. */
export const enough = (pts) => new Set(pts.map(String)).size > 2;
/** Is the line too small on the sheet to show its direction? */
export const tiny = (pts) => {
  const wide = [0, 1].map((c) => Math.max(...pts.map((p) => p[c])) - Math.min(...pts.map((p) => p[c])));
  return Math.max(...wide) < 0.05 || pts.reduce((s, p, i) => s + Math.hypot(p[0] - pts[(i + 1) % pts.length][0], p[1] - pts[(i + 1) % pts.length][1]), 0) < 0.25;
};

/** How often the line goes round the dot a. */
export const around = (pts, a) => {
  let n = 0;
  pts.forEach((p, i) => {
    const q = pts[(i + 1) % pts.length], up = p[1] <= a[1], down = q[1] <= a[1];
    if (up === down) return;
    const x = p[0] + ((a[1] - p[1]) / (q[1] - p[1])) * (q[0] - p[0]);
    if (x > a[0]) n += up ? 1 : -1;
  });
  return n;
};

/** On the level y: the stretches between the crossings, each with its number, from the left. */
export const level = (pts, y) => {
  const cuts = [];
  pts.forEach((p, i) => {
    const q = pts[(i + 1) % pts.length], up = p[1] <= y, down = q[1] <= y;
    if (up !== down) cuts.push([p[0] + ((y - p[1]) / (q[1] - p[1])) * (q[0] - p[0]), up ? 1 : -1]);
  });
  cuts.sort((a, b) => a[0] - b[0]);
  let n = 0;
  return cuts.slice(0, -1).map(([x, s], i) => ((n -= s), [x, cuts[i + 1][0], n]));
};

/** The distance from the dot a to the straight piece from p to q. */
const gap = (a, p, q) => {
  const v = [q[0] - p[0], q[1] - p[1]], l = v[0] ** 2 + v[1] ** 2;
  const u = l ? Math.max(0, Math.min(1, ((a[0] - p[0]) * v[0] + (a[1] - p[1]) * v[1]) / l)) : 0;
  return Math.hypot(p[0] + u * v[0] - a[0], p[1] + u * v[1] - a[1]);
};
/** The distance from the dot a to the closed line. */
const away = (pts, a) => Math.min(...pts.map((p, i) => gap(a, p, pts[(i + 1) % pts.length])));
const bend = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
/** Do the straight pieces from a to b and from c to d have a point in common? */
const touch = (a, b, c, d) =>
  [0, 1].every((k) => Math.max(a[k], b[k]) >= Math.min(c[k], d[k]) && Math.max(c[k], d[k]) >= Math.min(a[k], b[k])) &&
  bend(a, b, c) * bend(a, b, d) <= 0 && bend(c, d, a) * bend(c, d, b) <= 0;
/** One good place for the number of each region: the dot of a grid that lies deepest in it. From dot to dot one never steps over the line. */
export const labels = (pts, size = 48, deep = 0.035) => {
  const at = (i) => (i + 0.5) / size, num = [], room = [];
  for (let j = 0; j < size; j++) {
    const row = level(pts, at(j));
    for (let i = 0; i < size; i++) {
      const x = at(i), hit = row.find(([a, b]) => a < x && x <= b);
      num.push(hit ? hit[2] : 0);
      room.push(away(pts, [x, at(j)]));
    }
  }
  const seen = new Set(), out = [];
  num.forEach((v, start) => {
    if (seen.has(start)) return;
    const pile = [start];
    let best = start, edge = false;
    seen.add(start);
    while (pile.length) {
      const c = pile.pop(), i = c % size, j = (c - i) / size;
      if (room[c] > room[best]) best = c;
      if (i === 0 || j === 0 || i === size - 1 || j === size - 1) edge = true;
      for (const [a, b] of [[i + 1, j], [i - 1, j], [i, j + 1], [i, j - 1]]) {
        const d = b * size + a;
        if (a >= 0 && b >= 0 && a < size && b < size && !seen.has(d) && num[d] === v && room[d] > 0.006 && !pts.some((p, k) => touch([at(i), at(j)], [at(a), at(b)], p, pts[(k + 1) % pts.length]))) (seen.add(d), pile.push(d));
      }
    }
    if (room[best] > deep && !(v === 0 && edge)) out.push({ at: [at(best % size), at(Math.floor(best / size))], n: v });
  });
  return out;
};
export const drawWords = (pts) => {
  const all = [...new Set([0, ...labels(pts).map((l) => l.n)])].sort((a, b) => a - b).map((n) => say(n, 0));
  return `The numbers of the larger regions: ${all.join(", ")}.`;
};

/** The area of all regions, each counted with its number. */
export const area = (pts) => pts.reduce((s, p, i) => s + (p[0] * pts[(i + 1) % pts.length][1] - pts[(i + 1) % pts.length][0] * p[1]) / 2, 0);

// ---- the direction of the pencil
const step = (p, q) => Math.atan2(q[1] - p[1], q[0] - p[0]);
const near = (d) => d - TAU * Math.round(d / TAU);
/** After each side: how far the direction has turned, in rounds. The last entry is the turning number. */
export const turned = (pts) => {
  const n = pts.length, dir = pts.map((p, i) => step(p, pts[(i + 1) % n])), out = [0];
  for (let i = 1; i <= n; i++) out.push(out[i - 1] + near(dir[i % n] - dir[i - 1]) / TAU);
  return out;
};
/** Does the pencil stand still on the side i? Then it has no direction there. */
export const still = (pts, i) => ((p, q) => Math.hypot(q[0] - p[0], q[1] - p[1]) < 1e-9)(pts[i % pts.length], pts[(i + 1) % pts.length]);
/** The first step at which the direction is not clear: the pencil stands still, or it turns back sharply. */
export const unclear = (pts) => {
  const n = pts.length, side = (i) => [0, 1].map((c) => pts[(i + 1) % n][c] - pts[i % n][c]);
  if (still(pts, 0)) return 0;
  for (let i = 1; i <= n; i++) if (still(pts, i) || Math.abs(near(step([0, 0], side(i)) - step([0, 0], side(i - 1)))) > 0.8 * Math.PI) return i;
  return Infinity;
};
export const turning = (pts) => Math.round(turned(pts).at(-1));
export const turnWords = (pts, i) => {
  if (tiny(pts)) return "The line has become too small to show its direction. Draw a larger one.";
  if (still(pts, i)) return "The pencil is standing still here, so it has no direction. Draw a line without stops.";
  const bad = unclear(pts);
  if (i === bad) return "Here the pencil turns back sharply, so it is not clear to which side the direction turns. Draw a line without stops and without sharp turns back.";
  if (i > bad) return `${i >= pts.length ? "The pencil is back. " : ""}The arrow shows the direction here. But at an earlier place the pencil stopped or turned back sharply, so it is not clear how far the direction has turned in all.`;
  const t = turned(pts), end = i >= pts.length;
  return end ? `The pencil is back. Its turning number is ${say(turning(pts), 0)}.` : `So far the direction has turned by ${told(t[i])} ${["1", "−1"].includes(say(t[i])) ? "round" : "rounds"}.`;
};
/** How often the line crosses itself. */
export const crossings = (pts) => {
  const n = pts.length, out = [];
  for (let i = 0; i < n; i++)
    for (let j = i + 2; j < n; j++) {
      if (i === 0 && j === n - 1) continue;
      const a = pts[i], b = pts[i + 1], c = pts[j], d = pts[(j + 1) % n];
      const D = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]);
      if (!D) continue;
      const s = ((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0])) / D, u = ((c[0] - a[0]) * (b[1] - a[1]) - (c[1] - a[1]) * (b[0] - a[0])) / D;
      if (s >= 0 && s < 1 && u >= 0 && u < 1) out.push({ i, j, at: [a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1])] });
    }
  return out;
};

// ---- a coin with the radius 1 rolls round a coin with the radius R; way = part of the round, from 0 to 1
export const roll = (R, way, inside) => {
  const w = TAU * way, far = inside ? R - 1 : R + 1;
  return { centre: [far * Math.sin(w), far * Math.cos(w)], touch: [R * Math.sin(w), R * Math.cos(w)], rounds: inside ? (R - 1) * way : (R + 1) * way };
};
export const coinWords = (R, way, inside) => {
  const { rounds } = roll(R, way, inside);
  return `${way >= 1 ? "It is back, and the coin has turned" : "So far the coin has turned"} ${told(rounds)} ${rounds === 1 ? "time" : "times"}.`;
};

// ---- the screen: two lines with whole numbers, the dark one bent
export const pairs = ["1 0", "0 1", "1 1", "1 2", "2 1", "3 1", "1 −1", "2 −1", "0 0"];
export const numbers = (name) => name.replace("−", "-").split(" ").map(Number);
export const dark = ([p, q], bend, t) => {
  const w = bend * 0.55;
  return [0.13 + p * t + w * (Math.sin(TAU * 2 * t) * 0.6 + Math.sin(TAU * t) * 0.35), 0.21 + q * t + w * (Math.sin(TAU * 3 * t) * 0.5 - (1 - Math.cos(TAU * t)) * 0.3)];
};
export const bright = ([r, s], t) => [0.4 + r * t, 0.37 + s * t];
/** The moments at which the dark line is on the bright one: h − c passes a whole number. */
export const meetings = (one, two, bend, n = 6000) => {
  const [r, s] = two, c = s * 0.4 - r * 0.37, h = (t) => {
    const [x, y] = dark(one, bend, t);
    return s * x - r * y - c;
  };
  const out = [];
  let old = h(0);
  for (let i = 1; i <= n; i++) {
    const now = h(i / n), lo = Math.min(old, now), hi = Math.max(old, now);
    for (let k = Math.ceil(lo); k < hi; k++) out.push((i - 1 + (hi > lo ? Math.abs((k - old) / (now - old)) : 0)) / n);
    old = now;
  }
  return out;
};
/** The meetings as marks on the screen of the width 1: those too close together for two marks share one. */
export const marks = (one, two, bend, close = 0.015) => {
  const out = [];
  for (const t of meetings(one, two, bend)) {
    const at = dark(one, bend, t).map((v) => v - Math.floor(v)), old = out.find((m) => Math.hypot(m.at[0] - at[0], m.at[1] - at[1]) < close);
    old ? old.n++ : out.push({ at, n: 1 });
  }
  return out;
};
export const least = ([p, q], [r, s]) => Math.abs(p * s - q * r);
export const fieldWords = (one, two, bend) => {
  const m = meetings(one, two, bend).length;
  return m === 0 ? "The two lines do not meet." : `The dark line is on the bright one ${m} ${m === 1 ? "time" : "times"}.`;
};

// ---- words between two nails; A and B are the reverses of a and b
export const nails = [[0.34, 0.52], [0.66, 0.52]];
export const word = (pts) => {
  const out = [];
  pts.forEach((p, i) => {
    const q = pts[(i + 1) % pts.length], hits = [];
    nails.forEach(([x, y], k) => {
      const a = p[0] <= x, b = q[0] <= x;
      if (a === b) return;
      const u = (x - p[0]) / (q[0] - p[0]);
      if (p[1] + u * (q[1] - p[1]) < y) hits.push([u, a ? "ab"[k] : "AB"[k]]);
    });
    hits.sort((s, t) => s[0] - t[0]).forEach((h) => out.push(h[1]));
  });
  return out.join("");
};
const back = (c) => (c === c.toLowerCase() ? c.toUpperCase() : c.toLowerCase());
export const short = (w) => {
  const out = [];
  for (const c of w) out.length && out.at(-1) === back(c) ? out.pop() : out.push(c);
  return out.join("");
};
export const show = (w) => (w ? [...w].map((c) => (c === c.toLowerCase() ? c : `${c.toLowerCase()}⁻¹`)).join(" ") : "empty");
/** Why a line has no word here: it runs into a nail or too close to it, or it begins on a cut. */
export const noWord = (pts) => {
  const room = Math.min(...nails.map((a) => away(pts, a)));
  if (room < 1e-9) return "The line runs into a nail. Draw it round the nail.";
  if (room < 0.002) return "The line is too close to a nail for this drawing. Draw it farther away.";
  return nails.some(([x, y]) => pts[0][1] < y && Math.abs(pts[0][0] - x) < 1e-6) ? "The line begins on a cut. Begin at another place." : "";
};
export const wordWords = (pts) => {
  if (noWord(pts)) return noWord(pts);
  // word() counts a corner on a cut as lying on its left side
  const w = word(pts), s = short(w), on = nails.some(([x, y]) => pts.some((p) => p[0] === x && p[1] < y));
  return `${on ? "Corners on a cut are first moved a little to the left. " : ""}Word: ${show(w)}. ${w === s ? (w ? "Nothing can be crossed out." : "The line never crosses a cut.") : `Short word: ${show(s)}.`}`;
};
/** What smoothing has done to the word of a stroke, if it has done something. */
export const wordChange = (stroke, pts) => {
  if (noWord(pts)) return "";
  if (noWord(stroke)) return " Before it was smoothed, your stroke came too close to a nail or began on a cut.";
  const s = short(word(stroke));
  return s === short(word(pts)) ? "" : ` Smoothing has changed the short word. For your stroke itself it was: ${show(s)}.`;
};
const through = (corners) => even(corners.flatMap((p, i) => {
  // a soft line through the corners
  const n = corners.length, a = corners[(i + n - 1) % n], b = corners[(i + 1) % n], c = corners[(i + 2) % n];
  return Array.from({ length: 12 }, (_, k) => {
    const t = k / 12;
    return [0, 1].map((d) => 0.5 * (2 * p[d] + (b[d] - a[d]) * t + (2 * a[d] - 5 * p[d] + 4 * b[d] - c[d]) * t * t + (3 * p[d] - a[d] - 3 * b[d] + c[d]) * t * t * t));
  });
}));
export const cords = {
  one: { name: "Once round", points: through([[0.5, 0.9], [0.14, 0.72], [0.12, 0.34], [0.34, 0.2], [0.5, 0.5]]) },
  loose: { name: "Tangled", points: through([[0.5, 0.92], [0.1, 0.72], [0.08, 0.3], [0.3, 0.1], [0.75, 0.08], [0.92, 0.26], [0.82, 0.38], [0.6, 0.3], [0.36, 0.3], [0.2, 0.42], [0.28, 0.68]]) },
};

/** Two shuffles of n + 1 places such that the short word carries the first card to the last place. */
export const shuffles = (w) => {
  const n = w.length, make = (letter) => {
    const to = Array(n + 1).fill(null), wish = [];
    [...w].forEach((c, i) => {
      if (c === letter) (to[i] = i + 1), wish.push([i, i + 1]);
      if (c === back(letter)) (to[i + 1] = i), wish.push([i + 1, i]);
    });
    const free = to.map((_, i) => i).filter((i) => !to.includes(i));
    return { to: to.map((v) => (v === null ? free.shift() : v)), wish };
  };
  return { a: make("a"), b: make("b") };
};
export const carry = (w, card, s = shuffles(w)) => {
  const way = [card];
  for (const c of w) {
    const to = s[c.toLowerCase()].to, here = way.at(-1);
    way.push(c === c.toLowerCase() ? to[here] : to.indexOf(here));
  }
  return way;
};

// ---- ropes: closed lines in space, their crossings and arcs
const ropeLine = (f, n = 600) => Array.from({ length: n }, (_, i) => f((TAU * (i + 0.5)) / n));
const rope = (name, f, flip = -1) => {
  const line = ropeLine(f), cross = crossings(line.map((p) => [p[0], p[1]])).map(({ i, j, at }, k) => {
    const up = line[i][2] > line[j][2] !== (k === flip);
    return { over: up ? i : j, under: up ? j : i, at };
  });
  const gaps = cross.map((c) => c.under).sort((a, b) => a - b), of = (i) => Math.max(0, gaps.findIndex((g) => i <= g));
  return { name, line, gaps, arcs: gaps.length, rules: cross.map((c) => ({ at: c.at, over: of(c.over), under: [of(c.under), (of(c.under) + 1) % gaps.length] })) };
};
const clover = (t) => [(2 + Math.cos(3 * t)) * Math.sin(2 * t), (2 + Math.cos(3 * t)) * Math.cos(2 * t), Math.sin(3 * t)];
export const ropes = {
  first: rope("First rope", clover),
  second: rope("Second rope", clover, 0),
  third: rope("Third rope", (t) => [(2 + Math.cos(2 * t)) * Math.cos(3 * t), (2 + Math.cos(2 * t)) * Math.sin(3 * t), Math.sin(4 * t)]),
};
export const fits = (R, colours, n = 3) => R.rules.map((r) => mod(2 * colours[r.over] - colours[r.under[0]] - colours[r.under[1]], n) === 0);
export const colourings = (R, n) => {
  let count = 0;
  for (let k = 0; k < n ** R.arcs; k++) {
    const c = Array.from({ length: R.arcs }, (_, i) => Math.floor(k / n ** i) % n);
    if (fits(R, c, n).every(Boolean)) count++;
  }
  return count;
};
export const knotWords = (R, colours) => {
  const ok = fits(R, colours).filter(Boolean).length, all = R.rules.length, many = new Set(colours).size;
  if (ok === all) return many === 1 ? "The rule holds at each crossing, with a single colour." : `The rule holds at each crossing, and there are ${many} colours!`;
  return `The rule holds at ${ok} of ${all} crossings.`;
};

// ---- the three moves of a shadow, each as strands from the lowest to the uppermost; 0 is before, 1 is after
const steps = (n, f) => Array.from({ length: n + 1 }, (_, i) => f(i / n));
/** Up to here the little loop is large enough to show which of its two strands is above. */
export const SEEN = 0.25;
/** In the move "over": how far x reaches to the right, and how far beyond y it must reach so that the piece of y between the crossings is seen. */
export const tip = (at) => -65 + 150 * at;
export const ROOM = 27;
export const move = (kind, at) => {
  if (kind === "loop") {
    // The two halves cross at u = -√p and u = √p. The gap is cut 18 to each side of this place.
    const p = 1.5 - 3 * at, k = 130 / (4.913 - 1.7 * p), part = (from, to) => steps(60, (h) => {
      const u = from + (to - from) * h;
      return [k * (u ** 3 - p * u), 80 - 52 * u * u];
    });
    const u = Math.sqrt(Math.max(0, p)), d = 18 / Math.hypot(2 * k * p, 104 * u);
    return [{ points: part(-1.7, 0), colour: "x" }, { points: part(0, 1.7), colour: "x", gap: at <= SEEN ? part(u - d, u + d) : null }];
  }
  if (kind === "over") return [
    { points: steps(1, (h) => [35, -105 + 210 * h]), colour: "y", name: ["y", [52, -92]] },
    { points: steps(80, (h) => [-95 + (30 + 150 * at) * Math.exp(-(((h - 0.5) * 5) ** 2)), -105 + 210 * h]), colour: "x", gap: tip(at) >= 35 + ROOM ? "all" : null, name: ["x", [-112, -92]] },
  ];
  const y = 48 - 96 * at;
  return [
    { points: steps(1, (h) => [-140 + 280 * h, y]), colour: "z", gap: "all", name: ["z", [-132, y - 12]] },
    { points: steps(1, (h) => [-105 + 210 * h, 105 - 210 * h]), colour: "y", gap: "all", name: ["y", [-130, 112]] },
    { points: steps(1, (h) => [-105 + 210 * h, -105 + 210 * h]), colour: "x", gap: "all", name: ["x", [-130, -98]] },
  ];
};
export const moveWords = (kind, at) => {
  if (kind === "loop") return at <= SEEN ? "The piece crosses itself once." : at < 0.5 ? "The piece still crosses itself once. The little loop is now too small to show which strand is above." : "There is no crossing any more.";
  if (kind === "over") return tip(at) < 35 ? (tip(at) < 25 ? "The two pieces do not cross in the picture." : "The two pieces do not cross yet. They are only drawn so thick that they touch.") : tip(at) < 35 + ROOM ? "The piece x lies over y, now with two crossings. They are still too close together to see the piece of y between them." : "The piece x lies over y, with two crossings.";
  return at === 0.5 ? "All three cross at one place. Go on." : `${Math.abs(at - 0.5) < 0.25 ? "The three crossings are so close together that the picture does not show all pieces between them. " : ""}The lowest piece z runs on one side of the crossing of x and y${at > 0.5 ? ", now on the other one" : ""}.`;
};

// ---- a smooth line that does not meet itself, run through against the clock from its lowest point
const beanAt = (a) => { const r = 1 + 0.3 * Math.cos(3 * a + 0.5) + 0.12 * Math.sin(2 * a); return [r * Math.cos(a), r * Math.sin(a)]; };
const sampled = Array.from({ length: 7200 }, (_, i) => (TAU * i) / 7200).reduce((m, a) => (beanAt(a)[1] < beanAt(m)[1] ? a : m), 0);
// the lowest of these places is not yet the lowest of the line: there the height has the derivative 0
const lowest = (() => {
  let a = sampled;
  for (let k = 0; k < 20; k++) {
    const f = (b) => (-0.9 * Math.sin(3 * b + 0.5) + 0.24 * Math.cos(2 * b)) * Math.sin(b) + (1 + 0.3 * Math.cos(3 * b + 0.5) + 0.12 * Math.sin(2 * b)) * Math.cos(b);
    a -= (f(a) * 2e-5) / (f(a + 1e-5) - f(a - 1e-5));
  }
  return a;
})();
export const bean = (s) => { const [x, y] = beanAt(lowest + TAU * s), [, low] = beanAt(lowest); return [x, y - low]; };
export const pairAt = (way, u) => (way === "short" ? [u, u] : u <= 0.5 ? [0, 2 * u] : [2 * u - 1, 1]);
/** The direction from the earlier place to the later one, and on the side s = t the direction of the pencil. */
export const sight = ([s, t]) => {
  const h = 1e-5, near = t - s < 1e-9, far = t - s > 1 - 1e-9, p = near || far ? bean(s - h) : bean(s), q = near || far ? bean(s + h) : bean(t), k = far ? -1 : 1;
  return Math.atan2(k * (q[1] - p[1]), k * (q[0] - p[0]));
};
export const sightTurned = (way, u, n = 800) => {
  let sum = 0, old = sight(pairAt(way, 0));
  for (let i = 1; i <= n; i++) {
    const now = sight(pairAt(way, (u * i) / n)), d = now - old;
    sum += d - TAU * Math.round(d / TAU);
    old = now;
  }
  return sum / TAU;
};
export const pairWords = (way, at) => {
  const [s, t] = pairAt(way, at), turn = sightTurned(way, at), v = Math.abs(turn - Math.round(turn * 100) / 100) < 1e-5 ? Math.round(turn * 100) / 100 : turn;
  return `s = ${s.toFixed(2)}, t = ${t.toFixed(2)}. So far the arrow has turned by ${told(v)} ${say(v) === "1" ? "round" : "rounds"}.`;
};
