// The mathematics of the pieces, without a page.
export const range = (n) => [...Array(n).keys()];
export const minus = (x) => String(x).replace("-", "−");
const count = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve", "thirteen"];
export const word = (n) => count[n] ?? String(n);
export const many = (n, one, more = `${one}s`) => `${word(n)} ${n === 1 ? one : more}`;
const cap = (s) => s[0].toUpperCase() + s.slice(1);

/* coins on a table */
const flat = ([a, b], [c, d], [e, f]) => (c - a) * (f - b) === (e - a) * (d - b);
/** All lines through two or more of the points, each as the list of the numbers of its points. */
export const linesOf = (pts) => {
  const seen = new Set(), out = [];
  for (let i = 0; i < pts.length; i++)
    for (let j = i + 1; j < pts.length; j++) {
      if (seen.has(i * 1000 + j)) continue;
      const on = range(pts.length).filter((k) => k === i || k === j || flat(pts[i], pts[j], pts[k]));
      on.forEach((a, s) => on.slice(s + 1).forEach((b) => seen.add(a * 1000 + b)));
      out.push(on);
    }
  return out;
};
export const table = [12, 8];
export const starts = {
  7: [[1, 1], [4, 6], [9, 2], [6, 5], [11, 7], [2, 4], [8, 8]],
  8: [[1, 1], [4, 6], [9, 2], [6, 5], [11, 7], [2, 4], [8, 8], [5, 0]],
  9: [[1, 1], [4, 6], [9, 2], [6, 5], [11, 7], [2, 4], [8, 8], [5, 0], [12, 3]],
};
export const most = { 7: 6, 8: 7, 9: 10 };
/** One way to reach the most, for the test and not for the page. */
export const laid = {
  7: [[0, 0], [6, 0], [0, 6], [3, 3], [3, 0], [0, 3], [2, 2]],
  8: [[6, 4], [6, 6], [7, 3], [7, 4], [7, 5], [8, 0], [8, 2], [8, 4]],
  9: [[0, 1], [0, 3], [0, 5], [3, 2], [3, 3], [3, 4], [6, 1], [6, 3], [6, 5]],
};
export const coinWords = (n, rows, long) => {
  const more = long ? ` ${cap(many(long, "line"))} with four coins or more ${long === 1 ? "does" : "do"} not count.` : "";
  if (rows === most[n]) return `**${cap(many(rows, "row"))}.** Nobody has laid more with ${word(n)} coins.${more}`;
  return `**${cap(many(rows, "row"))}** with ${word(n)} coins.${more}`;
};

/* names and the rule */
export const allowed = { 7: 7, 8: 8, 9: 12 };
/** Two names of the triple that are together in an earlier row, with this row. */
export const clash = (rows, t) => {
  for (const r of rows) {
    const both = t.filter((x) => r.includes(x));
    if (both.length > 1) return [both, r];
  }
  return null;
};
export const pairsLeft = (n, rows) => (n * (n - 1)) / 2 - 3 * rows.length;
/** Triples that could still be added. */
export const free = (n, rows) => {
  let c = 0;
  for (let a = 1; a <= n; a++) for (let b = a + 1; b <= n; b++) for (let d = b + 1; d <= n; d++) c += !clash(rows, [a, b, d]);
  return c;
};
export const ruleWords = (n, rows, bad) => {
  if (bad) return `The names ${bad[0].slice(0, 2).join(" and ")} are together already, in the row ${bad[1].join(" ")}.`;
  const left = pairsLeft(n, rows), now = `**${cap(many(rows.length, "row"))}.**`;
  if (rows.length === allowed[n]) return `${now} The rule does not allow more with ${word(n)} names. ${left ? `${cap(many(left, "pair"))} never meet.` : "Each two names are together in exactly one row."}`;
  if (rows.length && !free(n, rows)) return `${now} No other row fits. ${cap(many(left, "pair"))} of names ${left === 1 ? "is" : "are"} left over. Take some rows back.`;
  return `${now} ${left} pairs of names have not met yet.`;
};

/* eight coins modulo p */
const mod = (x, p) => ((x % p) + p) % p;
export const names8 = ["A", "1", "2", "3", "4", "5", "6", "B"];
export const eight = (p, u) => {
  const t = mod(u - 1, p);
  return { A: [0, 0, 1], 1: [1, 0, 0], 2: [1, 0, 1], 3: [0, 1, 0], 4: [0, 1, t], 5: [1, 1, 0], 6: [1, 1, mod(u, p)], B: [mod(u, p), 1 % p, mod(u, p)] };
};
export const rows8 = ["A12", "A34", "A56", "B23", "B61", "135", "246", "B45"];
export const detp = (a, b, c, p) => mod(a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]), p);
export const holds = (p, u, row) => {
  const e = eight(p, u);
  return detp(...[...row].map((x) => e[x]), p) === 0;
};
export const value = (p, u) => mod(u * u - u + 1, p);
export const primes = [3, 5, 7, 11, 13];
const inverse = (a, p) => range(p).find((x) => mod(a * x, p) === 1);
/** The eight arrows on a sheet that all of them reach: points of the plane modulo p, or null. */
export const chart = (p, u) => {
  const e = names8.map((n) => eight(p, u)[n]);
  for (const f of range(p * p * p).map((k) => [k % p, Math.floor(k / p) % p, Math.floor(k / p / p)])) {
    const w = e.map((v) => mod(v[0] * f[0] + v[1] * f[1] + v[2] * f[2], p));
    if (w.some((x) => !x)) continue;
    const [i, j] = f[0] ? [1, 2] : f[1] ? [0, 2] : [0, 1];
    return e.map((v, k) => [mod(v[i] * inverse(w[k], p), p), mod(v[j] * inverse(w[k], p), p)]);
  }
  return null;
};
/** All points of the line through two points modulo p. */
export const wholeLine = ([a, b], [c, d], p) => range(p).map((s) => [mod(a + s * (c - a), p), mod(b + s * (d - b), p)]);
/** For these remainders two pairs of the eight names have the same point. */
export const fallen = (u) => u === 0 || u === 1;
export const worldWords = (p, u) => {
  const v = value(p, u), base = `$u^2 - u + 1 = ${u * u - u + 1}$`;
  if (fallen(u)) return u ? "With $u = 1$ the coins 3 and 4 fall together, and so do 6 and B. These are not eight different points, so we do not ask for rows." : "With $u = 0$ the coins 5 and 6 fall together, and so do 3 and B. These are not eight different points, so we do not ask for rows.";
  return v ? `Seven rows are there. The row B 4 5 is missing: ${base} leaves the remainder ${v}.` : `**All eight rows.** ${base} leaves no remainder modulo $${p}$.`;
};

/* seven lines on the second sheet */
export const sheet = [11, 7];
export const lineStarts = [[[10, -2], [-9.5, 4]], [[1, 4], [-7, -5]], [[-8.5, 0.5], [5.5, 1.5]], [[-7.5, -6.5], [-1.5, 6]], [[8, -4.5], [-2.5, 6]], [[-6.5, 0.5], [7.5, -1]], [[-8, -4], [8, 3]]];
export const sixRows = [[[-3, 7], [5, -1]], [[-11, -5], [7, -5]], [[-11, -6], [11, 5]], [[1, -7], [1, 6]], [[-7, 5], [5, -2.5]], [[0.5, -6.5], [5, 7]], [[-6.5, -3], [6, 7]]];
const coef = ([[a, b], [c, d]]) => [d - b, a - c, (d - b) * a + (a - c) * b];
export const cross = (g, h) => {
  const [a, b, c] = coef(g), [d, e, f] = coef(h), D = a * e - b * d;
  return D ? [(c * e - b * f) / D, (a * f - c * d) / D] : null;
};
const eps = 1e-9;
/** The crossings, each with the numbers of its lines, or null if two lines are parallel. */
export const crossings = (ls) => {
  const out = [];
  for (let i = 0; i < ls.length; i++)
    for (let j = i + 1; j < ls.length; j++) {
      const p = cross(ls[i], ls[j]);
      if (!p) return null;
      const old = out.find((q) => Math.hypot(q.at[0] - p[0], q.at[1] - p[1]) < 1e-7);
      if (!old) out.push({ at: p, on: [i, j] });
      else for (const k of [i, j]) old.on.includes(k) || old.on.push(k);
    }
  return out;
};
export const tally = (xs) => xs.reduce((t, x) => ((t[x.on.length] = (t[x.on.length] ?? 0) + 1), t), {});
export const pieceCount = (n, xs) => 1 + n + xs.reduce((s, x) => s + x.on.length - 1, 0);
/** The pieces with three corners and no endless side. */
export const triangles = (ls, xs) => {
  const out = [], cs = ls.map(coef), at = (i, j) => xs.find((x) => x.on.includes(i) && x.on.includes(j));
  for (let i = 0; i < ls.length; i++)
    for (let j = i + 1; j < ls.length; j++)
      for (let k = j + 1; k < ls.length; k++) {
        const v = [at(i, j), at(j, k), at(i, k)];
        if (new Set(v).size < 3) continue;
        const cut = cs.some(([a, b, c], l) => {
          if (l === i || l === j || l === k) return false;
          const s = v.map((x) => (x.on.includes(l) ? 0 : a * x.at[0] + b * x.at[1] - c)).filter((z) => Math.abs(z) > eps);
          return s.some((z) => z > 0) && s.some((z) => z < 0);
        });
        if (!cut) out.push(v.map((x) => x.at));
      }
  return out;
};
export const lineWords = (n, xs) => {
  if (!xs) return "Two of the lines are parallel now. Turn one of them a little.";
  const t = tally(xs), k = Object.keys(t).map(Number);
  if (xs.length === 1) return "All lines go through one point. This is the case that we leave out.";
  const say = k.map((j) => `${t[j]} of ${word(j)} lines`).join(", "), far = xs.some((x) => Math.abs(x.at[0]) > sheet[0] + 1 || Math.abs(x.at[1]) > sheet[1] + 1);
  return `**Crossings: ${say}.** The lines cut the sheet into ${pieceCount(n, xs)} pieces.${t[2] === 3 ? " There are only three crossings of two lines." : ""}${far ? " Not all crossings lie in the picture." : ""}`;
};

/** Which shore of each line a point is on: 1, −1, or 0 on the line. */
export const shores = (ls, [x, y]) => ls.map(coef).map(([a, b, c]) => { const z = a * x + b * y - c; return Math.abs(z) < 1e-7 ? 0 : Math.sign(z); });
/** The endless pieces, one of each opposite pair, each as its list of shores. */
export const endless = (ls) => {
  const turn = ls.map(([[a, b], [c, d]]) => (Math.atan2(d - b, c - a) + 2 * Math.PI) % Math.PI).sort((x, y) => x - y);
  return turn.map((t, i) => {
    const m = i + 1 < turn.length ? (t + turn[i + 1]) / 2 : (t + turn[0] + Math.PI) / 2;
    return shores(ls, [1e7 * Math.cos(m), 1e7 * Math.sin(m)]);
  });
};
/** The part of the rectangle from (−w, −h) to (w, h) that is on these shores. */
export const cell = (ls, sh, w, h) => ls.map(coef).reduce((poly, [a, b, c], i) => {
  const f = ([x, y]) => sh[i] * (a * x + b * y - c);
  return poly.flatMap((p, k) => {
    const q = poly[(k + 1) % poly.length], u = f(p), v = f(q), out = u >= 0 ? [p] : [];
    if (u * v < 0) out.push([p[0] + (u / (u - v)) * (q[0] - p[0]), p[1] + (u / (u - v)) * (q[1] - p[1])]);
    return out;
  });
}, [[-w, -h], [w, -h], [w, h], [-w, h]]);
/** Whether a polygon, with its corners rounded as they are drawn, has an area of more than half a square unit of the picture. Smaller ones cannot be seen. One step is k units. */
export const visible = (poly, k) => {
  const r = poly.map((p) => p.map((v) => Number((v * k).toFixed(1))));
  return Math.abs(r.reduce((s, [x, y], i) => { const [u, v] = r[(i + 1) % r.length]; return s + x * v - u * y; }, 0)) > 1;
};
/** The corners of the piece with these shores. */
export const corners = (ls, xs, sh) => xs.filter((x) => shores(ls, x.at).every((s, i) => s === 0 || s === sh[i])).length;
/** `seen` says how many of the two parts are large enough in the picture to be seen, as `visible` decides. */
export const fieldWords = (a, b, seen = 2) => `${seen === 2 ? "The two blue pieces lie opposite each other and are one field." : `This field has two parts that lie opposite each other. ${seen ? "One of them cannot be seen" : "Neither can be seen"} in the picture.`} One has ${many(a, "corner")}, the other ${many(b, "corner")}, together ${word(a + b)}.`;

/* two colours */
export const circle = { 7: [0, 1, 3], 13: [0, 1, 3, 9] };
export const planeLines = (n) => range(n).map((i) => circle[n].map((d) => (i + d) % n).sort((a, b) => a - b));
export const paintStart = { 7: [1, 0, 0, 0, 1, 1, 0], 13: [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] };
export const single = (n, colour) => planeLines(n).filter((l) => l.every((i) => colour[i] === colour[l[0]]));
export const paintWords = (n, colour) => {
  const s = single(n, colour), red = colour.filter(Boolean).length;
  return s.length ? `**${cap(many(s.length, "line"))} of one colour.** ${red} of the points ${red === 1 ? "is" : "are"} red, and ${n - red} blue.` : `**Won.** Each of the ${n} lines has both colours.`;
};

/* broken lines */
export const longLines = [{ m: 0.1, b: -7 }, { m: 0.15, b: 7 }];
export const bentStart = [[-9, 0, 6], [-9, 0, 8]];
export const height = (l, x) => l.b + (l.bent && l.m < 0 && x > 0 ? 2 * l.m : l.m) * x;
export const through = (p, q, bent) => {
  if (p[0] > q[0]) [p, q] = [q, p];
  const [x1, y1] = p, [x2, y2] = q;
  if (Math.abs(x1 - x2) < 1e-7) return { v: x1 };
  const m = (y2 - y1) / (x2 - x1);
  if (!bent || y2 >= y1 || x2 <= 0) return { m, b: y1 - m * x1, bent };
  if (x1 >= 0) return { m: m / 2, b: y1 - m * x1, bent };
  const k = (y2 - y1) / (2 * x2 - x1);
  return { m: k, b: y1 - k * x1, bent };
};
const right = (l) => (l.bent && l.m < 0 ? 2 * l.m : l.m);
export const meet = (k, l) => {
  if (k.v !== undefined && l.v !== undefined) return null;
  if (k.v !== undefined) return [k.v, height(l, k.v)];
  if (l.v !== undefined) return [l.v, height(k, l.v)];
  if (Math.abs(k.m - l.m) < 1e-12) return null;
  let x = (l.b - k.b) / (k.m - l.m);
  if (x > 0) x = (l.b - k.b) / (right(k) - right(l));
  return [x, height(k, x)];
};
/** The six coins, the six lines that cross over, and the crossings L, M, N. */
export const pappus = (xs, bent) => {
  const P = xs.map((row, r) => row.map((x) => [x, height(longLines[r], x)]));
  const over = [[1, 2], [0, 2], [0, 1]].map(([i, j]) => [through(P[0][i], P[1][j], bent), through(P[0][j], P[1][i], bent)]);
  return { P, over, last: over.map(([a, b]) => meet(a, b)) };
};
/** How far a point is from a line. A broken line consists of two rays, and the nearer one counts. */
export const away = (l, [x, y]) => {
  if (l.v !== undefined) return Math.abs(x - l.v);
  if (!l.bent || l.m >= 0) return Math.abs(y - height(l, x)) / Math.hypot(1, l.m);
  return Math.min(...[[-1, -l.m], [1, 2 * l.m]].map(([a, b]) => {
    const s = Math.max(0, (a * x + b * (y - l.b)) / (a * a + b * b));
    return Math.hypot(x - s * a, y - l.b - s * b);
  }));
};
/* The same construction with fractions [top, bottom] of whole numbers, bottom > 0, for coins on whole and half steps. */
const frac = (n, d = 1n) => (d < 0n ? [-n, -d] : [n, d]);
const minusQ = ([a, b], [c, d]) => [a * d - c * b, b * d], timesQ = ([a, b], [c, d]) => [a * c, b * d], overQ = ([a, b], [c, d]) => frac(a * d, b * c);
const signQ = ([a]) => (a > 0n ? 1 : a < 0n ? -1 : 0), zero = frac(0n), two = frac(2n);
const longExact = [[frac(1n, 10n), frac(-7n)], [frac(3n, 20n), frac(7n)]];
/** A line has the slope m left of the axis and r right of it, and the height b on it. */
const heightQ = (l, x) => minusQ(timesQ(signQ(x) > 0 ? l.r : l.m, x), minusQ(zero, l.b));
const throughQ = (p, q, bent) => {
  if (signQ(minusQ(p[0], q[0])) > 0) [p, q] = [q, p];
  const [x1, y1] = p, [x2, y2] = q, dx = minusQ(x2, x1), dy = minusQ(y2, y1);
  if (signQ(dx) === 0) return { v: x1 };
  const broken = bent && signQ(dy) < 0, s = overQ(dy, dx), at = (m, k) => ({ m, r: broken ? timesQ(two, m) : m, b: minusQ(y1, timesQ(k, x1)) });
  if (!broken || signQ(x2) <= 0) return at(s, s);
  if (signQ(x1) >= 0) return at(overQ(s, two), s);
  const k = overQ(dy, minusQ(timesQ(two, x2), x1));
  return at(k, k);
};
const meetQ = (k, l) => {
  if (k.v && l.v) return null;
  if (k.v) return [k.v, heightQ(l, k.v)];
  if (l.v) return [l.v, heightQ(k, l.v)];
  const d = minusQ(k.m, l.m), b = minusQ(l.b, k.b);
  if (signQ(d) === 0) return null;
  let x = overQ(b, d);
  if (signQ(x) > 0) x = overQ(b, minusQ(k.r, l.r));
  return [x, heightQ(k, x)];
};
/** Whether M lies on the line through L and N, decided without rounding; null if a crossing is missing. */
export const ninth = (xs, bent) => {
  const P = xs.map((row, r) => row.map((x) => { const q = frac(BigInt(Math.round(2 * x)), 2n), [m, b] = longExact[r]; return [q, minusQ(timesQ(m, q), minusQ(zero, b))]; }));
  const last = [[1, 2], [0, 2], [0, 1]].map(([i, j]) => meetQ(throughQ(P[0][i], P[1][j], bent), throughQ(P[0][j], P[1][i], bent)));
  if (last.some((p) => !p)) return null;
  const [L, M, N] = last, ln = throughQ(L, N, bent);
  return signQ(ln.v ? minusQ(M[0], ln.v) : minusQ(M[1], heightQ(ln, M[0]))) === 0;
};
/** The line through L and N, whether M is on it, and how far M is from it. Only the distance is rounded. */
export const miss = (xs, bent) => {
  const on = ninth(xs, bent), { last } = pappus(xs, bent);
  if (on === null || last.some((p) => !p)) return null;
  const ln = through(last[0], last[2], bent);
  return { ln, on, gap: on ? 0 : away(ln, last[1]) };
};
export const bentWords = (xs, bent) => {
  const m = miss(xs, bent);
  if (!m) return "Two of the lines that should cross are parallel now. Pull a coin.";
  const far = pappus(xs, bent).last.some(([x, y]) => Math.abs(x) > 11 + 1e-7 || Math.abs(y) > 10 + 1e-7) ? " Not all of the three crossings lie in the picture." : "";
  if (m.on) return `${bent ? "For these positions the ninth row is there with broken lines, too." : "**Straight lines: L, M and N are in a row.**"}${far}`;
  const g = m.gap;
  return `**Broken lines: M misses the line through L and N** by ${g < 0.01 ? "less than 0.01" : g.toFixed(2)} of a step.${far}`;
};

/* a line of their own */
export const sizes = [3, 5, 7, 11];
export const ways = [["grid", "Squared paper"], ["small", "Remainders"], ["heap", "Scattered"], ["long", "All but one on a line"]];
/** How many lines have exactly k of the n = p² points, as a list of [k, number]. */
export const spread = (way, p) => {
  const n = p * p;
  if (way === "small") return [[p, n + p]];
  if (way === "heap") return [[2, (n * (n - 1)) / 2]];
  if (way === "long") return [[2, n - 1], [n - 1, 1]];
  const pts = range(n).map((i) => [i % p, Math.floor(i / p)]), t = {};
  for (const l of linesOf(pts)) t[l.length] = (t[l.length] ?? 0) + 1;
  return Object.entries(t).map(([k, c]) => [+k, c]);
};
export const shares = (way, p) => {
  const all = (p * p * (p * p - 1)) / 2;
  return spread(way, p).map(([k, c]) => ({ k, lines: c, share: (c * k * (k - 1)) / 2 / all }));
};
export const ownWords = (way, p) => {
  const s = shares(way, p), lines = s.reduce((a, x) => a + x.lines, 0), n = p * p;
  return `**${n} coins, ${(n * (n - 1)) / 2} pairs, ${lines} lines.** The richest line has ${Math.max(...s.map((x) => x.k))} coins.`;
};

/* hit every line modulo 5 */
export const q = 5;
export const boardLines = [...range(q).flatMap((m) => range(q).map((c) => range(q).map((x) => [x, (m * x + c) % q]))), ...range(q).map((c) => range(q).map((y) => [c, y]))];
export const unhit = (marks) => boardLines.filter((l) => !l.some(([x, y]) => marks.has(y * q + x)));
export const hitWords = (marks) => {
  const u = unhit(marks).length, k = marks.size;
  if (!u) return `**All 30 lines are hit, with ${k} points.** ${k > 9 ? "Can you do it with fewer?" : ""}`;
  return `**${cap(many(k, "point"))} marked. ${u} ${u === 1 ? "line is" : "lines are"} not hit yet.**`;
};
