// The mathematics of the pieces, without a page.
export const say = (x, d = 3) => x.toFixed(d).replace("-", "−");
export const names = ["Anna", "Bruno", "Clara", "Dora", "Emil"];
const times = (n, one = "move") => (n === 1 ? `one ${one}` : `${n} ${one}s`);
const list = (l) => (l.length < 2 ? l.join("") : `${l.slice(0, -1).join(", ")} and ${l.at(-1)}`);
/** Chances that look like chance and are the same each time. */
export const dice = (seed) => () => (seed = (seed * 48271) % 2147483647) / 2147483647;

// Glasses. The amounts for the picture, and beside them the true ones: whole numbers of any length, divided by 2 to the power of the number of moves.
export const pour = (a, i, j) => a.map((v, k) => (k === i || k === j ? a[i] + a[j] : 2n * v));
export const share = (x, i, j) => { const m = (x[i] + x[j]) / 2; return x.map((v, k) => (k === i || k === j ? m : v)); };
/** The amount as a fraction, or rounded if its denominator is large. */
export function part(x) {
  let q = 1; while (!Number.isInteger(x * q) && q < 1024) q *= 2;
  return q === 1 ? `$${x}$` : Number.isInteger(x * q) ? `$\\frac{${x * q}}{${q}}$` : `$${say(x)}$`;
}
export const squares = (x) => { const m = x.reduce((s, v) => s + v, 0) / x.length; return x.reduce((s, v) => s + (v - m) ** 2, 0); };
export function sayGlasses(x, moves, picked, same) {
  const r = Math.max(...x) - Math.min(...x);
  if (same) return `**All ${x.length} glasses hold exactly the same**, after ${times(moves)}.`;
  const head = `${moves ? `After ${times(moves)}` : "At first"} the glasses hold ${list(x.map(part))}. The fullest and the emptiest differ by $${r < 0.0005 ? "0.000\\ldots" : say(r)}$.`;
  return `${head} ${picked < 0 ? "Press two glasses that shall share." : `Glass ${picked + 1} shares. With which one?`}`;
}

// Stairs.
export const stairs = (x) => { let s = 0; return [...x].sort((a, b) => b - a).map((v) => (s += v)); };
export const below = (x, y) => { const a = stairs(x), b = stairs(y); return a.every((v, k) => v <= b[k]) && a.at(-1) === b.at(-1); };
/** One unit flows from the fuller glass into the other one. */
export const flow = (x, i, j) => { const [a, b] = x[i] > x[j] ? [i, j] : [j, i]; return x[a] === x[b] ? x : x.map((v, k) => (k === a ? v - 1 : k === b ? v + 1 : v)); };
export const START = [7, 4, 1, 0], GOALS = [[4, 4, 3, 1], [6, 6, 0, 0], [5, 5, 1, 1]];
export function sayStairs(x, goal, picked, moves) {
  const a = stairs(x), b = stairs(goal), head = `Your stairs: $${a.join(", ")}$. The line of the goal: $${b.join(", ")}$. `;
  if (a.every((v, k) => v === b[k])) return `${head}**You are there**, after ${times(moves)}. The order of the glasses does not matter.`;
  if (picked >= 0) return `${head}Glass ${picked + 1} is one of the two. Which is the other one?`;
  if (moves && !below(goal, x)) return `${head}Now one of your steps is lower than the line. Can it rise again?`;
  return `${head}Press two glasses, and one unit flows from the fuller one into the other.`;
}

// Hot and cold parts: 100 and 0 degrees.
export const mean = (x) => x.reduce((s, v) => s + v, 0) / x.length;
export const exchange = (n) => { let c = 1; for (let k = 1; k <= n; k++) c *= (2 * k - 1) / (2 * k); return c; };
/** The table of the temperatures: each cold part passes all hot ones in the same order. */
export function table(n) { const t = [Array(n + 1).fill(1)]; for (let i = 1; i <= n; i++) { t.push([0]); for (let j = 1; j <= n; j++) t[i].push((t[i - 1][j] + t[i][j - 1]) / 2); } return t; }
export function sayHeat(hot, cold, picked, meetings) {
  const h = mean(hot), n = hot.length, goal = 100 * exchange(n);
  const head = `${meetings ? `After ${times(meetings, "meeting")}` : "At first"} the hot litre has $${say(h, 2)}$ degrees on average, and the cold one $${say(mean(cold), 2)}$. `;
  if (n > 1 && h <= goal + 1e-9) return `${head}**The two have changed places: what was cold is now the warmer one.** This is as far as the order of this chapter comes with ${n} and ${n} parts.`;
  if (picked) return `${head}Which part shall it touch?`;
  if (Math.max(...hot) <= Math.min(...cold)) return `${head}No part of the hot litre is warmer than a part of the cold one, so the hot litre cannot become colder any more.${n > 1 ? " Another order does better. Begin again." : ""}`;
  if (h < 50 - 1e-9) return `${head}The hot litre is already colder than the cold one. It can still become colder.`;
  return `${head}Press two parts that shall touch.`;
}

// Networks. Eigenvalues of a symmetric table, by turning one pair of axes after the other (Jacobi).
export function eigen(m) {
  const n = m.length, a = m.map((r) => [...r]), v = m.map((_, i) => m.map((_, j) => +(i === j)));
  for (let round = 0; round < 60; round++)
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
      if (Math.abs(a[p][q]) < 1e-14) continue;
      const w = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = (w < 0 ? -1 : 1) / (Math.abs(w) + Math.hypot(1, w)), c = 1 / Math.hypot(1, t), s = t * c;
      for (let k = 0; k < n; k++) { const x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; }
      for (let k = 0; k < n; k++) { const x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; }
      for (let k = 0; k < n; k++) { const x = v[k][p], y = v[k][q]; v[k][p] = c * x - s * y; v[k][q] = s * x + c * y; }
    }
  return m.map((_, i) => ({ value: a[i][i], vector: v.map((r) => r[i]) })).sort((x, y) => x.value - y.value);
}
export const laplace = (n, streets) => { const l = Array.from({ length: n }, () => Array(n).fill(0)); for (const [i, j] of streets) { l[i][i]++; l[j][j]++; l[i][j]--; l[j][i]--; } return l; };
export const slowest = (n, streets) => eigen(laplace(n, streets))[1];
/** Two villages with m people each, and one street between the last of the first and the first of the second. */
export const villages = (m) => { const l = [[m - 1, m]]; for (const o of [0, m]) for (let i = 0; i < m; i++) for (let j = i + 1; j < m; j++) l.push([o + i, o + j]); return l; };
export const rate = (n, streets) => slowest(n, streets).value / (2 * streets.length);
/** After how many meetings a slowest difference has on average half of its size. */
export const half = (n, streets) => Math.log(2) / -Math.log(1 - rate(n, streets));
const same = ([a, b], [c, d]) => (a === c && b === d) || (a === d && b === c);
export const toggle = (streets, s) => (streets.some((t) => same(s, t)) ? streets.filter((t) => !same(s, t)) : [...streets, s]);
/** The rate after the best single new street. */
export function best(n, streets) { let b = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (!streets.some((t) => same([i, j], t))) b = Math.max(b, rate(n, [...streets, [i, j]])); return b; }
export function sayVillages(n, streets, first, picked) {
  if (picked >= 0) return `Person ${picked + 1} is one end of the street. Who is the other end?`;
  const l = slowest(n, streets).value, extra = streets.length - first.length;
  if (l < 1e-9) return `There are ${streets.length} streets, and no way joins all people. **Some differences never fade.**`;
  const old = first.every((s) => streets.some((t) => same(s, t))), top = old && extra === 1 && rate(n, streets) > best(n, first) - 1e-12;
  return `There are ${streets.length} streets, and $\\lambda \\approx ${say(l)}$. On average the slowest difference has half of its size after $${Math.round(half(n, streets))}$ meetings. ${top ? "**No other single new street does better.**" : extra === 0 && old ? "Press two people to build a street between them or to close it." : ""}`.trim();
}

// A crowd in which any two can meet. One begins with everything.
/** The part in the wrong hands after each tenth of a round; a round has n meetings. */
export function evening(n, seed, rounds) {
  const d = dice(seed), x = new Float64Array(n), step = n / 10, out = [1 - 1 / n];
  x[0] = 1;
  for (let k = 0; k < 10 * rounds; k++) {
    for (let s = 0; s < step; s++) { const i = Math.floor(n * d()); let j = Math.floor((n - 1) * d()); if (j >= i) j++; x[i] = x[j] = (x[i] + x[j]) / 2; }
    out.push(x.reduce((s, v) => s + Math.abs(v - 1 / n), 0) / 2);
  }
  return out;
}
export const whole = (x) => String(Math.round(x)).replace(/\B(?=(\d{3})+(?!\d))/g, "\\,");
export function sayCrowd(n, curve, round) {
  const w = curve[10 * round], head = `${round ? `After $${whole(round * n)}$ meetings` : `Before the first meeting`} among $${whole(n)}$ people $${say(100 * w, 1)}$ percent are in the wrong hands. `;
  if (w > 0.5) return `${head}${round ? "" : "In each round there are as many meetings as people."}`.trim();
  const k = (curve.findIndex((v) => v <= 0.5) * n) / 10;
  return `${head}It was one half after about $${whole(k)}$ meetings. This is $${say(k / ((n * Math.log2(n)) / 2), 2)}$ times $\\frac12n\\log_2n$, and $${say(k / (n * Math.log(n)), 2)}$ times $n\\ln n$.`;
}

// Listening: asks[i] holds those whom i asks, with equal weights.
export const listen = (asks, x) => asks.map((a) => a.reduce((s, j) => s + x[j], 0) / a.length);
/** Whether two walkers from any two people can be at one person at the same time. */
export function meet(asks) {
  const n = asks.length, good = new Set(asks.map((_, i) => i * n + i));
  for (let grew = true; grew; ) {
    grew = false;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (!good.has(i * n + j) && asks[i].some((a) => asks[j].some((b) => good.has(a * n + b)))) { good.add(i * n + j); grew = true; }
  }
  return good.size === n * n;
}
export function voices(asks) { let v = asks.map((_, i) => asks.map((_, j) => +(i === j))); for (let t = 0; t < 4000; t++) v = asks.map((a) => v[0].map((_, j) => a.reduce((s, k) => s + v[k][j], 0) / a.length)); return v[0]; }
export const FIRST = [0, 20, 40, 60, 100], ASKS = [[0, 1], [0, 2], [1, 3], [1, 4], [0, 3]];
export function sayListen(asks, x, evenings, picked, refused) {
  if (refused) return `**${names[picked]} must ask somebody.** First add another arrow.`;
  if (picked >= 0) return `${names[picked]} asks. Whom? Press the person who is asked, or ${names[picked]} again for their own number.`;
  if (!evenings) return "The numbers of the first day are written inside. Press two people: the first one begins or ceases to ask the second one.";
  const r = Math.max(...x) - Math.min(...x), head = `Evening ${evenings}. `;
  // Never more than is seen: a small range is not equality, and both ends are rounded outwards.
  const low = Math.floor(100 * Math.min(...x) + 1e-6) / 100, high = Math.ceil(100 * Math.max(...x) - 1e-6) / 100;
  const close = low === high ? `at $${say(low, 2)}$, as far as two decimals show` : `between $${say(low, 2)}$ and $${say(high, 2)}$`;
  if (r < 0.05 && !meet(asks)) return `${head}All are ${close}. But this does not come from the arrows, and it need not last. **From most first numbers they would never agree.**`;
  if (r < 0.05) return `${head}**All are nearly equal now**, ${close}. The voices are ${list(voices(asks).map((v, i) => `$${say(v, 2)}$ for ${names[i]}`))}.`;
  return `${head}The numbers lie between $${say(Math.min(...x), 1)}$ and $${say(Math.max(...x), 1)}$.${evenings >= 20 && !meet(asks) ? " **From most beginnings they will never agree.** Can you find two walkers who never meet?" : ""}`;
}

// Near ones only.
export const near = (x) => x.map((a) => { const l = x.filter((b) => Math.abs(a - b) <= 1 + 1e-9); return l.reduce((s, b) => s + b, 0) / l.length; });
/** All steps until nobody moves any more. */
export function course(x) { const all = [[...x].sort((a, b) => a - b)]; for (;;) { const y = near(all.at(-1)); if (y.every((v, i) => Math.abs(v - all.at(-1)[i]) < 1e-9)) return all; all.push(y); } }
export const groups = (x) => x.reduce((g, v) => (g.length && Math.abs(v - g.at(-1)[0]) < 1e-6 ? (g.at(-1)[1]++, g) : [...g, [v, 1]]), []);
export const ROWS = { row: [0, 1, 2, 3, 4], four: [0, 0.5, 1.5, 2.5], three: [0, 0.75, 1.75, 2.5] };
export function sayNear(old, guest) {
  const c = course(guest === null ? old : [...old, guest]), last = c.at(-1), g = groups(last), who = guest === null ? -1 : c[0].indexOf(guest), kept = groups(last.filter((_, i) => i !== who)).length;
  const end = g.length === 1 ? `all are at $${say(g[0][0], 2)}$` : `there are ${g.length} groups: ${list(g.map(([v, k]) => `${k} at $${say(v, 2)}$`))}`;
  const head = `${guest === null ? "Without a guest" : `With a guest at $${say(guest, 2)}$`} they come to rest after ${times(c.length - 1, "step")}, and ${end}.`;
  if (guest === null) return head;
  return `${head}${kept > 1 ? " **The guest has divided them.**" : g.length > 1 ? " The old ones still agree, and the guest stays alone." : ""}`;
}
