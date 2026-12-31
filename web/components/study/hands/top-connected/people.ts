export type World = "line" | "circle" | "field";
export type Spot = [number, number];
export const NEAR = 34;

/** The order from left to right, as three letters. */
export const onLine = (x: number[]) => [0, 1, 2].sort((i, j) => x[i] - x[j]).map((i) => "ABC"[i]).join("");
/** Whom one meets after A when one goes round once, for angles in turns. */
export const onCircle = (t: number[]) => {
  const from = (i: number) => (((t[i] - t[0]) % 1) + 1) % 1;
  return from(1) < from(2) ? "ABC" : "ACB";
};
/** Move one number between its neighbours: nobody can overtake. */
export const step = (x: number[], i: number, to: number, lo: number, hi: number, gap: number) => {
  const others = x.filter((_, j) => j !== i);
  const low = Math.max(lo, ...others.filter((v) => v < x[i]).map((v) => v + gap));
  const high = Math.min(hi, ...others.filter((v) => v > x[i]).map((v) => v - gap));
  return x.map((v, j) => (j === i ? Math.min(high, Math.max(low, to)) : v));
};
const inside = ([x, y]: Spot) => x >= 24 && x <= 616 && y >= 24 && y <= 276;
/** Does the whole way straight from p to q keep the distance NEAR from everybody who waits? */
export const clear = (p: Spot, q: Spot, others: Spot[]) => {
  const [dx, dy] = [q[0] - p[0], q[1] - p[1]];
  const long = dx * dx + dy * dy;
  return others.every(([x, y]) => {
    const t = long ? Math.min(1, Math.max(0, ((x - p[0]) * dx + (y - p[1]) * dy) / long)) : 0;
    return Math.hypot(p[0] + t * dx - x, p[1] + t * dy - y) >= NEAR - 1e-6;
  });
};
/** The corners at which one may turn when somebody stands in the way. */
const CELL = 8;
const [COLS, ROWS] = [75, 32];
const node = (k: number): Spot => [24 + CELL * (k % COLS), 24 + CELL * Math.floor(k / COLS)];
/** In the field: a way from the place of one person to a wanted place, as a list of corners. Each straight part keeps the distance NEAR from the others. If the place cannot be reached, the way ends as near to it as the corners allow, and it is empty if nothing is nearer. */
export const route = (at: Spot[], i: number, to: Spot): Spot[] => {
  const others = at.filter((_, j) => j !== i);
  const here = at[i];
  let goal = to;
  for (const o of others) {
    // Nobody can stand too near to somebody else: take the nearest place outside.
    const d = Math.hypot(goal[0] - o[0], goal[1] - o[1]);
    const f = (NEAR + 0.01) / (d || 1);
    if (d < NEAR) goal = d ? [o[0] + f * (goal[0] - o[0]), o[1] + f * (goal[1] - o[1])] : [o[0] - NEAR - 0.01, o[1]];
  }
  const good = inside(goal) && clear(goal, goal, others);
  if (good && clear(here, goal, others)) return Math.hypot(goal[0] - here[0], goal[1] - here[1]) > 1e-6 ? [goal] : [];
  // Search from corner to corner, breadth first, from all corners next to the present place.
  const from = new Map<number, number>();
  const queue: number[] = [];
  const reach = (p: Spot, k: number) => Math.max(Math.abs(p[0] - node(k)[0]), Math.abs(p[1] - node(k)[1])) <= 2 * CELL;
  for (let k = 0; k < COLS * ROWS; k++) if (reach(here, k) && clear(here, node(k), others)) (from.set(k, -1), queue.push(k));
  const far = (k: number) => Math.hypot(goal[0] - node(k)[0], goal[1] - node(k)[1]);
  let last = -1;
  let arrived = false;
  for (let h = 0; h < queue.length && !arrived; h++) {
    const k = queue[h];
    if (last < 0 || far(k) < far(last)) last = k;
    if (good && reach(goal, k) && clear(node(k), goal, others)) [last, arrived] = [k, true];
    for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]]) {
      const [c, r] = [(k % COLS) + a, Math.floor(k / COLS) + b];
      const n = r * COLS + c;
      if (c >= 0 && c < COLS && r >= 0 && r < ROWS && !from.has(n) && clear(node(k), node(n), others)) (from.set(n, k), queue.push(n));
    }
  }
  if (last < 0 || (!arrived && far(last) >= Math.hypot(goal[0] - here[0], goal[1] - here[1]) - 1e-6)) return [];
  const all: Spot[] = arrived ? [goal] : [];
  for (let k = last; k >= 0; k = from.get(k)!) all.unshift(node(k));
  // Leave out every corner that is not needed.
  const way: Spot[] = [];
  for (let p = here, k = 0; k < all.length; k++) {
    let n = all.length - 1;
    while (n > k && !clear(p, all[n], others)) n--;
    way.push((p = all[n]));
    k = n;
  }
  return way;
};
/** Go at most the length `by` along a way. The part that is left is given back too. It is empty if somebody has stepped into the way. */
export const pace = (at: Spot[], i: number, way: Spot[], by: number): { spot: Spot; left: Spot[] } => {
  const here = at[i];
  if (!way.length) return { spot: here, left: [] };
  const [x, y] = way[0];
  const d = Math.hypot(x - here[0], y - here[1]);
  const spot: Spot = d <= by ? way[0] : [here[0] + (by / d) * (x - here[0]), here[1] + (by / d) * (y - here[1])];
  if (!clear(here, spot, at.filter((_, j) => j !== i))) return { spot: here, left: [] };
  return { spot, left: d <= by ? way.slice(1) : way };
};
/** On a circle of length 1, too, nobody can overtake. */
export const turn = (t: number[], i: number, to: number, gap: number) => {
  const rel = (v: number) => ((((v - t[i]) % 1) + 1.5) % 1) - 0.5; // from the old place, between −1/2 and 1/2
  const ahead = Math.min(...t.map((v, j) => (j === i ? 1 : (((v - t[i]) % 1) + 1) % 1)));
  const behind = Math.min(...t.map((v, j) => (j === i ? 1 : (((t[i] - v) % 1) + 1) % 1)));
  const d = Math.min(ahead - gap, Math.max(gap - behind, rel(to)));
  return t.map((v, j) => (j === i ? (((v + d) % 1) + 1) % 1 : v));
};
