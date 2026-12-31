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
/** Two corners next to each other round somebody are seen from every place at the distance NEAR between them. */
const CORNERS = 96;
const WIDE = NEAR / Math.cos((2 * Math.PI) / CORNERS) + 0.001;
/** The places at which two circles of the radius r meet. */
const meet = (a: Spot, b: Spot, r: number): Spot[] => {
  const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
  const d = Math.hypot(dx, dy);
  if (!d || d > 2 * r) return [];
  const h = Math.sqrt(r * r - (d * d) / 4) / d;
  return [1, -1].map((e): Spot => [a[0] + dx / 2 - e * h * dy, a[1] + dy / 2 + e * h * dx]);
};
/** The places at which a circle of the radius r meets the edge of the field. */
const atEdge = ([x, y]: Spot, r: number): Spot[] => [
  ...[24, 616].filter((u) => Math.abs(u - x) <= r).flatMap((u) => [1, -1].map((e): Spot => [u, y + e * Math.sqrt(r * r - (u - x) ** 2)])),
  ...[24, 276].filter((v) => Math.abs(v - y) <= r).flatMap((v) => [1, -1].map((e): Spot => [x + e * Math.sqrt(r * r - (v - y) ** 2), v])),
];
/**
 * In the field: a way from the place of one person towards a wanted place, as a list of corners. Each straight part keeps
 * the distance NEAR from the others. The corners lie round those who wait. Among the wanted place and some places round
 * the others the nearest one to the wanted place is taken that the search reaches. The way is empty if none of them is
 * nearer than the present place. The search can miss a way through a gap that is only a little wider than needed.
 */
export const route = (at: Spot[], i: number, to: Spot): Spot[] => {
  const others = at.filter((_, j) => j !== i);
  const here = at[i];
  const out = NEAR + 0.01;
  const ends: Spot[] = [to, ...others.map((o): Spot => {
    const d = Math.hypot(to[0] - o[0], to[1] - o[1]);
    return d ? [o[0] + (out / d) * (to[0] - o[0]), o[1] + (out / d) * (to[1] - o[1])] : [o[0] - out, o[1]];
  }), ...others.flatMap((o) => atEdge(o, out)), ...meet(others[0], others[1], out)];
  const corners = others.flatMap((o) => Array.from({ length: CORNERS }, (_, k): Spot => [o[0] + WIDE * Math.cos((2 * Math.PI * k) / CORNERS), o[1] + WIDE * Math.sin((2 * Math.PI * k) / CORNERS)]));
  const spots = [here, ...[...ends, ...corners].filter((p) => inside(p) && clear(p, p, others))];
  const off = (p: Spot) => Math.hypot(p[0] - to[0], p[1] - to[1]);
  // The shortest ways from the present place to all others that can be reached from corner to corner.
  const long = spots.map((_, k) => (k ? Infinity : 0));
  const from = spots.map(() => -1);
  const done = spots.map(() => false);
  for (;;) {
    let k = -1;
    for (let n = 0; n < spots.length; n++) if (!done[n] && long[n] < Infinity && (k < 0 || long[n] < long[k])) k = n;
    if (k < 0) break;
    done[k] = true;
    if (off(spots[k]) < 1e-9) break;
    for (let n = 1; n < spots.length; n++) {
      if (done[n]) continue;
      const d = long[k] + Math.hypot(spots[n][0] - spots[k][0], spots[n][1] - spots[k][1]);
      if (d < long[n] && clear(spots[k], spots[n], others)) [long[n], from[n]] = [d, k];
    }
  }
  let best = 0;
  for (let n = 1; n < spots.length; n++) if (done[n] && off(spots[n]) < off(spots[best]) - 1e-6) best = n;
  const way: Spot[] = [];
  for (let k = best; k > 0; k = from[k]) way.unshift(spots[k]);
  return way;
};
/** Go at most the length `by` along a way. The part that is left is given back too. If the next step is blocked, the person stays and gives up the rest of the way. Later parts are not looked at yet. */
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
