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
/** In the field: walk towards a place in short steps, and slide round whoever is in the way. The whole way keeps the distance NEAR. */
export const walk = (at: Spot[], i: number, to: Spot): Spot => {
  const others = at.filter((_, j) => j !== i);
  let [x, y] = at[i];
  for (let k = 0; k < 600; k++) {
    const left = Math.hypot(to[0] - x, to[1] - y);
    if (left < 1e-6) break;
    const s = Math.min(1, 3 / left);
    let p: Spot = [x + s * (to[0] - x), y + s * (to[1] - y)];
    const q = others.find((o) => Math.hypot(p[0] - o[0], p[1] - o[1]) < NEAR);
    if (q) {
      const f = NEAR / Math.hypot(p[0] - q[0], p[1] - q[1]);
      p = [q[0] + f * (p[0] - q[0]), q[1] + f * (p[1] - q[1])];
    }
    const blocked = p[0] < 24 || p[0] > 616 || p[1] < 24 || p[1] > 276 || others.some((o) => Math.hypot(p[0] - o[0], p[1] - o[1]) < NEAR - 1e-6);
    if (blocked || Math.hypot(p[0] - x, p[1] - y) < 0.01) break;
    [x, y] = p;
  }
  return [x, y];
};
/** On a circle of length 1, too, nobody can overtake. */
export const turn = (t: number[], i: number, to: number, gap: number) => {
  const rel = (v: number) => ((((v - t[i]) % 1) + 1.5) % 1) - 0.5; // from the old place, between −1/2 and 1/2
  const ahead = Math.min(...t.map((v, j) => (j === i ? 1 : (((v - t[i]) % 1) + 1) % 1)));
  const behind = Math.min(...t.map((v, j) => (j === i ? 1 : (((t[i] - v) % 1) + 1) % 1)));
  const d = Math.min(ahead - gap, Math.max(gap - behind, rel(to)));
  return t.map((v, j) => (j === i ? (((v + d) % 1) + 1) % 1 : v));
};
