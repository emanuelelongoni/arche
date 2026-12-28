/**
 * A law x' = f(x) that the reader draws: f is given at the places 0, 1, 2, ... and straight between them. To the left and to
 * the right of the drawing it keeps its last value. Such an f is never too steep, so the theorem speaks of all of them.
 */
export type Law = number[];

export function rate(law: Law, x: number) {
  if (x <= 0) return law[0];
  if (x >= law.length - 1) return law[law.length - 1];
  const i = Math.floor(x);
  return law[i] + (law[i + 1] - law[i]) * (x - i);
}

/** The places of rest in the drawing. Where f is 0 on a whole piece, both ends of the piece are named. */
export function rests(law: Law) {
  const out: number[] = [];
  law.forEach((f, i) => {
    if (f === 0) out.push(i);
    else if (i + 1 < law.length && f * law[i + 1] < 0) out.push(i + f / (f - law[i + 1]));
  });
  return out;
}

/** Where a motion from a goes: it stays, it approaches the next place of rest, or it leaves every bound. */
export function fate(law: Law, a: number): { kind: "stays" } | { kind: "approaches"; place: number } | { kind: "leaves"; up: boolean } {
  const f = rate(law, a);
  if (f === 0 || rests(law).some((r) => Math.abs(r - a) < 1e-9)) return { kind: "stays" };
  const ahead = rests(law).filter((r) => (r - a) * f > 0);
  if (!ahead.length) return { kind: "leaves", up: f > 0 };
  return { kind: "approaches", place: f > 0 ? Math.min(...ahead) : Math.max(...ahead) };
}

/** The place at the time t >= 0, exactly: on a piece where f is straight, the motion is an exponential function. */
export function place(law: Law, a: number, t: number) {
  let x = a;
  let left = t;
  if (fate(law, a).kind === "stays") return a;
  const top = law.length - 1;
  for (;;) {
    const f = rate(law, x);
    if (f === 0) return x;
    const up = f > 0;
    if (up ? x >= top : x <= 0) return x + f * left;
    const edge = up ? (x < 0 ? 0 : Math.floor(x) + 1) : x > top ? top : Math.ceil(x) - 1;
    const slope = x < 0 || x > top ? 0 : rate(law, Math.max(x, edge)) - rate(law, Math.min(x, edge));
    const m = slope === 0 ? 0 : slope / Math.abs(edge - x);
    const g = f + m * (edge - x);
    const needed = Math.abs(m) < 1e-12 ? (edge - x) / f : g * f > 0 ? Math.log(g / f) / m : Infinity;
    if (needed > left) return Math.abs(m) < 1e-12 ? x + f * left : x + (f * Math.expm1(m * left)) / m;
    x = edge;
    left -= needed;
  }
}
