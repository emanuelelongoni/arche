export type Pupil = { hours: number; passed: boolean };

export const sigma = (t: number) => 1 / (1 + Math.exp(-t));
const soft = (t: number) => (t > 30 ? t : Math.log(1 + Math.exp(t)));

/** The logarithm of the chance of all results for the curve σ(a + bx). */
export const logChance = (all: Pupil[], a: number, b: number) => -all.reduce((s, p) => s + soft(p.passed ? -(a + b * p.hours) : a + b * p.hours), 0);

export type Answer =
  /** One best curve, or, if all hours are equal, one of many with the same height there. */
  | { kind: "best"; a: number; b: number; many: boolean }
  /** All results are the same. */
  | { kind: "same"; passed: boolean }
  /** Some place separates the results. `up`: those with more hours passed. `most`: what the product comes near to. */
  | { kind: "parted"; at: number; up: boolean; most: number; on: number };

export function answer(all: Pupil[]): Answer {
  const yes = all.filter((p) => p.passed).map((p) => p.hours);
  const no = all.filter((p) => !p.passed).map((p) => p.hours);
  if (!yes.length || !no.length) return { kind: "same", passed: !no.length };
  const hours = all.map((p) => p.hours);
  if (Math.max(...hours) === Math.min(...hours)) return { kind: "best", a: Math.log(yes.length / no.length), b: 0, many: true };
  for (const up of [true, false]) {
    const [low, high] = up ? [no, yes] : [yes, no];
    const [end, start] = [Math.max(...low), Math.min(...high)];
    if (end > start) continue;
    const on = end === start ? all.filter((p) => p.hours === end) : [];
    const k = on.filter((p) => p.passed).length;
    const share = on.length ? k / on.length : 1;
    return { kind: "parted", at: (end + start) / 2, up, on: on.length, most: on.length ? share ** k * (1 - share) ** (on.length - k) : 1 };
  }
  // Newton's steps, halved until the hill rises.
  let [a, b] = [0, 0];
  for (let step = 0; step < 200; step++) {
    let [ga, gb, haa, hab, hbb] = [0, 0, 0, 0, 0];
    for (const p of all) {
      const s = sigma(a + b * p.hours);
      const [g, h] = [+p.passed - s, s * (1 - s)];
      [ga, gb, haa, hab, hbb] = [ga + g, gb + g * p.hours, haa + h, hab + h * p.hours, hbb + h * p.hours ** 2];
    }
    if (Math.abs(ga) + Math.abs(gb) < 1e-10) break;
    const det = haa * hbb - hab * hab;
    const [da, db] = [(hbb * ga - hab * gb) / det, (haa * gb - hab * ga) / det];
    let t = 1;
    while (t > 1e-6 && logChance(all, a + t * da, b + t * db) < logChance(all, a, b)) t /= 2;
    [a, b] = [a + t * da, b + t * db];
  }
  return { kind: "best", a, b, many: false };
}
