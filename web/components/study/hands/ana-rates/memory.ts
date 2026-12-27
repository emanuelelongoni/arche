/** The state after n stretches of the time 1, in each of which the surroundings keep one value, for x′ = a(b − x) with a = log 2 / half. */
export function states(b: number[], start: number, half: number) {
  const left = 2 ** (-1 / half);
  const all = [start];
  for (const v of b) all.push(v + (all[all.length - 1] - v) * left);
  return all;
}

/** The state at any time from 0 to b.length. */
export function state(b: number[], start: number, half: number, t: number) {
  const i = Math.min(b.length - 1, Math.floor(t));
  return b[i] + (states(b, start, half)[i] - b[i]) * 2 ** (-(t - i) / half);
}

/** What the beginning and each stretch weigh at the end. Together this is 1. */
export function weights(n: number, half: number) {
  const left = 2 ** (-1 / half);
  return [left ** n, ...Array.from({ length: n }, (_, i) => (1 - left) * left ** (n - 1 - i))];
}

/** A thing that follows a wave of the period `year` and is late by `lag`, both in days: its height as a part of the height outside, and its halving time in days. */
export function follower(lag: number, year: number) {
  const angle = (2 * Math.PI * lag) / year;
  const a = (2 * Math.PI) / year / Math.tan(angle);
  return { angle, height: Math.cos(angle), half: Math.LN2 / a };
}
