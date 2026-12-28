// A speed over one hour, given at seven times, ten minutes apart, and straight between them. Times in minutes, speeds in km/h, ways in km.
export type Speed = number[];
export const TEN = 10;
export const speedAt = (v: Speed, t: number) => {
  const i = Math.min(v.length - 2, Math.floor(t / TEN));
  return v[i] + ((v[i + 1] - v[i]) * (t - i * TEN)) / TEN;
};
/** The lowest and the highest speed from the time s to the time t. */
export function between(v: Speed, s: number, t: number): [number, number] {
  const all = [speedAt(v, s), speedAt(v, t), ...v.filter((_, i) => i * TEN > s && i * TEN < t)];
  return [Math.min(...all), Math.max(...all)];
}
export function sums(v: Speed, n: number) {
  const boxes = Array.from({ length: n }, (_, i) => between(v, (60 * i) / n, (60 * (i + 1)) / n));
  return { boxes, lower: boxes.reduce((s, b) => s + b[0], 0) / n, upper: boxes.reduce((s, b) => s + b[1], 0) / n };
}
/** The way from the start to the time t. */
export function way(v: Speed, t: number) {
  let s = 0;
  for (let i = 0; i < v.length - 1 && i * TEN < t; i++) {
    const end = Math.min(t, (i + 1) * TEN);
    s += ((v[i] + speedAt(v, end)) / 2) * (end - i * TEN);
  }
  return s / 60;
}
export const steady = (v: Speed) => v.every((x, i) => i === 0 || x >= v[i - 1]) || v.every((x, i) => i === 0 || x <= v[i - 1]);
