/** Two functions on the open interval from 0 to 8, each given by its values at 0, 1, …, 8 and straight in between. */
export type Broken = number[];

export const at = (f: Broken, x: number) => {
  const i = Math.min(Math.floor(x), f.length - 2);
  return f[i] + (x - i) * (f[i + 1] - f[i]);
};

const same = (f: Broken, g: Broken, i: number) => f[i] === g[i];

/** Do they agree on some open interval around x? */
export function sameGerm(f: Broken, g: Broken, x: number) {
  const around = Number.isInteger(x) ? [x - 1, x, x + 1] : [Math.floor(x), Math.floor(x) + 1];
  return around.every((i) => same(f, g, i));
}

/** The open intervals on which the germs are the same, from left to right. */
export function agree(f: Broken, g: Broken) {
  const runs: [number, number][] = [];
  for (let i = 0; i < f.length - 1; i++) {
    if (!same(f, g, i) || !same(f, g, i + 1)) continue;
    if (runs.at(-1)?.[1] === i) runs.at(-1)![1] = i + 1;
    else runs.push([i, i + 1]);
  }
  return runs;
}

/** The places between 0 and 8 with the same value but not the same germ. */
export function onlyValue(f: Broken, g: Broken) {
  const all: number[] = [];
  for (let i = 0; i < f.length - 1; i++) {
    const [d, e] = [f[i] - g[i], f[i + 1] - g[i + 1]];
    if (i > 0 && d === 0 && !sameGerm(f, g, i)) all.push(i);
    if (d * e < 0) all.push(i + d / (d - e));
  }
  return all;
}
