/** A ring of strips. `fits[i]` says whether the marked sides fit at the joint between strip i and the next one. */
export const flip = (fits: boolean[], i: number) => fits.map((v, j) => (j === i || j === (i + fits.length - 1) % fits.length ? !v : v));

export const wrong = (fits: boolean[]) => fits.filter((v) => !v).length;

/** The strips to be turned, one after the other, so that all joints but the last one fit. */
export function repair(fits: boolean[]) {
  const turned: number[] = [];
  let now = fits;
  for (let i = 1; i < fits.length; i++)
    if (!now[i - 1]) {
      now = flip(now, i);
      turned.push(i);
    }
  return { turned, now };
}
