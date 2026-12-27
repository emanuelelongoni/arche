/** W[x][y]: the person x is awake in the hour y. */
export type Watch = boolean[][];
export const hoursOf = (w: Watch) => w[0].map((_, y) => y);
export const awake = (w: Watch, y: number) => w.map((_, x) => x).filter((x) => w[x][y]);

/** The four sentences with two different quantifiers: whether each is true, and what shows it. */
export function four(w: Watch) {
  const [who, when] = [w.map((_, x) => x), hoursOf(w)];
  const night = when.find((y) => !who.some((x) => w[x][y]));
  const always = who.find((x) => when.every((y) => w[x][y]));
  const sleeper = who.find((x) => !when.some((y) => w[x][y]));
  const full = when.find((y) => who.every((x) => w[x][y]));
  return { night, always, sleeper, full };
}

/** The best move of the player who names something first: rows (a person) for the believer, columns (an hour) for the doubter. */
export function opening(w: Watch, person: boolean): number | undefined {
  return person ? four(w).always : four(w).night;
}
/** The best answer of the player who moves second: an hour, if a person has been named, or else a person. */
export const answer = (w: Watch, person: boolean, named: number) => Math.max(0, person ? w[named].indexOf(false) : w.findIndex((r) => r[named]));
