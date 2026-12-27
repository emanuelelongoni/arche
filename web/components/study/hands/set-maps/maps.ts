// Maps between small finite sets, written as the list of their values.

export const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);
/** How many arrows arrive at each point of the target. */
export const fibres = (f: number[], m: number) => upTo(m).map((y) => f.filter((v) => v === y).length);
export const injective = (f: number[], m: number) => fibres(f, m).every((k) => k <= 1);
export const surjective = (f: number[], m: number) => fibres(f, m).every((k) => k >= 1);
/** The number of maps g with g(f(x)) = x for all x: each point that is not a value goes anywhere. */
export const waysAfter = (f: number[], m: number) => (injective(f, m) ? f.length ** (m - f.length) : 0);
/** The number of maps h with f(h(y)) = y for all y: a choice in each fibre. */
export const waysBefore = (f: number[], m: number) => fibres(f, m).reduce((p, k) => p * k, 1);
