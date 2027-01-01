/** What a host may let you see, in thirtieths: h[i] says in how many of ten cases door 3 is opened if the prize is behind door i + 1, and otherwise it is door 2. The third row puts the two sights of the prize together. `chance` belongs to the sight, `yours` to the part of it in which the prize is behind door 1. */
export function sights([a, b, c]: number[]) {
  return [
    { door: 3, empty: true, chance: a + b, yours: a },
    { door: 2, empty: true, chance: 20 - a - c, yours: 10 - a },
    { door: 0, empty: false, chance: 10 - b + c, yours: 0 },
  ];
}
