/** "There is a y with …", said of x on a clock with q hours, where the letters y and z name hours outside. */
export const SAYS = [
  { name: "something other than x", eq: (x: string, b = "y") => `¬ ${b} = ${x}`, ok: (y: number, x: number) => y !== x },
  { name: "x is twice something", eq: (x: string, b = "y") => `${b} + ${b} = ${x}`, ok: (y: number, x: number, q: number) => (y + y) % q === x },
  { name: "x is one more than something", eq: (x: string, b = "y") => `${b} + 1 = ${x}`, ok: (y: number, x: number, q: number) => (y + 1) % q === x },
];
export const TERMS = [
  { name: "1", v: () => 1, caught: false },
  { name: "z", v: (_: number, z: number) => z, caught: false },
  { name: "z + 1", v: (_: number, z: number) => z + 1, caught: false },
  { name: "y", v: (y: number) => y, caught: true },
  { name: "y + 1", v: (y: number) => y + 1, caught: true },
];
/** The thing is given to x, and then the formula is read. */
export const given = (s: number, t: number, y: number, z: number, q: number) => Array.from({ length: q }, (_, m) => m).some((m) => SAYS[s].ok(m, TERMS[t].v(y, z) % q, q));
/** The name is inserted, and inside the quantifier y is overwritten. */
export const inserted = (s: number, t: number, z: number, q: number) => Array.from({ length: q }, (_, m) => m).some((m) => SAYS[s].ok(m, TERMS[t].v(m, z) % q, q));
