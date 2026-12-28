type E = { name: string; l: (y: number, q: number) => number; r: (y: number, q: number) => number };
/** Equations with the one letter y, in the language with 0, 1, + and ·, read on a clock with q hours. */
export const EQS: E[] = [
  { name: "y · y = 1 + 1", l: (y) => y * y, r: () => 2 },
  { name: "y + y = 1", l: (y) => y + y, r: () => 1 },
  { name: "y · y + 1 = 0", l: (y) => y * y + 1, r: () => 0 },
  { name: "y · y = y", l: (y) => y * y, r: (y) => y },
  { name: "y · y · y = y", l: (y) => y * y * y, r: (y) => y },
];
export const line = (e: number, q: number) => Array.from({ length: q }, (_, y) => ({ l: EQS[e].l(y, q) % q, r: EQS[e].r(y, q) % q }));
export const truth = (e: number, q: number, every: boolean) => {
  const ok = line(e, q).map((v) => v.l === v.r);
  return every ? ok.every(Boolean) : ok.some(Boolean);
};
