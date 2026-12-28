/** Which squares of a sheet are coloured, row after row from the bottom. */
export type Sheet = { wide: number; high: number; on: readonly boolean[] };
export const coloured = ({ wide, high, on }: Sheet, i: number, j: number) => i >= 0 && j >= 0 && i < wide && j < high && on[j * wide + i];

/** The sides at the border, each walked with its square on the left, and the number of the sides that are walked twice. */
export function border(s: Sheet) {
  const sides: { from: [number, number]; to: [number, number] }[] = [];
  let twice = 0;
  for (let j = 0; j < s.high; j++)
    for (let i = 0; i < s.wide; i++) {
      if (!coloured(s, i, j)) continue;
      if (!coloured(s, i, j - 1)) sides.push({ from: [i, j], to: [i + 1, j] });
      if (!coloured(s, i + 1, j)) sides.push({ from: [i + 1, j], to: [i + 1, j + 1] });
      else twice++;
      if (!coloured(s, i, j + 1)) sides.push({ from: [i + 1, j + 1], to: [i, j + 1] });
      else twice++;
      if (!coloured(s, i - 1, j)) sides.push({ from: [i, j + 1], to: [i, j] });
    }
  return { sides, twice };
}

/** The work of the arrows (0, x) on the upright sides: what goes up counts x, what goes down −x. */
export function upright(s: Sheet) {
  const { sides } = border(s);
  const up = sides.filter((q) => q.to[1] > q.from[1]).map((q) => q.from[0]);
  const down = sides.filter((q) => q.to[1] < q.from[1]).map((q) => q.from[0]);
  const sum = (a: number[]) => a.reduce((x, y) => x + y, 0);
  return { up: sum(up), down: sum(down), work: sum(up) - sum(down) };
}
