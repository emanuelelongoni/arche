/** What a player ends with who bets these stakes on heads, one after the other, and goes home after the first win. The last outcome is that heads never comes. */
export function ends(stakes: number[]) {
  let lost = 0;
  const out = stakes.map((s, i) => {
    const total = s - lost;
    lost += s;
    return { weight: 2 ** -(i + 1), total };
  });
  return [...out, { weight: 2 ** -stakes.length, total: lost ? -lost : 0 }];
}
export const mean = (o: { weight: number; total: number }[]) => o.reduce((a, x) => a + x.weight * x.total, 0);
export const ahead = (o: { weight: number; total: number }[]) => o.reduce((a, x) => a + (x.total > 0 ? x.weight : 0), 0);
