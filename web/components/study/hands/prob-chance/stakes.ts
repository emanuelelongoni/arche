/** What a player ends with who bets these stakes on heads, one after the other, and goes home as soon as heads comes. The last outcome is that heads never comes. */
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
/** Who never loses more than `loss` coins and plays fair bets is at least one coin ahead with at most the chance loss/(loss + 1). Does this plan reach it? */
export const best = (o: { weight: number; total: number }[]) => {
  const loss = Math.max(0, ...o.map((x) => -x.total));
  return { loss, reached: ahead(o) * (loss + 1) === loss };
};
