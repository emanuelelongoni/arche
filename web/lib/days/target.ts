// The payments of the wager in an order that leads to any amount one likes (Riemann).
/** Odd parts are received, even parts are given back: +1, +1/3, +1/5, … and −1/2, −1/4, … Each comes once. */
export function towards(target: number, count: number): { payments: number[]; total: number } {
  const payments: number[] = [];
  let [total, odd, even] = [0, 1, 2];
  for (let i = 0; i < count; i++) {
    const p = total <= target ? odd : -even;
    if (p > 0) odd += 2;
    else even += 2;
    total += 1 / p;
    payments.push(p);
  }
  return { payments, total };
}
