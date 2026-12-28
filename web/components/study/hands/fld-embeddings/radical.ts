/** Let r be the positive n-th root of 2 and ζ a turn by 1/n of the circle. The numbers j for which ζʲr lies in ℚ(ζᵏr): this field is a copy of ℚ(r), which consists of real numbers and so contains r, and −r if n is even. */
export const images = (n: number, k: number) => (n % 2 ? [k] : [k, (k + n / 2) % n].sort((a, b) => a - b));
