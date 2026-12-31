/** The wave f(x) = exp(-1/x²) sin(1/x), which crosses the axis infinitely often near 0, and a line at the height c.
 *
 * Near 0 the wave is far too flat to be seen. So heights are drawn on another scale: c = ± exp(-1/h²) is drawn at ± h.
 * On this scale the wave runs between the two straight lines h = ± x. */

/** The place at which the wave is drawn over x, between -|x| and |x|. */
export function drawn(x: number) {
  if (x === 0) return 0;
  const u = 1 / x;
  const s = Math.sin(u);
  return s === 0 ? 0 : Math.sign(s) / Math.sqrt(u * u - Math.log(Math.abs(s)));
}

/** The k-th crest or trough beside 0: the only u between kπ and (k + 1)π with tan u = 1/(2u), and the place |h| at which it is drawn. */
export function crest(k: number) {
  let [lo, hi] = [k * Math.PI, k * Math.PI + 1];
  for (let i = 0; i < 60; i++) {
    const u = (lo + hi) / 2;
    if (Math.tan(u) < 1 / (2 * u)) lo = u;
    else hi = u;
  }
  return { u: lo, h: Math.abs(drawn(1 / lo)) };
}

/** How many points of the wave over [-1, 1] lie at the drawn height h, for 0 < |h| < 0.9 and h not exactly at a crest. */
export function crossings(h: number) {
  let n = 0;
  while (crest(n + 1).h > Math.abs(h)) n++;
  return 1 + 2 * n;
}

/** Where they are: the places x, from left to right. */
export function places(h: number) {
  const all: number[] = [];
  const a = Math.abs(h);
  // On the side where the wave has the sign of h between 1 and 1/π there is one more point than the pairs.
  // From an axis point the wave rises to a crest, and from a crest it falls to one. The sine of kπ is not exactly 0 here, so this is said and not computed.
  const solve = (u: number, v: number, up: boolean) => {
    let [lo, hi] = [u, v];
    for (let i = 0; i < 60; i++) {
      const m = (lo + hi) / 2;
      if (Math.abs(drawn(1 / m)) < a === up) lo = m;
      else hi = m;
    }
    return 1 / lo;
  };
  all.push(solve(1, Math.PI, false));
  for (let k = 1; ; k++) {
    const { u, h: top } = crest(k);
    if (top <= a) break;
    // sin is positive between kπ and (k+1)π for even k, and x → -x turns the wave over.
    const side = k % 2 ? -1 : 1;
    all.push(side * solve(k * Math.PI, u, true), side * solve(u, (k + 1) * Math.PI, false));
  }
  return all.map((x) => (h < 0 ? -x : x)).sort((x, y) => x - y);
}

/** The n in 10⁻ⁿ, for the true height exp(-1/h²). */
export const zeros = (h: number) => Math.round(1 / (h * h) / Math.LN10);
