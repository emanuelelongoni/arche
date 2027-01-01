# Notes on "The few that count"

Written by Opus 5.6, 30 December 2026. It is the long page to the ten readings of the inquiry `large-parameter`.

## Sources

Opened on 30 December 2026.

| Sentence | Source |
|---|---|
| Erdős conjectured that 1 + 2 = 3 is the only solution, and this is not proved | [MathWorld](https://mathworld.wolfram.com/Erdos-MoserEquation.html) |
| A solution with k ≥ 2 has m > 10^(10^9) | [arXiv 0907.1356](https://arxiv.org/abs/0907.1356), abstract and introduction. MathWorld names larger bounds of 2024 and 2026, whose sources were not opened. The sentence of the text stays true with them |
| The competition of 1818, Poisson, Arago's disc of 2 mm fixed with wax | [Arago spot](https://en.wikipedia.org/wiki/Arago_spot), section History |
| Zone plates for X-rays | [Zone plate](https://en.wikipedia.org/wiki/Zone_plate) |
| Kelvin 1887 | [Kelvin wake pattern](https://en.wikipedia.org/wiki/Kelvin_wake_pattern), its list of references |
| Narrower wakes of fast boats, and the finite size of the boat as the reason | [arXiv 1304.2653](https://arxiv.org/abs/1304.2653), abstract. It is the authors' model; others have written on it since |
| 10^-10 for a planet like the Earth, holes in place of grey glass | [astro-ph/0404388](https://arxiv.org/abs/astro-ph/0404388), introduction |
| The circle problem: Hardy's conjecture, the lower bound, 209/670 claimed in October 2026 | [arXiv 2610.21730](https://arxiv.org/abs/2610.21730), version 1, read in the paper (page 1 to 4). A preprint: look again before the text goes online |
| 0.31448 (0.6290 for the radius) in 2023 | [arXiv 2308.14859](https://arxiv.org/abs/2308.14859), abstract page. The number is taken from the preprint of 2026, which quotes it |

## On trust

In the main line the theorems with a link to an atom, and the formula for the Fourier transform of the bell, which is given for use without a link (claim `bell-transform`). Told as history or as physics, and no argument leans on it beyond what the text says: the speed of waves in deep water, the picture of the arrows for light, the bounds for the circle problem and for the equation of Erdős and Moser.

Calculations, repeated by `check.mjs`: all numbers for sums, coins, money, openings, shells and slices. The average number of meetings of four friends, 0.49: the sum over the first 10 000 rounds is 0.48737, and the rest is below 0.0072, because the chance after round n is at most $2(\pi(n - 1))^{-3/2}$. The largest $p_k$ of n = 2m satisfies $m\,p_m^2 < 1/\pi$: these numbers go to $1/\pi$, and they rise, because the quotient of the one for m + 1 and the one for m is $\frac{(2m + 1)^2}{4m(m + 1)} > 1$. The sum of `check.mjs` keeps the $p_k$ with $|k - \lfloor n/2\rfloor| \le 4\lceil\sqrt n\rceil + 2$. So each one that it leaves out is more than $4\sqrt n$ steps from $\frac n2$. For even n it is below $e^{-16}$ by `bell`. For odd n it is the mean of two neighbours in the row before, which are more than $4\sqrt n - \frac12$ steps from the middle of that row. There $(4\sqrt n - \frac12)^2/(n - 1) \ge 15.75$, and the largest chance is at most $\frac12$, so the mean is below $\frac12e^{-15.75} < e^{-16}$. The fourth powers are thus below $e^{-64}$. There are fewer than 51 million of them, so together they are less than $10^{-20}$. The largest one for odd n is not larger than that for n - 1, and the sum of the $p_k^2$ is the largest chance for 2n throws. For the smooth opening the text claims only what it proves: faster than every power, and not like an exponential function.

## Theorems

Statements of the atoms were read. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| Laplace's method | `ana.asymptotics.laplace` |
| Area under the bell | `ana.integral.gaussian` |
| Strong law of large numbers (try quarter) | `prob.martingales.strong-law` |
| Stirling's formula (try crowd) | `ana.series.stirling` |
| Weak law of large numbers | `prob.finite.markov-chebyshev`, part (c) |
| The walk to a neighbour chosen at random comes home with probability 1 in the plane, and in space with a probability between 0 and 1 | `prob.finite.polya`, for the walk with 2d neighbours. The walk of the differences of the friends has other steps. The text proves its own case and only says that the border is the same |
| One simple standstill | `ana.asymptotics.stationary-phase` |
| Polynomials come near to continuous functions (try parts) | `ana.integral.weierstrass` |

`mathematics.yaml` lists further statements that the text makes in its own words, those that carry the argument and not every sentence, all without a certificate.

## Neighbours

- The readings use a copier and lamps, the bell beyond a border, dancing guests, a walk with turns, a walk of twenty steps, the rainbow and a guitar string. None of these stories is told again here. Four single tasks are near to them: `radius` finds a top that moves and keeps its width, as `involutions.who-is-watching` does (linked); `family` stands near a pause of the Airy reading; `flat` with the fourth power and the first half of `parts` occur in the readings on Laplace and on stationary phase. The sum of powers, the friends, the game with 1.5 and 0.6, the light in the shadow, the wake, the openings and the shell occur in no other text of the library (searched on 30 December in the inquiries, readings, pages, treatises and designs).
- `dev.ana.transform.poisson.almost-ten` has a sum that is 10 up to 135 zeros. It is another case of "less than every power", and it is not repeated here.
- The assignment `ring-in-the-pond` of this inquiry asks for a film of what "half as fast as the crests" says.
