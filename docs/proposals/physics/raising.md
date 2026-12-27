# Raising the three readings of part 2

The owner, 27 December 2026: every reading gets the raised form, described in `docs/agents/raising-readings.md` (pull request 2181). The three readings of this branch are raised here, in the same pull request, once 2181 is in the base branch: until then the site of this branch does not know the "Read it as" notes and the new kit of tools. This page holds what is decided and prepared. It is removed when the readings carry their `raised:` line.

Done: `again.yaml` for all three. The mathematics of the tools, without any display, in `web/components/study/hands/ana-rates/` and `phys-force/`, tested in `web/tests/unit/hands-physics.test.ts`. The displays are not built.

## What happens if the rate depends on the state alone?

| Tool | Where | What the reader moves | What the page answers |
|---|---|---|---|
| `ana-rates/announce` (`people.ts`) | "See the last day in the data", after the paragraph on the data | From which year to which year they know the numbers | The straight line through what they know, and the last day they would have announced. Someone who knows the years from 1700 announces 2020 in the year 1960, and 2028 in the year 2020: the day moves away while one waits for it. |
| `ana-rates/two-ends` (`powers.ts`) | After the pause on last days; again after the bucket | The power $p$ in $x' = x^p$, later in $x' = -x^p$, and the beginning | The area, and whether there is a last day, or an arrival at $0$, and when. The chosen $p$ is kept. Only for $p = 1$ do both ends lie infinitely far away. |
| `ana-rates/own-law` (`lines.ts`) | In the place of `::live rules` | The curve of $f$, by five grips, and the beginning | The arrows, the places of rest, and where *this* motion goes: it stays, approaches a named place without arriving, or leaves every bound. To begin with: room for only so many; a place of rest that is left on both sides; no place of rest; a whole piece of rest. |

- New claim for `mathematics.yaml`: for $a > 0$ the time from $a$ to infinity by $x' = x^p$ is $\frac{a^{1-p}}{p-1}$ if $p > 1$ and infinite otherwise; the time from $a$ to $0$ by $x' = -x^p$ is $\frac{a^{1-p}}{1-p}$ if $p < 1$ and infinite otherwise.
- `::worlds`: none. Laws on a line are one setting.
- Proof on the bench: on the page of `ana.rates.one-way`, not here. The story turns on the area, not on what each condition is for.
- Large picture: none. The pictures in the margin are read in passing, and the curve of the data becomes the tool.

Read it as, after the first display of "Ask when, not where":

```text
$x'$ | x prime
$x' = f(x)$ | x prime is f of x
$\int_{x_0}^y \frac{ds}{f(s)}$ | the integral from x nought to y of d s over f of s
```

## Why does nearly everything swing in the same way?

| Tool | Where | What the reader moves | What the page answers |
|---|---|---|---|
| `ana-rates/wheel` | After the pause with $\omega = 2$ | The tip of the arrow $(p, \frac v\omega)$, the number $\omega$, and the time | The wheel, its shadow and the arrow in one picture. How far out it swings, when it comes back, and that a longer arrow changes the first and not the second. The arrow $0$ rests. |
| `ana-rates/own-valley` (`valleys.ts`) | After the theorem on small swings; again in "Is it really every lowest point?", in the place of `::live returns` | The shape of a valley, and how far out they let go | The time of this swing beside that of the spring at the bottom, and how narrow a swing must be so that all narrower ones keep time within one percent. To begin with: a thread, a lopsided valley, $x^4$, a corner. For the last two there is no such width. If the thing leaves the valley, the page says so. |

- No new claim: the times are calculated for one example. That the period of narrow swings tends to $\frac{2\pi}\omega$ is the theorem of the text.
- `::worlds`: considered for car, bottle and thread. None: for a car the law is an assumption, so the tellings would not be equally exact.
- Proof on the bench: on the page of `ana.rates.small-swings`, if at all.
- Large picture: none, because the wheel is in the reader's hand.

Read it as, after the display $x'' = -\omega^2x$:

```text
$x''$ | x double prime
$x'' = -\omega^2x$ | x double prime is minus omega squared x
$\varphi$ | phi
```

## What does the air do to a falling body?

| Tool | Where | What the reader moves | What the page answers |
|---|---|---|---|
| `phys-force/own-race` (`falls.ts`) | In the place of `::live cases` | Both heights by hand, the number of nested cases, the law of the push, and the time | Who arrives first and by how much; from which height the many would have to fall to arrive together with the single one. Then the same race from greater heights: by the square the delay hardly changes, by $v$ the lead grows. |
| `phys-force/own-fall` (`falls.ts`) | After the pause on Galileo | A body and a height | Whether one may leave the air out for *this* fall: the height as a part of $\ell$, the seconds and the speed it costs. To begin with: a paper case, a drop of rain, a tennis ball, a steel ball. All lengths are marked as estimated, and for the drop the page says that its height of fall hardly matters. |

- No new claim: the delay $\tau\log2$ in the limit is claim m4.
- `::worlds`: none.
- Proof on the bench: none. The proof is a calculation.
- Large picture: none.

Read it as, after the display of $W\tanh\frac t\tau$:

```text
$\varrho$ | rho
$\tau$ | tau
$\tanh$ | tanch, or "hyperbolic tangent"
$\log\cosh u$ | log of cosh of u
```

$\varrho$ stands earlier, in "A fall that comes to an end", so its row goes there.

## Order of work

1. Astra's corrections to the texts, if they have come.
2. Merge the base branch with 2181 in it, enter the notes, build the displays, look at each at 1440 and 390 in its odd cases.
3. The new claim with `status: open`. Then `raised:`, `python3 tools/hands.py`, and `tools/check.py --record`.
