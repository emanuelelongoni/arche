# Notes on "Nothing found"

Written by Opus 5.6, 27 December 2026. Design `diophantine`.

The design asks what can be done with an equation in integers. The text asks when one may stop looking for a solution. It keeps the design's ideas (lines, squeeze, descent, more numbers) and adds Pell's equation, where a search is sure to succeed, and Hilbert's tenth problem, where no rule for stopping exists. Sums of two cubes, the ideals behind $y^2+26=x^3$ and the equation $y^2+7=2^n$ of the design are left out.

## Sources

Opened on 27 December 2026. The original papers were not opened.

| Sentence | Source |
|---|---|
| Plimpton 322: age, the row with 12709 and 18541, what is missing, the dispute | [Plimpton 322](https://en.wikipedia.org/wiki/Plimpton_322) |
| Markov, two papers of 1879 and 1880; Frobenius 1913 | [Markov number](https://en.wikipedia.org/wiki/Markov_number) |
| Tested up to $10^{500000}$ in 2026 | [Tan and Zhang, abstract](https://arxiv.org/abs/2611.01007) |
| Bhāskara and $d=61$; Fermat's challenge of 1657 with the same number; Lagrange | [MacTutor, Pell's equation](https://mathshistory.st-andrews.ac.uk/HistTopics/Pell/), [Pell's equation](https://en.wikipedia.org/wiki/Pell%27s_equation) |
| The cattle, 206 545 digits | [Archimedes's cattle problem](https://en.wikipedia.org/wiki/Archimedes%27s_cattle_problem) |
| Fermat's claim on $y^2+2=x^3$; that $y^2=x^3+7$ has no solution, with the same proof | [Keith Conrad, Examples of Mordell's equation](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf) |
| Lamé, Liouville, Kummer in 1847; Wiles in 1994 with the help of Taylor | [MacTutor, Fermat's last theorem](https://mathshistory.st-andrews.ac.uk/HistTopics/Fermat's_last_theorem/) |
| Hilbert's question; Davis, Putnam, Robinson, Matiyasevich 1970 with the Fibonacci numbers | [Hilbert's tenth problem](https://en.wikipedia.org/wiki/Hilbert%27s_tenth_problem), [Diophantine set](https://en.wikipedia.org/wiki/Diophantine_set) |
| Degree two is decidable, Siegel 1972 | [arXiv 2510.18794](https://arxiv.org/html/2510.18794v1) |
| Primes with 26 unknowns, 1976 | [Formula for primes](https://en.wikipedia.org/wiki/Formula_for_primes) |
| Philippe de Vitry and Levi ben Gerson, 1342 | [The Mathematical Tourist](https://mathtourist.blogspot.com/2020/10/medieval-harmony.html), [MacTutor, Levi ben Gerson](https://mathshistory.st-andrews.ac.uk/Biographies/Levi/) (some give 1343) |
| The Olympiad of 1988 | [Vieta jumping](https://en.wikipedia.org/wiki/Vieta_jumping) |
| Fermat's one complete proof, in the margin of Diophantus | [Fermat's right triangle theorem](https://en.wikipedia.org/wiki/Fermat%27s_right_triangle_theorem) |
| Three cubes: 42 in 2019, 114 not known, remainders on division by 9 | [Sums of three cubes](https://en.wikipedia.org/wiki/Sums_of_three_cubes) |

From memory, no page opened: Gödel 1931, Lagrange's four squares, the age of the universe.

**This will date.** Look again before the text goes online:

- *Fractions.* An OpenAI preprint of October 2026 and [Bhargava and Burungale](https://arxiv.org/abs/2611.16130) of November 2026 both say that no method exists for fractions. Neither is known to me as refereed. The text says that two papers appeared and are being examined.
- *Degree three.* Open, also for three unknowns, according to the abstract of [Grechuk](https://arxiv.org/abs/2612.06358) (December 2026). [Another preprint](https://arxiv.org/abs/2510.00759) once claimed that there is no method and has withdrawn that claim.
- *Markov and 114.* No proof and no solution found by searches on this day.

## Theorems and atoms

Read beside the atom's statement on `claude/inquiry-uniform-fibres`, not beside its certificate.

| Here | Atom | Difference |
|---|---|---|
| All right triangles | `nt.squares.triples`, `nt.squares.pythagorean` | none; the proof here uses the lines |
| Coprime factors of a square | `nt.squares.coprime-factors` | title only compared |
| $1+x+x^2+x^3+x^4$ | `x.nt.diophantine.squeeze` | none; the general theorem is `nt.equations.quartic-squeeze` |
| No divisor settles fourth powers | `nt.equations.false-moduli` | there the numbers have no common divisor, as $(1,m,1)$ here |
| Two fourth powers | `nt.squares.fermat-four` | none |
| One tree | `nt.diophantine.markov` | none |
| Only one and three | `nt.equations.markov-only-three` | here only that $k$ is 1 or 3 |
| Two families | `nt.equations.eg-two-families` | none |
| Pell's equation, all solutions | `nt.approx.pell`, `nt.approx.pell-all` | here only positive solutions |
| $25$ and $27$ | `nt.diophantine.square-plus` (b), `nt.diophantine.factor` | none |
| $y^2+11=x^3$ | `nt.equations.square-plus-eleven` | none |
| What equations can say, no method | `logic.diagonal.mrdp` | none |
| Always a square | `x.nt.diophantine.jumping` | none |
| In the margin | `nt.elliptic.congruent` (b) | here by Fermat's descent, without a curve |
| The triangle with $120°$, the tangent, Bhāskara's $w$, $y^2=x^3+7$, powers of 2 and 3, the two machines | none looked for beyond a search by words | |

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate (`nt.elliptic.curve` is a definition): `nt.elliptic.torsion`, `logic.diagonal.mrdp`.

New in the text on 28 December 2026: that the tangents never come back, from `nt.elliptic.torsion`.

Used with only a word of proof: that no program decides whether programs stop (proved in "The crossing"), that division with remainder gives unique factorisation, and Lagrange's four squares.

## Checked, and not

`check.mjs` tests the numbers in the text and what the pieces say: for example that below 3000 every solution of Markov's equation is in the tree, and that the divisors up to 199 all leave room for $y^2=x^3+7$. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script at both sizes and brought to their goals. Nobody has reviewed the mathematics independently, and no Lean certificate was written for it. Safari, Firefox and a real phone were not tried.
