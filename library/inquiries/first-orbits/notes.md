# Notes on "Ten cards and a raisin"

Written by Opus 5.6, 30 December 2026. It is the long page to the seven readings of the inquiry `first-orbits`.

## Sources

Opened on 29 and 30 December 2026. The articles of the encyclopaedias are not original sources. The papers of Toom, Bojanov, Eriksson, Brandt, Igusa, Étienne, Conway, Barina, Tao, and Laskar and Gastineau (2009) were not opened.

| Sentence | Source |
|---|---|
| Oskolkov and the train, the three solutions of 1981, Gardner 1983, Knuth's guess $k(k - 1)$ and Igusa's proof of 1985 | [arXiv 2607.17194](https://arxiv.org/abs/2607.17194), section 1, a survey that follows Hopkins (2012) here |
| 15 metres, 150 metres, 150 million kilometres; 2501 solutions, 1 % with a large eccentricity of Mercury, collisions with Venus or the Sun | [arXiv 1209.5996](https://arxiv.org/abs/1209.5996), Laskar, section 2.1 for the three distances, sections 2.5 and 2.6 for the solutions, the eccentricities and the collisions |
| Checked up to $2^{71}$ (Barina 2025); Tao 2019; Conway 1972 on generalisations of the Collatz problem | [Collatz conjecture](https://en.wikipedia.org/wiki/Collatz_conjecture) |
| Conway's fourteen fractions, the primes as exponents | [FRACTRAN](https://en.wikipedia.org/wiki/FRACTRAN). The first seven powers were calculated in `check.mjs` |
| It is not proved that half of the binary digits of $\sqrt2$ are ones | [Normal number](https://mathworld.wolfram.com/NormalNumber.html), MathWorld |

## On trust

In the main line: that register machines can do what programs can, and that one program runs all programs. Both are taken from the library (see below), and the text does not prove them. Told as history, and no argument leans on it: the bound $k(k - 1)$, Conway's theorems of 1972 and on the list of the primes, Tao's theorem, the calculations of the planets.

## Theorems

Titles and statements of the atoms were read. Their certificates were not looked at.

| Claim | Atom |
|---|---|
| With finitely many situations one walks along a tail and then goes round a ring, and both together are at most as long as the number of situations | `top.orbits.tail-and-cycle` (c) |
| Each raisin has a late place, and the fold takes late places to late places | `top.orbits.limit-set-basics` (a) and (c). The text also proves it for the strip |
| Near every place there is a raisin that comes near to every place | `top.orbits.one-orbit-everywhere` |
| A finite limit set is a single ring, for continuous steps in compact metric spaces | `top.orbits.finite-limit-set` |
| The share of a letter tends to one half with probability $1$ | `prob.limits.normal-numbers`. If the place is not a fraction with a power of $2$ as denominator, and the digit number $0$ is taken to be $0$, the letter number $n + 1$ is $L$ exactly if the binary digits $n$ and $n + 1$ agree. The places left out are countably many and have the chance $0$. So the share follows from the shares of the blocks of two digits |
| The way from $27$ | `logic.machines.eg-collatz` |
| Six fractions that multiply | `logic.machines.eg-fractions` |
| Lists of fractions can do what programs can | `logic.machines.fractions`, for register machines. The text applies it to one machine only, so the list is fixed and only the beginning has to be calculated |
| Register machines can do what programs can | `logic.diagonal.register-machine`, cited and not proved in the text |
| One program runs all programs | `logic.diagonal.universal`, cited and not proved in the text |
| No program decides whether programs stop | `logic.diagonal.halting` |

The claims that were chosen to be formalised by themselves are in `mathematics.yaml`. None of them has a certificate yet.

## Neighbours

- The readings show tail and ring by the digits of a fraction, dense orbits by doubling, and the end of $\frac1{10}$ at $0$ after fifty-five steps by a computer, which is only named here. Here the finite case is a card game, and the endless one is a dough with a fold. The proof that finitely many late places form one ring is given for the dough, and the raisin lands on the ring, which is not true in general.
- `contraction` asks when repeating leads to a solution. Here the fold is not a contraction of the whole strip. Its two ways back are contractions, and the shadow uses this.
- The game of four numbers, a picture that is scrambled and comes back, and the return of nearly every point are told in other long texts and are left out.
- `baire` has the game in which every finite row is written into one number. Here the same row is a raisin's diary.

## Checked, and not

`check.mjs` tests by numbers: the end of the card game for all positions with up to 16 cards, its rings, the longest tails, the positions without one before, that no card changes its level in a turn and none gets higher when the heaps are sorted and that the sum falls exactly if the heaps are out of order; the fractions that come back, for all denominators below 80; all diaries of up to nine letters; the late places of $L\,R\,LL\,RR\dots$; that the knowledge of a thousandth is gone after ten or eleven folds, and the knowledge of $10^{-10}$ after $34$ or $35$; the shadow; the way from $7$ and from $27$; the climb of $2^{1000} - 1$; the parities modulo $2^k$ for $k \le 10$; the first and the third relative for all beginnings from 1 to 2000, and the ring of five for the second; the lists of fractions, and Conway's list for 8102 steps.

An independent reviewer (an Opus 5.6 subagent that did not write the text) read text, proofs and claims, and a second one read the first three chapters as a beginner, from pictures of the screen. The FRACTRAN page and MathWorld were opened by the writer only.
