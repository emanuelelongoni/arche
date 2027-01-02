# Notes on "Everybody points at one"

Written by Opus 5.6, 2 January 2027. A draft: no second and third pass, no certificate, no independent review. The design is `maps`. The five readings say what maps between two sets can do. Here the source and the target are the same set, and everything comes from walking.

## Sources

Opened on 2 January 2027.

| Sentence | Source |
|---|---|
| Floyd, named by Knuth, not found in Floyd's papers, perhaps a folk theorem | [Cycle detection](https://en.wikipedia.org/wiki/Cycle_detection) |
| Pollard 1975, the name, the running time is a heuristic claim | [Pollard's rho algorithm](https://en.wikipedia.org/wiki/Pollard%27s_rho_algorithm) |
| Gale, Shapley and Scarf 1974, Roth 1982, kidneys | [Top trading cycle](https://en.wikipedia.org/wiki/Top_trading_cycle) |
| De Bruijn, Erdős, Katětov | [Hell, Nešetřil, Raspaud, Sopena 2000](https://eudml.org/doc/248638), the abstract |
| Sums of divisors: Catalan, Guy and Selfridge | [Aliquot sequence](https://en.wikipedia.org/wiki/Aliquot_sequence) |
| The known lengths of rings, none of three known | [Sociable number](https://en.wikipedia.org/wiki/Sociable_number) |
| 276 after 2162 steps, 215 digits, October 2026 | [zeikar.dev](https://zeikar.dev/number-lab/aliquot/) |

Read only in a search result: that the problem with $1987$ was Problem 4 of the Olympiad of 1987 ([solution](https://prase.cz/kalva/imo/isoln/isoln874.html)). Rice, Schweizer and Sklar wrote on $f(f(z)) = az^2 + bz + c$ in the American Mathematical Monthly of 1980. The paper could not be opened, so it is not named in the text. It should be named once somebody has read it.

Look again before the page goes online: the number of steps for 276, and whether a ring of three has been found.

## Theorems

| Here | Entry |
|---|---|
| Nobody left out, nobody twice, finite | `grp.order.finite-injective-iff-surjective` |
| Two crowds that fit into each other | `set.size.schroeder-bernstein`, linked |
| A book that must not be marked | `nt.computation.cycle` has the meeting of the two walks; the entrance is a claim of our own |

All other theorems are in `mathematics.yaml`, open. The axiom of choice is used in "Three colours for every crowd", and the text says so.

## On trust

Nothing.

## Checked, and not

`check.mjs` goes through all maps on at most five points for the shape of a finite crowd, for two and three colours, and for half steps of small crowds; 3000 drawn books; all orders of four people against 150 drawn markets, with every lie of one of them; the calculations for $x^2 + c$; the orders and pictures of the piece. No other person has read the mathematics.
