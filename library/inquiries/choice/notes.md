# Notes on "The left sock"

Written by Opus 5.6, 27 December 2026. The design calls it "The price of choosing". `measure` already uses the word "price" for the outer length, so the title is another one. Not told again here: the set without a length and the doubled ball (`measure`), the hats in a line (a reading, linked), the diagonal (`one-argument`).

## Sources

Opened on 27 December 2026. Mostly surveys and encyclopedias. Of the older originals only Zuckerman's paper was opened.

| Sentence | Source |
|---|---|
| Russell's shoes and socks, Zermelo 1904, Gödel, Cohen 1963 | [Axiom of choice](https://en.wikipedia.org/wiki/Axiom_of_choice), [Stanford Encyclopedia](https://plato.stanford.edu/entries/axiom-choice/) |
| Tarski, from pairs to fours; not from pairs to triples | [Slides of Blass](https://topos.institute/events/topos-colloquium/slides/2021-10-14.pdf), [Zuckerman 1969](https://msp.org/pjm/1969/28-1/pjm-v28-n1-p22-p.pdf) |
| The lamp, and that one cannot prove without the axiom that there is one | [Parity function](https://en.wikipedia.org/wiki/Parity_function) |
| The game without a plan | [Notes on the game](https://greenmeeple.github.io/notes/AGV/agv11-6), [Determinacy](https://en.wikipedia.org/wiki/Determinacy) |
| Dependent choice, Bernays 1942 | [Axiom of dependent choice](https://en.wikipedia.org/wiki/Axiom_of_dependent_choice) |
| Hardin and Taylor 2008 | Introduction of [a paper on such forecasts](https://arxiv.org/abs/2208.09722). That the errors can be listed is proved in the text |
| Zorn 1935, Kuratowski 1922 | [Zorn's lemma](https://en.wikipedia.org/wiki/Zorn%27s_lemma) |
| Trees in nets | [Spanning tree](https://en.wikipedia.org/wiki/Spanning_tree) |
| Blass 1984, bases | [Axiom of choice](https://en.wikipedia.org/wiki/Axiom_of_choice) |
| Tarski 1924, Fréchet, Lebesgue | [Tarski's theorem about choice](https://en.wikipedia.org/wiki/Tarski%27s_theorem_about_choice) |
| Bernstein 1901, Lindenbaum and Tarski 1926, Sierpiński, Tarski 1949 | [Doyle and Conway, Division by three](https://arxiv.org/abs/math/0605779), sections 3 and 5 |
| Still open | [Blass and Kulshreshtha](https://arxiv.org/abs/2310.09643), version of August 2026. A claimed answer, [2601.01855](https://arxiv.org/abs/2601.01855), was withdrawn by its author |
| The partition principle does not give the axiom, announced in September 2026 | [Preprint](https://github.com/openai/math/blob/main/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026/partition-principle-without-choice.pdf) (abstract), [scope of the formal version](https://github.com/openai/math/blob/main/lean/docs/244.md), [an independent run](https://github.com/mathcommunity/oai-math-revised/blob/main/checks/comparator-2026-10-26/logs/PartitionConsistency.log), read on 28 December 2026. Checked by us too: `library/evidence/outside-lean/PartitionConsistency.lean`. **This will date** |

## Theorems

These have an atom in the library. Each has still to be compared with the sentence here.

| Here | Atom |
|---|---|
| Four from two | `set.choice.pairs-to-four` |
| The fair rule, for which numbers | `set.choice.fair-rule` |
| The lamp | `x.set.choice.infinite-switch` |
| No plan | `comb.games.false-determined`, by another proof |
| Walks of every length and no endless one | `set.choice.false-long-walks`, `set.choice.dependent` |
| The end of the climb, two parts with one name | `set.choice.climb`, `set.choice.two-sets` |
| Zermelo's theorem | `set.choice.what-is-left`, `set.choice.well-ordered-reals` |
| Hardin and Taylor, a little of the future | `set.choice.prediction`, `set.choice.prediction-sharp`, `x.set.choice.forecast` |
| Trees and choices | `set.choice.spanning-tree` |
| One of six, two colours, a list inside | `x.set.choice.six`, `x.set.choice.two-colours`, `set.choice.list-inside` |

Without an atom, as far as a search shows: the game by playing on two boards, dividing by two without choosing, one of eight and none of five, Zorn's lemma by a climb that goes upwards, the tree in a listed net.

## On trust

Still without a proof in the text or in the library:

1. Choice from pairs does not give choice from triples.
2. Without the axiom one cannot prove that there is a lamp for endless switches.
3. Gödel and Cohen: the axiom can neither be refuted nor be proved. Half of it is `logic.sets.constructible-zf`, whose proof has no certificate yet.

Told as news or knowledge from outside, without the mark: The partition principle and the endless descent of sizes.

Reported as history and not proved: Blass on bases, Tarski on pairs of elements, that sets can be divided by three.

## Checked, and not

`check.mjs` goes through all 64 decisions between four things, all 6561 ways to give names, every ring of up to ten people, all rows of twelve arrows from both sides, all 16384 ways to close lines in the drawn railway, and samples elsewhere. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script and by eye. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
