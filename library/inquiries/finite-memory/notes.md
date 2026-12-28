# Notes on "A small sheet of paper"

Written by Opus 5.6, 27 December 2026. The design is `finite-memory.yaml` on the base branch. The order is another one here, and chapter 4 (statements about sums) is not in the design. Left out of the design: patterns with a star (Kleene), grammars and the pumping of trees. The coins are 3 and 7, because a reading on linear equations already uses 3 and 5.

## Sources

Opened on 27 December 2026. Mostly encyclopedias. Of the papers only the abstracts on arXiv were opened.

| Sentence | Source |
|---|---|
| Myhill and Nerode, Chicago, 1957 | [Myhill–Nerode theorem](https://en.wikipedia.org/wiki/Myhill%E2%80%93Nerode_theorem) |
| Rabin and Scott 1959: luck | [Nondeterministic finite automaton](https://en.wikipedia.org/wiki/Nondeterministic_finite_automaton) |
| Rabin and Scott 1959: walking back, the circle | [Two-way finite automaton](https://en.wikipedia.org/wiki/Two-way_finite_automaton), [Pumping lemma](https://en.wikipedia.org/wiki/Pumping_lemma_for_regular_languages) |
| Brzozowski 1963, Moore 1956 | [DFA minimization](https://en.wikipedia.org/wiki/DFA_minimization) |
| Presburger 1929, the lower bound of Fischer and Rabin 1974, Church on products | [Presburger arithmetic](https://en.wikipedia.org/wiki/Presburger_arithmetic) |
| Higman 1952, Nash-Williams 1963 | [Higman's lemma](https://en.wikipedia.org/wiki/Higman%27s_lemma) |
| The 26 primes | [Minimal prime](https://en.wikipedia.org/wiki/Minimal_prime_(recreational_mathematics)), after Shallit. `check.mjs` tests the list for all primes below a million |
| No odd perfect number is known, and none is excluded | [Perfect number](https://en.wikipedia.org/wiki/Perfect_number) |
| Telling two words apart: logarithm, cube root | [Separating words problem](https://en.wikipedia.org/wiki/Separating_words_problem), [Chase](https://arxiv.org/abs/2007.12097) |
| The fourth root | [Bathie, 8 December 2026](https://arxiv.org/abs/2612.13417), a preprint, only the abstract read |
| Černý | [Synchronizing word](https://en.wikipedia.org/wiki/Synchronizing_word), [Volkov's list of results](https://arxiv.org/abs/2508.15655), version of 13 January 2026 |

Search only, and so without a name in the text: Anisimov for the law "Back at the beginning", Haines 1969 for "What remains when letters may be left out". Both should be credited once a source has been opened. A search on 27 December found no accepted proof of Černý's conjecture; a preprint of July 2026 proves it for one more kind of machine. "Still open" should be looked at again before the page goes online.

## Theorems

These have an atom in the library. Each has still to be compared with the sentence here.

| Here | Atom |
|---|---|
| A machine, side by side, backwards | `logic.automata.automaton`, `logic.automata.closure` |
| Remainder on division by 3, six notes and three | `logic.finite.eg-divisible-by-three`, `logic.finite.eg-six-states`, `x.logic.automata.divisible` |
| The smallest machine | `logic.automata.myhill-nerode` |
| Luck is not needed, and the exchange | `logic.automata.determinise`, `logic.automata.false-same-size`, `logic.finite.false-exchange` |
| Twice round | `logic.automata.double-reversal` |
| Finitely many tables | `logic.automata.monoid`, `logic.finite.syntactic`, `logic.finite.eg-six-permutations`, `logic.finite.false-interchange` |
| Walking back | `logic.automata.two-way` |
| The circle, its silence, the primes | `logic.automata.pumping`, `logic.automata.false-pumping`, `logic.finite.primes`. The silent set may be another one there |
| Back at the beginning | `logic.finite.word-problem`, there for groups |
| When the tester may go home | `logic.finite.tell-apart` |
| No infinite bad sequence, leaving out | `logic.automata.higman`, `logic.automata.subwords` |
| The four problems | `x.logic.finite.brackets`, `x.logic.finite.which-regular`, `x.logic.automata.halves`, `logic.automata.counting`, `logic.automata.false-counting` |

Without an atom, as far as a search shows: the sum read column by column, the coins, "Sums can be decided", the word that brings all notes together and its length, the table of 26 primes.

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `logic.diagonal.mrdp`.

Reported and not proved: that every method for sums is slow in the worst case, that the list of primes is complete, and the two open questions. The rule for the numbers of accepted words is proved for one machine and stated for all.

## Checked, and not

`check.mjs` compares the machines for remainders with division, counts futures by words and compares them with the smallest machine, compares lucky and honest machines and "twice round" on 200 drawn machines, tests the coins up to 5000 and by the argument of the text, strikes out rows with and without the new list of yes, compares tables with exchanging, tests walking back, circles, the p-fold circle for small primes, the bound for testing, the list of primes and the four problems. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used by a script and brought to its goal. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
