# Notes on "The crossing"

Written by Opus 5.6, 27 December 2026.

## Sources

Opened on 27 December 2026. Mostly surveys and encyclopedias. Of the originals only the papers on arXiv were opened, some of them only as abstracts.

| Sentence | Source |
|---|---|
| Cantor 1891, the letters m and w | [Cantor's diagonal argument](https://en.wikipedia.org/wiki/Cantor%27s_diagonal_argument) |
| Cantor 1874, algebraic numbers, Liouville before him | [Cantor's first article](https://en.wikipedia.org/wiki/Cantor%27s_first_set_theory_article) |
| Russell about 1901, the letter to Frege of June 1902 | [Stanford Encyclopedia](https://plato.stanford.edu/entries/russell-paradox/) |
| Turing 1936, the diagonal that is stuck at its own number | [Stanford Encyclopedia](https://plato.stanford.edu/entries/turing-machine/) |
| Machines with one to four states, 745 states, Antihydra | [Busy beaver](https://en.wikipedia.org/wiki/Busy_beaver), [tables of the machines](https://wiki.bbchallenge.org/wiki/Champions), [Antihydra](https://wiki.bbchallenge.org/wiki/Antihydra) |
| Five states, 47176870 steps | [The bbchallenge collaboration](https://arxiv.org/abs/2509.12337) |
| Kleene 1938 | [Kleene's recursion theorem](https://en.wikipedia.org/wiki/Kleene%27s_recursion_theorem) |
| von Neumann, a description used in two ways | [Universal constructor](https://en.wikipedia.org/wiki/Von_Neumann_universal_constructor) |
| Smullyan's printer | [Dominus](https://blog.plover.com/math/Gdl-Smullyan.html) |
| Gödel 1931, Rosser 1936, Matiyasevich 1970, Tarski's complete theory | [Stanford Encyclopedia](https://plato.stanford.edu/entries/goedel-incompleteness/) |
| Henkin 1952, Löb three years later, the three laws | [Stanford Encyclopedia](https://plato.stanford.edu/entries/logic-provability/) |
| Players that read each other, 2014 | [Barasz, Christiano and others](https://arxiv.org/abs/1401.5577), Theorem 3.1. "Lenient" is ours |
| No space names all maps to the bar | [McCallum](https://arxiv.org/abs/2005.01563). Abstract and introduction were read, not the proof |
| Hypergame, Zwicker | [Hypergame](https://en.wikipedia.org/wiki/Hypergame) |
| Berry and Chaitin | [Berry paradox](https://en.wikipedia.org/wiki/Berry_paradox) |

## Theorems

These have an atom in the library. Each has still to be compared with the sentence here.

| Here | Atom |
|---|---|
| The crossing | `cat.transpose.diagonal-scheme` |
| No set contains all sets | `cat.size.russell` |
| One program runs all, a number can be built in | `logic.diagonal.universal` |
| The halting problem, the gaps | `logic.diagonal.halting`, `logic.diagonal.inseparable` |
| The bound for waiting | `logic.diagonal.busy-beaver`. The atom bounds values, the text bounds steps |
| Own number, neighbours, Rice | `logic.diagonal.recursion-theorem`, `logic.self.neighbours`, `logic.diagonal.rice` |
| The blind spot | `logic.self.blind-spot`. Here it is stated for a program that prints sentences |
| Gödel, and one question left open | `logic.diagonal.incompleteness`, `logic.self.undecided`, `logic.self.case-by-case`. See below |
| Sentences about themselves, no word for truth | `logic.diagonal.fixed-point`, `logic.diagonal.tarski`, `logic.self.no-truth-predicate` |
| Löb, Gödel's second theorem | `logic.modal.loeb`, `logic.diagonal.second-incompleteness` |
| Rows without a short description | `logic.diagonal.complexity`, `logic.self.no-proof-of-complexity` |

The text does not ask that a theory contain arithmetic. It asks that the theory prove of each finished run how it ended, and that it did not end otherwise. Rosser's theorem is then proved with the program that would fill the gaps with 0 and 1, not with Rosser's sentence.

Without an atom, as far as a search shows: a number that solves no equation, by the diagonal, the set of safe elements, the players Fair and Lenient, the players that nobody beats, the dial and the bar.

## On trust

Nothing.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `logic.diagonal.mrdp`, `logic.diagonal.second-incompleteness`, `logic.real.elimination`.

Told as history, with the source in the text, and no argument leans on it: McCallum 2020; Riebel 2023, the machine with 745 states ([Busy beaver](https://en.wikipedia.org/wiki/Busy_beaver)).

On Tarski the text says what `logic.real.elimination` proves. It no longer speaks of his axioms.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. The machines with two to five states were run to their last step. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script. No sentence has been compared with a certificate, and nobody has reviewed the mathematics independently. Safari, Firefox and a real phone were not tried.
