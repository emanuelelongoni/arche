# Notes on "Through a keyhole"

Written by Opus 5.6, 30 December 2026.

## Sources

Looked up on 29 and 30 December 2026. "Search" means that only the summary of a search result was read, not the source itself.

| Sentence | Source |
|---|---|
| Harold Black's recipe for two stars | [Triad method](https://en.wikipedia.org/wiki/Triad_method), which gives 1964 |
| Marsha Falco, the game Set, 1974, dogs with epilepsy | [Set (card game)](https://en.wikipedia.org/wiki/Set_(card_game)); the dogs: search |
| Jordan 1872; Tits and Hall for infinitely many things | K. Tent, [Infinite sharply multiply transitive groups](https://arxiv.org/abs/1603.02112), introduction |
| Mathieu, twelve things, 95040 movements | [Mathieu group](https://en.wikipedia.org/wiki/Mathieu_group), which gives 1861 for the group on twelve things |
| Zassenhaus 1936; Rips, Segev and Tent 2014 | [arXiv 1406.0382](https://arxiv.org/abs/1406.0382); search |
| Erdős 1948, the sum of all $1/(2^n - 1)$ is irrational | [Erdős–Borwein constant](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Borwein_constant); search |
| Prony 1795 | [Prony's method](https://en.wikipedia.org/wiki/Prony%27s_method). That it was about vapours: search, from the title of his essay |
| Paeth 1986, three slides | [Graphics Interface 1986](https://graphicsinterface.org/?p=2130); search. A paper by Tanaka and others of the same year has the same idea |
| Vogt and Fricke | W. Goldman, [An exposition of results of Fricke](https://arxiv.org/abs/math/0402103), introduction |
| Eleven and thirty-two numbers (characteristic zero) | [arXiv 0708.3583](https://arxiv.org/abs/0708.3583), introduction, for eleven; search for thirty-two |
| Higman 1960, Pak and Soffer | [arXiv 1507.00411](https://arxiv.org/abs/1507.00411), abstract. The authors write "probably fails for n at least 59" |
| Skolem and Noether; pairs of matrices are called wild | common knowledge, no source opened |

**Look again before this goes online:** the two paragraphs under "Still open".

## On trust

Nothing in the main line. Reported without proof: Jordan's list and the theorem for infinitely many things, the numbers eleven and thirty-two, what "wild" means, and everything under "Still open". The theorem of Cayley and Hamilton is used for $n$ rows with a link to its entry, and is proved in the text for two rows.

## Theorems

These atoms say something near to a claim of the text.

| Claim | Atom |
|---|---|
| Between two bases there is exactly one matrix | `grp.linear.ordered-bases-are-a-torsor` |
| The number of invertible matrices | `grp.linear.order-of-gl` |
| Fractions, three places to three places | `grp.linear.pgl2-sharply-three-transitive` |
| Frames of lines | `grp.linear.projective-frames` |
| Slides make every matrix of determinant one | `grp.linear.transvections-generate` |
| A number that respects products sees only the determinant; the witness over the field with two elements | `grp.invertible.abelian-image` |
| Cayley and Hamilton | `lin.charpoly.cayley-hamilton` |
| The groups on eleven and twelve things | `grp.small-simple.mathieu` |

Everything else that the text states and proves is in `mathematics.yaml`, without a certificate.

## Neighbours

"The same move" (`canonical`) finds the normal form of one matrix with two rows. Here that result is only recalled, and the new part begins with two matrices at once. "What gets through" (`homs`) has a machine with faults, and "More moves than things" counts orbits; neither asks how much must be seen. "A game with 81 cards" in `polynomial-choices` is about cards without a set. The five readings of `gl` prove the count, the slides, the frames of lines, the normal form and the commuting matrices; the text links to each and does not repeat its proofs.

## Checked, and not

`check.mjs` tests by numbers: that the slider of the stars reaches the right turn from every star and passes it once; that every renaming of the 27 cards respects sets and grows 1, 3, 9, 27; the mean delay and the chances of random arrows by 6000 trials; the 60 rearrangements of the five lines by all matrices over the field with four elements, and that the last two lines follow from three; that rules which fit four numbers agree for ever; the squares of the Fibonacci numbers; the three slides exactly and on squares; the trace of random words from the five numbers, the formula for $\det(AB - BA)$, and the equation for three matrices.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script brought every piece to its goal at both widths. No Lean, and no review by Astra yet.
