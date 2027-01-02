# Notes on "One is left over"

Written by Opus 5.6, 27 December 2026.

## Sources

Looked up on 27 December 2026. The originals were not opened.

| Sentence | Source |
|---|---|
| Fermat's letter to Mersenne (1640), Euler's proof (letters of 1747 and 1749) | [Euler, Goldbach and "Fermat's Theorem"](https://arxiv.org/abs/1310.6605) |
| Zagier 1990 after Heath-Brown, Spivak's windmills | [Chan](https://arxiv.org/abs/2112.02556), [Dubach and Mühlböck](https://arxiv.org/abs/2103.11389) |
| Sperner 1928, his aim, and the later use | [The lemmas of Alexander and Sperner](https://arxiv.org/abs/1909.00940) |
| Smith's theorem, Thomason 1978, long walks | [Zhong, on Thomason's algorithm](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2D6025D2237FD5C298CA04F961B3D09C/S0004972718000242a.pdf/the-complexity-of-thomasons-algorithm-for-finding-a-second-hamiltonian-cycle.pdf) |
| McKay 1959 | [nLab](https://ncatlab.org/nlab/show/Cauchy+group+theorem) |
| Wielandt 1959 | [Kayll, CMS Notes](https://notes.math.ca/en/?p=15905) |
| 49,487,367,289 groups of order 1024 | [Burrell](https://www.tandfonline.com/doi/full/10.1080/00927872.2021.2006680) |
| Erdős 1947, by counting | [Alon's notes](https://www.tau.ac.il/~nogaa/PDFS/notices.pdf) |
| The classes of problems "find another end", undirected and directed, 1994 | [PPA](https://en.wikipedia.org/wiki/PPA_(complexity)), [PPAD](https://en.wikipedia.org/wiki/PPAD_(complexity)), after [Papadimitriou 1994](https://doi.org/10.1016/S0022-0000(05)80063-7) |

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`, each with a certificate. Their statements were read. No certificate was compared.

| Here | Atom | |
|---|---|---|
| When $-1$ is a square | `nt.reciprocity.minus-one` | same |
| Two squares | `nt.q-series.two-squares` | follows from the number of ways that is given there; the proof by windmills is not in it |
| Sperner's lemma | `top.simplicial.sperner` | the atom has repeated subdivision at the centres, in all dimensions; ours has any division of a triangle |
| Brouwer's theorem | `top.loops.brouwer`, `top.simplicial.brouwer` | the second contains the triangle |
| Fermat's congruence | `grp.actions.fermat-congruence-by-rotating-words` | here only for whole numbers that are not negative |
| Cauchy's theorem | `grp.actions.cauchy`, `grp.actions.solutions-of-x-to-the-p` | the first says that there is such an element, the second that their number is divisible by $p$, and that the number of subgroups with $p$ elements leaves $1$ |
| Lots and stabilisers | `grp.actions.orbit-stabiliser-finite-count` | same |
| The law of $p$, the law of prime powers | `grp.actions.p-group-fixed-point-count-congruence` | the second is the same, the first is its case of a group with $p$ elements or one |
| Sylow's theorem, the first part | `grp.sylow.existence` | same |
| The centre, and groups with $p^2$ elements | `grp.pgroups.centre-nontrivial`, `grp.pgroups.order-p-squared` | same |
| Where the centre is met | `grp.pgroups.normal-meets-centre` | same |
| Wilson's congruence | `grp.foundations.wilson-theorem` | same |
| Chevalley and Warning | `nt.modular.warning-count` | the atom has several polynomials over any finite field |

Without an atom, as far as a search shows: the law of pairs, the windmills with their walk and the case of numbers that are not prime, Smith's theorem.

## On trust

Still without a proof in the text or in the library:

1. The corridor in Smith's theorem can be extremely long.

Proved in the library and linked, statement compared with the sentence on 28 December 2026, each proof with a certificate: `nt.whole.gaussian-table`.

Told as history, with the source in the text, and no argument leans on it: Papadimitriou 1994, and that the search for a point that nearly stays belongs to his smaller class.

## Checked, and not

`check.mjs` tests by numbers what the pieces and many sentences say. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and the pieces were used by a script. No sentence has been compared with a certificate, and the corrected text waits for its second independent reading. GPT-6.3 Astra reviewed the mathematics at 636960948 (round 1), and its fourteen findings were worked in. Safari, Firefox and a real phone were not tried.
