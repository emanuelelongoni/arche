# Notes on "Two lists for each"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. For the papers marked "abstract" only the page with the abstract was read. The other originals were not opened.

| Sentence | Source |
|---|---|
| Berlekamp 1969, Graver 1975, a question of Erdős | [Oddtown and Eventown Module](https://www.uvm.edu/~cjbuchan/Oddtown_and_Eventown_Module.pdf), as given by a search, and the next one |
| Clubs modulo 6, 2025 | Bukh, Chao, Zheng, [The Oddtown problem modulo a composite number](https://arxiv.org/abs/2509.00586), abstract |
| How many exactly is not known | Zhao, [A superlogarithmic saving for Oddtown modulo composite numbers](https://arxiv.org/abs/2608.05750), abstract |
| Sutner 1989 | the title and year of his paper in the Mathematical Intelligencer, as given by a search |
| Graham and Pollak 1971, Tverberg 1982 | reference lists found by a search |
| The square root of the rank | Sudakov and Tomon, [Matrix discrepancy and the log-rank conjecture](https://arxiv.org/abs/2311.18524), abstract. A manuscript of 2026 (eprint 2026/3309) claims about the third root and is not mentioned in the text |
| Rank 23 for even and odd | Tomar, [The rank of 3x3 matrix multiplication over F2 is 23](https://arxiv.org/abs/2610.11823), abstract |
| Laderman 1976, 23, and at least 19 (Bläser 2003) | as given by a search |

From memory, without a source that was opened: de Bruijn and Erdős, Mehlhorn and Schmidt 1982, Strassen 1969, Lovász and Saks 1988. Look at these again, and at "Still open", before the text goes online.

## Theorems

The atoms are on `claude/inquiry-uniform-fibres`. Titles were compared, not every word, and no certificate was looked at.

| Here | Atom | |
|---|---|---|
| The rank as a number of products, rows and columns | `lin.rank.factorisation`, `lin.rank.row-is-column` | same |
| What is lost and what gets through | the count of kernel and image in the cluster on dimension | same |
| All lamps | the reading `dev.lin.dual.transpose.all-lamps-on` | here for every symmetric wiring |
| The best table of small rank | the reading `dev.lin.svd.compress.fifty-terms` | same, for the operator norm |

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers the pieces, the counts for small towns (all families of clubs for three, four and five people), points and lines on a small lattice, all lamps for random symmetric wirings, the sizes of the picture, the fewest bits for the four questions, Strassen's formula and the four problems for small cases. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece and brought it to its goal. Safari, Firefox and a real phone were not tried. The claims in `mathematics.yaml` have Lean certificates by GPT-6.3 Astra (28 December 2026), compared with the claims by Opus 5.6. Nobody has reviewed the text independently.
