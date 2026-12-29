# Notes on "Four pins"

Written by Opus 5.6, 28 December 2026.

## Sources

Looked up on 28 December 2026. "Search" means that the sentence was read in the extract of a search, and the original was not opened.

| Sentence | Source |
|---|---|
| De Casteljau 1959 at Citroën, Bézier at Renault, letters made of cubic curves | [Bézier curve](https://en.wikipedia.org/wiki/B%C3%A9zier_curve), Wikipedia |
| Dehn 1903 | the introductions of [arXiv 1604.00316](https://arxiv.org/abs/1604.00316) and [2308.15317](https://arxiv.org/abs/2308.15317), search |
| Ramps and powers as sums of periodic functions | known since Mortola and Peirone 1999, search; see also [arXiv 1602.07555](https://arxiv.org/abs/1602.07555). The proofs here are our own words |
| ML-KEM, 2024, rests on a problem about grids | [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final), as told by Wikipedia |
| Chen, April 2024, two readers, the claim withdrawn | [eprint 2024/555](https://eprint.iacr.org/2024/555), search: an error in step 9, found by Hongxun Wu and, independently, Thomas Vidick |
| Rota's conjecture for a prime, December 2026 | Ercan, [arXiv 2612.11136](https://arxiv.org/abs/2612.11136), abstract, a preprint. A second one, 2612.11180, is not mentioned |

From memory, without a source that was opened: Rota 1989, and that his conjecture is known over the real numbers if $n \pm 1$ is an odd prime (Drisko, Glynn); Lagrange and Gauss on short arrows; Thue and Fejes Tóth on coins. Look at these again, and at "Still open", before the text goes online.

## Theorems

| Here | Atom | |
|---|---|---|
| Every space has a basis | `lin.coords.between` | linked |
| More combinations than functions | `lin.exchange.steinitz` | linked |
| Free on a basis | the reading `dev.lin.bases.maps.any-values` | same |

`mathematics.yaml` lists what no atom was found to hold.

## Checked, and not

`check.mjs` tests by numbers the pieces, the pins and their halves, the triangle, the regions up to eight points, the squares and their mad areas, the grid, the shortening against all arrows with small coordinates, and the problems in small cases. This proves none of the general statements.

All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and a script used every piece. Safari, Firefox and a real phone were not tried. Nothing here has a certificate yet, and nobody has reviewed the text independently.
