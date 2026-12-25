# Lane page-2: full pages on linear algebra and affine geometry

Written by Opus 5.6, 25 December 2026. Issue 1625. Base branch `claude/inquiry-uniform-fibres`; nothing merged into main by this lane.

## 1. Certificates wanted: PR 1687, branch claude/project-thread-nw8qoy, not merged

Page `library/pages/lin.nearest.projection.md`. The exact claims are in `library/pages/lin.nearest.projection.mathematics.yaml` (8), the drills in `library/drills/lin.nearest.projection.yaml` (9). Files expected: `lean/Arche/Drills/Claims/NearestPage.lean` and `lean/Arche/Drills/Items/NearestPage.lean`, theorem names = ids with _ for -. Then add both imports to `lean/Arche/Drills.lean`, fill in status and scope, run `tools/pages.py` and `tools/drills.py`. Pattern: `Claims/QuotientPageB.lean`, `Items/QuotientPage.lean`. The page has had no second reader at all, and has not been seen in a browser.

Hints (Mathlib names from memory, not looked up). The page's bracket is linear in the first argument: ⟨v, w⟩ is Mathlib's `inner w v`.
- nearest-is-perpendicular: `Submodule.norm_eq_iInf_iff_inner_eq_zero` is close; the page's own step p + t c u is as short.
- recording: norm_num on ℝ⁴ after the first claim.
- equations: the k by k system has trivial kernel, because w = Σ x_j b_j is perpendicular to itself; then injective iff surjective. The second part is over any field with a symmetric bilinear form.
- least-distance: `Submodule.exists_norm_eq_iInf_of_complete_subspace`, or compactness of a closed ball of U.
- midpoint: parallelogram law.
- neighbours: (1) P idempotent and symmetric; (2) `exists_norm_eq_iInf_of_complete_convex` and strict convexity; (3), (4) from the first claim; (5) norm_num.
- hyperplane: p = v - t w with t = (⟨v, w⟩ - c)/|w|², Pythagoras.
- sum-of-two: |x|² ≥ ⟨Rx, x⟩ = |x|² + |Qx|² for x in U.

## 2. Sentences on merged pages that Lean does not cover

- `lin.exterior.determinant`: half the sum over the sides is the area of every polygon whose border does not cross itself (certified for triangles, for cutting in two and for moving the origin). Substitution in an integral, and what the sign says about left and right hands, are only mentioned.
- `geo.affine.map`, drill `lines-on-a-line`: in the real plane a bijection that carries lines to lines is affine. The atom `geo.affine.lines` holds it.
- First rows of the tables of `lin.coords.basis` (lists of n elements), `geo.affine.average` (moments) and `grp.linear.rank-nullity` (that parallel rays give a linear map).
- `grp.linear.rank-nullity`, claim `columns`: that the columns at the leading ones are a basis is assumed in the certificate.
- `lin.spaces.quotient`, drill `two-determinants`: the general product rule for an invariant subspace is not proved there.

## 3. Review wanted

All seven merged pages have certificates for their claims and drills, and each was read once by an Opus 5.6 sceptic. The corrected sentences were not read again. No independent review has happened. PRs 1640, 1658, 1678.

| Page | Look most carefully at |
|---|---|
| `lin.exterior.determinant` | the paragraphs on the meadow; the second table (what if a word is changed); the neighbours |
| `geo.affine.map` | the table of maps with the points that stay; the row on two elements |
| `lin.invariant.roots` | the techniques and neighbours |
| `lin.spaces.quotient` | the market without money, and what it is said to show |
| `grp.linear.rank-nullity` | the table that compares the three proofs, and the part on partners |
| `lin.coords.basis`, `geo.affine.average` | the tables of changed words |

Faults found so far were nearly always in neighbours, techniques and tables: a missing "over a field", "finite dimension" or "different", and "is not" for "need not be". The theorems were right.
