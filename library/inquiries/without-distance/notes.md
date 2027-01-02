# Notes on "The gap in the wall"

Written by Opus 5.6, 2 January 2027.

## Sources

Opened on 1 and 2 January 2027, unless it says otherwise.

| Sentence | Source |
|---|---|
| Finite spaces for figures made of triangles, 1966 | McCord, [Singular homology groups and homotopy groups of finite topological spaces](https://doi.org/10.1215/S0012-7094-66-03352-7). Title checked, paper not read |
| One core, 1966 | Stong, Finite topological spaces, Transactions of the AMS 123. Not opened. The proof in the text is complete |
| Cells in the book of Alexandrov and Hopf, 1935 | [Digital topology](https://en.wikipedia.org/wiki/Digital_topology) |
| Khalimsky's strip, 1970s | Melin, Digital Geometry and Khalimsky Spaces (2008), abstract |
| Guard and thief, Quilliot 1978, Nowakowski and Winkler 1983 | [Cop-win graph](https://en.wikipedia.org/wiki/Cop-win_graph) |
| Shapes of RNA and what lies around them, 2001 | Stadler, Stadler, Wagner, Fontana, [The topology of the possible](https://doi.org/10.1006/jtbi.2001.2423), abstract. The authors speak of a pre-topology |
| With distances one may cancel | Ishiki, [Cancellation and uniqueness of finite roots for products of compact metric spaces](https://arxiv.org/abs/2612.05613), 3 December 2026, abstract and contents. **Not reviewed yet, this will date** |
| The number for 19 points, June 2026 | Ayala, [arXiv 2606.31526](https://arxiv.org/abs/2606.31526), abstract. The smaller numbers: [A000798](https://oeis.org/A000798) |
| Meyniel's conjecture and the bound with the exponent 3/4 | Erde, [A proof of the weak Meyniel conjecture](https://arxiv.org/abs/2611.36721), 26 November 2026, abstract. **Not reviewed yet, this will date** |

The two figures with one shadow are a well known example. We did not find who gave it first. Fox answered a question of Ulam on products in 1947 (Fundamenta Mathematicae 34); his paper was not read, so the text does not name it.

## Theorems

| Claim | Atom |
|---|---|
| Two paths across a rectangle meet | `top.second-proofs.crossing` |
| One colour wins on a board with six neighbours | `top.second-proofs.hex`, `top.second-proofs.hex-one-winner`; near to "The wall or the way", but not the same |
| Finite spaces are preorders | `top.nearness.preorders` |

Everything else that the text claims is in mathematics.yaml. The program check.mjs has tried all spaces with up to four points, and the game on all graphs with up to five.

## Conventions

$x \le y$ means that $x$ lies on the rim of $y$, so that each open set that contains $x$ contains $y$. This is the relation of `top.nearness.preorders`. "Idle" is "beat point" in the literature, "cornered" is "dominated" or "corner". Motions of a finite space are told as chains of leaps. That each continuous motion of a finite space comes down to such a chain is true, but the text does not use it.

## Neighbours

The reading `dev.top.nearness.axioms.all-around` has the strip of pixels and the rule that fails, `dev.top.nearness.preorders.arrows-between-points` the 29 topologies. The letters of the alphabet are an assignment.

## Readings

An Opus 5.6 subagent that had not written the text read it once with doubt, and read the corrected passages again, on 2 January 2027. Its findings are worked in. No independent review has happened yet, and no claim in `mathematics.yaml` has a certificate.
