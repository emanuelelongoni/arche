# Notes on "No slope"

Written by Opus 5.6 in the night from 29 to 30 December 2026.

The question of the design is "What does a field know that its embeddings do not see?" The page asks what lies behind it: what a derivative that is $0$ means. The question of the design is answered in the chapters "Slopes without drawing" and "A sharper eye".

## Sources

Opened on 29 December 2026. The original papers of Stothers, Mason, Katz and Lucas were not opened.

| Sentence | Source |
|---|---|
| Stothers 1981, Mason's book of 1984 | [Mason–Stothers theorem](https://en.wikipedia.org/wiki/Mason%E2%80%93Stothers_theorem) |
| The abc conjecture of 1985; proofs published in December 2026, one of them checked by computer | [abc conjecture](https://en.wikipedia.org/wiki/Abc_conjecture) and Sutherland's [verification page](https://math.mit.edu/~drew/abc/). Look again before release |
| Lucas 1878 | [Lucas's theorem](https://en.wikipedia.org/wiki/Lucas%27s_theorem) |
| Grothendieck 1969; Katz 1972; a proof of all cases announced on 29 December 2026 | [Grothendieck–Katz p-curvature conjecture](https://en.wikipedia.org/wiki/Grothendieck%E2%80%93Katz_p-curvature_conjecture). The article says that somebody without a name posted a proof with a Lean formalization, and that Andrew Sutherland verified this. The posting was not opened, and no other source was found. Look again before release |

The proof of the law on three polynomials is Snyder's, with derivatives allowed to vanish. The test for $y' = ay$ is the simplest case of the $p$-curvature. The proof here shows $\nabla^p = \psi$ from the product rule and then uses only that a nilpotent map has a kernel. That an equation $y' = ay$ with an algebraic solution other than $0$ has a solution other than $0$ in $\mathbb{F}_p(x)$ for nearly every prime $p$ is the easy direction of the question of Grothendieck, proved here with the product of all conjugates. To get from the function $y$ to an irreducible polynomial the proof makes the interval smaller and uses only continuity, no power series. The way back for one equation uses `x.nt.dedekind-zeta.roots` (b); it was written for this text after a reviewer asked for it.

## On trust

Nothing in the main line. Reported without proof: the staircase of Cantor (linked), one element for every finite separable extension (linked), polynomials without a root modulo infinitely many primes (linked and proved there, used in the task `wayhome`), which primes are sums of two squares (linked), the history of the abc conjecture and of the question of Grothendieck.

## Theorems

These atoms say something near to a claim of the text. Whether a certificate exists was not looked at for each.

| Claim | Atom |
|---|---|
| Three polynomials with the sum zero | `ring.roots.mason-stothers` (characteristic $0$; `ring.roots.false-mason` says that it fails in general) |
| Fermat's equation for polynomials | `ring.roots.fermat` (characteristic $0$) |
| Cubes and squares | `x.ring.roots.cubes-and-squares` |
| Two floors | `fld.layers.two-layers` |
| All roots equally often | `fld.layers.equal-multiplicity` |
| Derivations of a field without jumps | `fld.inseparable.derivations` |

## Neighbours

The readings of the inquiry have the two floors, the steps of length zero, the number of generators and the spaces of derivations. The page links to them and proves only what its story needs: the multiple roots of irreducible polynomials, the step $\varepsilon$ with the square $0$, and two $p$th roots that no single element generates (also in "Three digits", `dev.fld.galois.primitive.three-digits`). "Rings of beads" (`dev.grp.actions.lucas-congruence.rings-of-beads`) proves a part of Lucas's rule by turning beads; here the whole rule comes from $(1+h)^p = 1 + h^p$. "Nobody looked" (`dev.ring.multiple.remove.nobody-looked`) and "Roots coincide" (`dev.fld.embeddings.perfect.roots-coincide`) find multiple roots with a common divisor; here it takes two lines and a link, and the count of one in $q$ is new beside them. "Name a point" (`dev.top.most.vanishing-derivative.name-a-point`) asks when derivatives vanish at each point of the line. The boxes, the three cases for a slope, the test for $y' = ay$, the proof that $e^x$ is not algebraic with primes, and the eyes $H_k$ are in no other text that was found.

## Checked, and not

`check.mjs` tests the pieces and the numbers in the text, and compares the test for $y' = ay$ with a search for solutions modulo 3, 5 and 7. All chapters were opened in Chromium at 1280 and 390 pixels with every answer unfolded, and every piece was used at both widths. Safari, Firefox and a real phone were not tried. No proof has a certificate, and nobody outside this work has reviewed the mathematics.
