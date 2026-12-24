# Removing commutativity in the single annihilator result

The claim ring.artinian.false-single tests the scope of the result on PDF 194. The commutative theorem is ring.artinian.single.

The original counterexample in ring.artinian.false-single.witness uses the rational span of the operators SᵢYʲ. Their two conjugation weights isolate a unit. The invariant subspaces of the operator representation satisfy DCC by a separate height calculation. ArtinianCounter.counter in ArtinianCounter.lean uses these calculations in one triangular ring for the hypotheses and the failure of the conclusion.
