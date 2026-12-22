# From descending to ascending chains

Original exposition for the nine units of #451. Ideals inside I retain multiplication by the ambient ring throughout. The scalar identities serve both the structural lemma and the exercise. The induction stops chains of intersections and images separately and recovers equality by subtraction.

Arche.ArtinianDimension.full applies the induction to the maximal-ideal product using ArtinianTests.finitelyMany, ArtinianTests.nilpotent and ArtinianTests.maximalPowers. No independent review or owner acceptance is implied by a Lean certificate.

Arche.ArtinianDimension.twelve checks the arithmetic in ring.artinian.annihilator and ring.artinian.two-factors by finite decision. It tests all residues against both generators, lists the possible multiples of 4 and checks the products defining the two layers. The ideal interpretation uses the displayed argument and ring.maximal.residues. The general theorem two supplies the two applications of the ascending condition.
