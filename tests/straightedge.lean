import Arche

open IntermediateField Module
open Arche.Straightedge

example (z : ℝ) : Marked (.point z 0) ↔ ∃ K : IntermediateField ℚ ℝ, Tower K ∧ z ∈ K :=
  criterion z

example (z : ℝ) (hz : Marked (.point z 0)) :
    ∃ n : ℕ, finrank ℚ ℚ⟮z⟯ = 2 ^ n := required z hz

example : ∀ z : ℝ, z ^ 3 = 2 → ¬ Marked (.point z 0) := impossible
example : ∃ z : ℝ, 1 < z ∧ z < 2 ∧ z^4 - 2*z - 2 = 0 ∧
    finrank ℚ ℚ⟮z⟯ = 4 ∧ ¬ Marked (.point z 0) := counterexample

example {K : FieldR} {a b c e f g x y : ℝ}
    (h : Coeff K a b c) (k : Coeff K e f g)
    (ne : a*f-b*e ≠ 0) (p : L a b c x y) (q : L e f g x y) :
    x = (b*g-c*f)/(a*f-b*e) ∧ y = (c*e-a*g)/(a*f-b*e) ∧ x ∈ K ∧ y ∈ K :=
  Arche.Straightedge.cross h k ne p q

example {K : FieldR} {a b c e f g x y : ℝ}
    (h : Coeff K a b c) (k : Coeff K e f g) (sq : Closed K)
    (ne : a ≠ 0 ∨ b ≠ 0) (p : L a b c x y) (q : Cc e f g x y) :
    x ∈ K ∧ y ∈ K := cut sq h k ne p q

example {x y : ℝ} (m : Marked (.point x y)) :
    ∃ E : FieldR, Tower E ∧ x ∈ E ∧ y ∈ E := forward m

example : (∀ q : ℚ, Xmark (q:ℝ)) ∧
    (∀ u s : ℝ, Xmark u → Xmark s → Xmark (u-s) ∧ Xmark (u*s) ∧ (s ≠ 0 → Xmark (u/s))) ∧
    (∀ x : ℝ, Xmark (x^2) → Xmark x) ∧ ∀ F : FieldR, Tower F → ∀ x ∈ F, Xmark x :=
  workshop

example : ((Real.sqrt 2)^2 = 2 ∧ Xmark (Real.sqrt 2) ∧ finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2) ∧
    Arche.RootChoices.realCube^3 = 2 ∧ Irreducible Arche.RootChoices.cubic ∧
    minpoly ℚ Arche.RootChoices.realCube = Arche.RootChoices.cubic ∧
    finrank ℚ ℚ⟮Arche.RootChoices.realCube⟯ = 3 ∧ ∀ z : ℝ, z^3 = 2 → ¬ Xmark z := twoOrders

example (x : ℝ) (hx : x^4 - 2*x - 2 = 0) :
    finrank ℚ ℚ⟮x⟯ = 4 ∧ ∀ F : FieldR, Tower F → x ∉ F :=
  ⟨quarticDegree hx, fun _ t => noQuartic t x hx⟩

#print axioms Arche.Straightedge.ink
#print axioms Arche.Straightedge.criterion
#print axioms Arche.Straightedge.workshop
#print axioms Arche.Straightedge.twoOrders
#print axioms Arche.Straightedge.counterexample

open Lean in
run_cmd do
  for (decl, steps) in [
      (``ink, [``Arche.Straightedge.join, ``swing, ``Arche.Straightedge.cross]),
      (``Arche.Straightedge.normalise, [``Arche.Straightedge.join]),
      (``readySquare, [``Arche.Straightedge.quadratic, ``Tower.step]),
      (``Arche.Straightedge.slope, [``squareTrick]),
      (``cut, [``Arche.Straightedge.slope]),
      (``cancelCircles, [``cut]),
      (``geometry, [``Arche.Straightedge.normalise, ``swing, ``Arche.Straightedge.cross,
        ``cut, ``cancelCircles, ``readySquare]),
      (``forward, [``geometry]),
      (``towerSize, [``Arche.TowerBasis.degrees]),
      (``required, [``forward, ``towerSize, ``Arche.TowerBasis.obstruction, ``Nat.dvd_prime_pow]),
      (``impossible, [``required, ``Arche.RootChoices.oneReal, ``Arche.RootChoices.threeTargets]),
      (``Arche.Straightedge.subtract, [``Arche.Straightedge.reflect, ``half]),
      (``divide, [``post, ``Arche.Straightedge.project, ``transfer, ``Arche.Straightedge.subtract]),
      (``squareMark, [``roundPoint, ``upright, ``half, ``transfer]),
      (``arithmetic, [``divide, ``times, ``Arche.Straightedge.subtract, ``squareMark]),
      (``Arche.Straightedge.reverse, [``quadraticTerms, ``squareTrick, ``squareMark]),
      (``criterion, [``forward, ``Arche.Straightedge.reverse]),
      (``workshop, [``arithmetic, ``Arche.Straightedge.reverse]),
      (``tile, [``roundPoint, ``transfer, ``upright]),
      (``squareOrder, [``tile, ``irrational_sqrt_two]),
      (``twoOrders, [``squareOrder, ``impossible, ``Arche.RootChoices.cubeMinimum]),
      (``quarticDegree, [``Polynomial.irreducible_of_eisenstein_criterion,
        ``Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast]),
      (``noSmallRoot, [``exists_integer_of_is_root_of_monic]),
      (``forbidCubic, [``noSmallRoot, ``required]),
      (``noQuartic, [``quarticDegree, ``quadraticTerms, ``extractCubic, ``forbidCubic, ``Arche.Straightedge.reverse]),
      (``counterexample, [``intermediate_value_Ioo, ``quarticDegree, ``criterion, ``noQuartic])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    let mut used := info.value.getUsedConstants
    for name in info.value.getUsedConstants do
      if decl.isPrefixOf name then
        if let .thmInfo proof ← getConstInfo name then
          used := used ++ proof.value.getUsedConstants
    for step in steps do
      unless used.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{decl} depends on {ax}"
