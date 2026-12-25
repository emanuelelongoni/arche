import Arche.Lessons.First.G1Infinity.Desargues

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.geo.infinity.duality.off-the-paper`, the proof in the exercise
"The centre, written in three ways".

The conventions are those of the certificate of `geo.infinity.desargues`: a line is a subspace `L`
with `finrank K L = 2`, the point `P` lies on it if `P.submodule ≤ L`, the line through two different
points `P`, `Q` is `P.submodule ⊔ Q.submodule`, and `IsPt P w` says that `w ≠ 0` and `P = K w`.
-/

namespace Arche.Developments.OffThePaper.Claim2

open scoped LinearAlgebra.Projectivization
open Module Arche.Lessons.First.G1Infinity.CrossRatio Arche.Lessons.First.G1Infinity.Desargues

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The step for one pair of sides: from `a + a' = b + b'` one gets `a - b = b' - a' ≠ 0`, the lines
`AB` and `A'B'` are different, and `K (a - b)` is their only common point. -/
theorem sides {L M : Submodule K W} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hLM : L ≠ M) {O A A' B B' : ℙ K W} (hOL : O.submodule ≤ L) (hOM : O.submodule ≤ M)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hB : B.submodule ≤ M) (hB' : B'.submodule ≤ M)
    (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A') (hBB' : B ≠ B')
    {a a' b b' : W} (ha : IsPt A a) (ha' : IsPt A' a') (hb : IsPt B b) (hb' : IsPt B' b')
    (e : a + a' = b + b') :
    a - b = b' - a' ∧ a - b ≠ 0 ∧ A ≠ B ∧ A' ≠ B' ∧
      A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule ∧
      ∃ R : ℙ K W, IsPt R (a - b) ∧ ∀ R' : ℙ K W, (R'.submodule ≤ A.submodule ⊔ B.submodule ∧
        R'.submodule ≤ A'.submodule ⊔ B'.submodule) ↔ R' = R := by
  have hAB : A ≠ B := ne_of_lines hL hM hLM hOL hOM hA hB hOA
  obtain ⟨R, hR, h⟩ := side hL hM hLM hOL hOM hA hA' hB hB' hOA hOA' hAA' hBB' ha ha' hb hb' e
  refine ⟨by linear_combination (norm := module) e, hR.ne_zero, hAB,
    ne_of_lines hL hM hLM hOL hOM hA' hB' hOA', fun hs => ?_, R, hR, h⟩
  -- otherwise `A` and `B` would both be the only common point
  exact hAB (((h A).1 ⟨le_sup_left, hs ▸ le_sup_left⟩).trans
    ((h B).1 ⟨le_sup_right, hs ▸ le_sup_right⟩).symm)

/-- The claim `m2`. The three lines through `O` are `L`, `M` and `N`. -/
theorem certificate (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (L M N : Submodule K W)
    (hL : finrank K L = 2) (hM : finrank K M = 2) (hN : finrank K N = 2)
    (hLM : L ≠ M) (hMN : M ≠ N) (hNL : N ≠ L) (O A A' B B' C C' : ℙ K W)
    (hOL : O.submodule ≤ L) (hOM : O.submodule ≤ M) (hON : O.submodule ≤ N)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hB : B.submodule ≤ M) (hB' : B'.submodule ≤ M)
    (hC : C.submodule ≤ N) (hC' : C'.submodule ≤ N)
    (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A') (hOB : O ≠ B) (hOB' : O ≠ B') (hBB' : B ≠ B')
    (hOC : O ≠ C) (hOC' : O ≠ C') (hCC' : C ≠ C') :
    -- for every vector `o` of `O` there are vectors of the six points with the three sums
    ∀ o : W, IsPt O o → ∃ a a' b b' c c' : W,
      (IsPt A a ∧ IsPt A' a' ∧ IsPt B b ∧ IsPt B' b' ∧ IsPt C c ∧ IsPt C' c') ∧
      (o = a + a' ∧ o = b + b' ∧ o = c + c') ∧
      -- `a - b = b' - a'` is not 0, and the sides `AB` and `A'B'` are two different lines
      (a - b = b' - a' ∧ a - b ≠ 0 ∧ A ≠ B ∧ A' ≠ B' ∧
        A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule) ∧
      (b - c = c' - b' ∧ b - c ≠ 0 ∧ B ≠ C ∧ B' ≠ C' ∧
        B.submodule ⊔ C.submodule ≠ B'.submodule ⊔ C'.submodule) ∧
      (c - a = a' - c' ∧ c - a ≠ 0 ∧ C ≠ A ∧ C' ≠ A' ∧
        C.submodule ⊔ A.submodule ≠ C'.submodule ⊔ A'.submodule) ∧
      -- the sum of the three vectors is 0
      (a - b) + (b - c) + (c - a) = 0 ∧
      -- they span points `R`, `P`, `Q`, each the only common point of two sides
      ∃ P Q R : ℙ K W, (IsPt R (a - b) ∧ IsPt P (b - c) ∧ IsPt Q (c - a)) ∧
        (∀ X : ℙ K W, (X.submodule ≤ A.submodule ⊔ B.submodule ∧
          X.submodule ≤ A'.submodule ⊔ B'.submodule) ↔ X = R) ∧
        (∀ X : ℙ K W, (X.submodule ≤ B.submodule ⊔ C.submodule ∧
          X.submodule ≤ B'.submodule ⊔ C'.submodule) ↔ X = P) ∧
        (∀ X : ℙ K W, (X.submodule ≤ C.submodule ⊔ A.submodule ∧
          X.submodule ≤ C'.submodule ⊔ A'.submodule) ↔ X = Q) ∧
        -- and these three points lie on one line
        ∃ l : Submodule K W, finrank K l = 2 ∧ P.submodule ≤ l ∧ Q.submodule ≤ l ∧
          R.submodule ≤ l := by
  intro o ho
  obtain ⟨a, a', ha, ha', ea⟩ := split hL hOL hA hA' hOA hOA' hAA' ho
  obtain ⟨b, b', hb, hb', eb⟩ := split hM hOM hB hB' hOB hOB' hBB' ho
  obtain ⟨c, c', hc, hc', ec⟩ := split hN hON hC hC' hOC hOC' hCC' ho
  obtain ⟨r1, r2, r3, r4, r5, R, hR, r⟩ := sides hL hM hLM hOL hOM hA hA' hB hB' hOA hOA' hAA' hBB'
    ha ha' hb hb' (ea.symm.trans eb)
  obtain ⟨p1, p2, p3, p4, p5, P, hP, p⟩ := sides hM hN hMN hOM hON hB hB' hC hC' hOB hOB' hBB' hCC'
    hb hb' hc hc' (eb.symm.trans ec)
  obtain ⟨q1, q2, q3, q4, q5, Q, hQ, q⟩ := sides hN hL hNL hON hOL hC hC' hA hA' hOC hOC' hCC' hAA'
    hc hc' ha ha' (ec.symm.trans ea)
  refine ⟨a, a', b, b', c, c', ⟨ha, ha', hb, hb', hc, hc'⟩, ⟨ea, eb, ec⟩, ⟨r1, r2, r3, r4, r5⟩,
    ⟨p1, p2, p3, p4, p5⟩, ⟨q1, q2, q3, q4, q5⟩, by module, P, Q, R, ⟨hR, hP, hQ⟩, r, p, q, ?_⟩
  exact (desargues hL hM hN hLM hMN hNL hOL hOM hON hA hA' hB hB' hC hC' hOA hOA' hAA' hOB hOB' hBB'
    hOC hOC' hCC').2.2.2.2 P Q R ((r R).2 rfl).1 ((r R).2 rfl).2 ((p P).2 rfl).1 ((p P).2 rfl).2
    ((q Q).2 rfl).1 ((q Q).2 rfl).2

end Arche.Developments.OffThePaper.Claim2
