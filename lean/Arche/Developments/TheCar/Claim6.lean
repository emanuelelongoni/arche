import Arche.Lessons.First.G1Infinity.Harmonic

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.infinity.cross-ratio.the-car`, the solution of the exercise
"The number of the quadrilateral".

The projective plane is `ℙ K W` with `finrank K W = 3`. As in the certificate of
`geo.infinity.harmonic`, the line through two different points `P`, `Q` is
`P.submodule ⊔ Q.submodule`, `P` lies on a line `L` if `P.submodule ≤ L`, `IsPt P w` says that
`P = K w` with `w ≠ 0`, and `OnLine P Q R` says that the three points lie on one line.
-/

namespace Arche.Developments.TheCar.Claim6

open scoped LinearAlgebra.Projectivization OnePoint
open Module Arche.Lessons.First.G1Infinity.CrossRatio Arche.Lessons.First.G1Infinity.Harmonic

section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Vectors of three points that are not on one line are linearly independent. -/
theorem linearIndependent3 (hW : finrank K W = 3) {P Q R : ℙ K W} {u v w : W} (hP : IsPt P u)
    (hQ : IsPt Q v) (hR : IsPt R w) (h : ¬ OnLine P Q R) : LinearIndependent K ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨h0, h1, h2⟩ := indep3 hW hP hQ hR h (r := g 0) (s := g 1) (t := g 2)
    (by simpa [Fin.sum_univ_three] using hg)
  intro i
  fin_cases i <;> assumption

/-- If one coefficient of a relation between vectors of the four corners is `0`, all are `0`. -/
theorem coefficients (hW : finrank K W = 3) {A B C D : ℙ K W} (hABC : ¬ OnLine A B C)
    (hABD : ¬ OnLine A B D) (hACD : ¬ OnLine A C D) (hBCD : ¬ OnLine B C D) {a b c d : W}
    (ha : IsPt A a) (hb : IsPt B b) (hc : IsPt C c) (hd : IsPt D d) {r s t u : K}
    (e : r • a + s • b + t • c + u • d = 0) (h : r = 0 ∨ s = 0 ∨ t = 0 ∨ u = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := indep3 hW hb hc hd hBCD (r := s) (s := t) (t := u) (by rw [← e]; module)
    exact ⟨rfl, h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := indep3 hW ha hc hd hACD (r := r) (s := t) (t := u) (by rw [← e]; module)
    exact ⟨h1, rfl, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := indep3 hW ha hb hd hABD (r := r) (s := s) (t := u) (by rw [← e]; module)
    exact ⟨h1, h2, rfl, h3⟩
  · obtain ⟨h1, h2, h3⟩ := indep3 hW ha hb hc hABC (r := r) (s := s) (t := t) (by rw [← e]; module)
    exact ⟨h1, h2, h3, rfl⟩

/-- Vectors of the four corners have a relation in which not all coefficients are `0`. -/
theorem exists_relation (hW : finrank K W = 3) (a b c d : W) :
    ∃ r s t u : K, r • a + s • b + t • c + u • d = 0 ∧ ¬ (r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0) := by
  have : FiniteDimensional K W := FiniteDimensional.of_finrank_pos (by omega)
  have hdep : ¬ LinearIndependent K ![a, b, c, d] := fun h => by
    have := h.fintype_card_le_finrank
    simp [hW] at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨g 0, g 1, g 2, g 3, by simpa [Fin.sum_univ_four] using hg, fun ⟨h0, h1, h2, h3⟩ => hi ?_⟩
  fin_cases i <;> assumption

/-- If exactly one point has the property `p`, and `K w` has it, then `p` says `P = K w`. -/
theorem iff_isPt {p : ℙ K W → Prop} (h : ∃! P, p P) {w : W} (hw : w ≠ 0)
    (hp : p (Projectivization.mk K w hw)) (P : ℙ K W) : p P ↔ IsPt P w :=
  ⟨fun hP => ⟨hw, h.unique hP hp⟩, fun ⟨_, hP⟩ => hP ▸ hp⟩

end

/-- The claim `m6`. -/
theorem certificate {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (hW : finrank K W = 3)
    (A B C D : ℙ K W) (hABC : ¬ OnLine A B C) (hABD : ¬ OnLine A B D) (hACD : ¬ OnLine A C D)
    (hBCD : ¬ OnLine B C D) :
    -- the vectors: any vectors `a, b, c, d` of the corners have a relation that is not trivial, no
    -- coefficient of such a relation is `0`, and so the multiples `r a, s b, t c, u d` are again
    -- vectors of the corners, now with the sum `0`
    (∀ a b c d : W, IsPt A a → IsPt B b → IsPt C c → IsPt D d →
      (∃ r s t u : K, r • a + s • b + t • c + u • d = 0 ∧ ¬ (r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0)) ∧
      ∀ r s t u : K, r • a + s • b + t • c + u • d = 0 → ¬ (r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0) →
        (r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0) ∧
        IsPt A (r • a) ∧ IsPt B (s • b) ∧ IsPt C (t • c) ∧ IsPt D (u • d)) ∧
    (∃ a b c d : W, IsPt A a ∧ IsPt B b ∧ IsPt C c ∧ IsPt D d ∧ a + b + c + d = 0) ∧
    -- `AB` and `CD` have exactly one common point, and so have `AD` and `BC`
    (∃! P : ℙ K W, P.submodule ≤ A.submodule ⊔ B.submodule ∧
      P.submodule ≤ C.submodule ⊔ D.submodule) ∧
    (∃! Q : ℙ K W, Q.submodule ≤ A.submodule ⊔ D.submodule ∧
      Q.submodule ≤ B.submodule ⊔ C.submodule) ∧
    ∀ P Q : ℙ K W,
      P.submodule ≤ A.submodule ⊔ B.submodule → P.submodule ≤ C.submodule ⊔ D.submodule →
      Q.submodule ≤ A.submodule ⊔ D.submodule → Q.submodule ≤ B.submodule ⊔ C.submodule →
      -- `PQ` is a line, and it has exactly one common point with `AC` and one with `BD`
      P ≠ Q ∧
      (∃! R : ℙ K W, R.submodule ≤ P.submodule ⊔ Q.submodule ∧
        R.submodule ≤ A.submodule ⊔ C.submodule) ∧
      (∃! S : ℙ K W, S.submodule ≤ P.submodule ⊔ Q.submodule ∧
        S.submodule ≤ B.submodule ⊔ D.submodule) ∧
      ∀ R S : ℙ K W,
        R.submodule ≤ P.submodule ⊔ Q.submodule → R.submodule ≤ A.submodule ⊔ C.submodule →
        S.submodule ≤ P.submodule ⊔ Q.submodule → S.submodule ≤ B.submodule ⊔ D.submodule →
        -- the points: this holds for all vectors of the corners with the sum `0`
        (∀ a b c d : W, IsPt A a → IsPt B b → IsPt C c → IsPt D d → a + b + c + d = 0 →
          (LinearIndependent K ![a, b, c] ∧ LinearIndependent K ![a, b, d] ∧
            LinearIndependent K ![a, c, d] ∧ LinearIndependent K ![b, c, d]) ∧
          (a + b = -(c + d) ∧ b + c = -(a + d) ∧ (a + b) - (b + c) = a - c ∧
            (a + b) + (b + c) = b - d) ∧
          LinearIndependent K ![a + b, b + c] ∧
          IsPt P (a + b) ∧ IsPt Q (b + c) ∧ IsPt R (a - c) ∧ IsPt S (b - d) ∧
          -- the vectors `p = a + b` and `-q = -(b + c)` fit the definition of the cross ratio, with
          -- the number `-1`
          IsPt Q (-(b + c)) ∧ IsPt R ((a + b) + -(b + c)) ∧
          IsPt S ((-1 : K) • (a + b) + -(b + c))) ∧
        -- the first three points are different, the fourth is not the first, and the number is `-1`
        P ≠ R ∧ Q ≠ R ∧ S ≠ P ∧ cr P Q R S = ((-1 : K) : OnePoint K) := by
  obtain ⟨uP, uQ, hq⟩ := quadrilateral hW hABC hABD hACD hBCD
  refine ⟨fun a b c d ha hb hc hd => ⟨exists_relation hW a b c d, fun r s t u e h => ?_⟩,
    exists_vectors hW hABC hABD hACD hBCD, uP, uQ, ?_⟩
  · have h0 := fun h' => h (coefficients hW hABC hABD hACD hBCD ha hb hc hd e h')
    have hr : r ≠ 0 := fun h => h0 (by tauto)
    have hs : s ≠ 0 := fun h => h0 (by tauto)
    have ht : t ≠ 0 := fun h => h0 (by tauto)
    have hu : u ≠ 0 := fun h => h0 (by tauto)
    exact ⟨⟨hr, hs, ht, hu⟩, ha.smul hr, hb.smul hs, hc.smul ht, hd.smul hu⟩
  intro P Q hP1 hP2 hQ1 hQ2
  obtain ⟨hPQ, -, -, uR, uS, hcr⟩ := hq P Q hP1 hP2 hQ1 hQ2
  refine ⟨hPQ, uR, uS, fun R S hR1 hR2 hS1 hS2 => ?_⟩
  obtain ⟨-, hPR, hQR, hSP, hcr⟩ := hcr R S hR1 hR2 hS1 hS2
  refine ⟨fun a b c d ha hb hc hd e => ?_, hPR, hQR, hSP, hcr⟩
  have li := linearIndependent3 hW ha hb hc hABC
  have hi := fun r s t e => indep3 hW ha hb hc hABC (r := r) (s := s) (t := t) e
  have hi' := fun r s t e => indep3 hW hb hc hd hBCD (r := r) (s := s) (t := t) e
  have hPp : IsPt P (a + b) := (common_iff ha hb hc hd hi e P).1 ⟨hP1, hP2⟩
  have hQq : IsPt Q (b + c) :=
    (common_iff hb hc hd ha hi' (by rw [← e]; abel) Q).1 ⟨hQ2, by rwa [sup_comm]⟩
  have hd' : d = -(a + b + c) := (neg_eq_of_add_eq_zero_right e).symm
  have hac : a - c ≠ 0 := fun h => one_ne_zero (hi 1 0 (-1) (by rw [← h]; module)).1
  have hbd : b - d ≠ 0 := fun h => one_ne_zero (hi' 1 0 (-1) (by rw [← h]; module)).1
  have hR : IsPt R (a - c) := by
    have h0 : IsPt (Projectivization.mk K _ hac) (a - c) := ⟨hac, rfl⟩
    exact (iff_isPt uR hac ⟨(h0.le_sup_iff hPp hQq).2 ⟨1, -1, by module⟩,
      (h0.le_sup_iff ha hc).2 ⟨1, -1, by module⟩⟩ R).1 ⟨hR1, hR2⟩
  have hS : IsPt S (b - d) := by
    have h0 : IsPt (Projectivization.mk K _ hbd) (b - d) := ⟨hbd, rfl⟩
    exact (iff_isPt uS hbd ⟨(h0.le_sup_iff hPp hQq).2 ⟨1, 1, by rw [hd']; module⟩,
      (h0.le_sup_iff hb hd).2 ⟨1, -1, by module⟩⟩ S).1 ⟨hS1, hS2⟩
  have hn : (-1 : K) ≠ 0 := neg_ne_zero.2 one_ne_zero
  refine ⟨⟨li, linearIndependent3 hW ha hb hd hABD, linearIndependent3 hW ha hc hd hACD,
    linearIndependent3 hW hb hc hd hBCD⟩, ⟨?_, ?_, ?_, ?_⟩,
    LinearIndependent.pair_iff.2 fun s t h => hPp.indep hQq hPQ h, hPp, hQq, hR, hS, ?_, ?_, ?_⟩
  · rw [hd']; module
  · rw [hd']; module
  · module
  · rw [hd']; module
  · convert hQq.smul hn using 1; module
  · convert hR using 1; module
  · convert hS.smul hn using 1; rw [hd']; module

end Arche.Developments.TheCar.Claim6
