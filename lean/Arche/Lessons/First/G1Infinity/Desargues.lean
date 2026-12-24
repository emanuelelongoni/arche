import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for `geo.infinity.desargues.proof`.

The conventions are those of `CrossRatio.lean`: a line is a subspace `L` with `finrank K L = 2`, the
point `P` lies on it if `P.submodule ≤ L`, and the line through two different points `P`, `Q` is
`P.submodule ⊔ Q.submodule`.
-/

namespace Arche.Lessons.First.G1Infinity.Desargues

open scoped LinearAlgebra.Projectivization
open Module Arche.Lessons.First.G1Infinity.CrossRatio

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Step 1: if `O`, `A`, `A'` are three different points of a line and `O = K o`, then `o = a + a'`
with vectors `a`, `a'` of `A` and `A'`. -/
theorem split {L : Submodule K W} (hL : finrank K L = 2) {O A A' : ℙ K W} (hO : O.submodule ≤ L)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A')
    {o : W} (ho : IsPt O o) : ∃ a a' : W, IsPt A a ∧ IsPt A' a' ∧ o = a + a' := by
  obtain ⟨u, hu⟩ := IsPt.exists A
  obtain ⟨u', hu'⟩ := IsPt.exists A'
  rw [eq_sup hL hA hA' hAA', ho.le_sup_iff hu hu'] at hO
  obtain ⟨s, t, rfl⟩ := hO
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at ho
    exact hOA' (ho.of_smul.eq hu')
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at ho
    exact hOA (ho.of_smul.eq hu)
  exact ⟨s • u, t • u', hu.smul hs, hu'.smul ht, rfl⟩

/-- Points on two different lines through `O` that are not `O` are different. -/
theorem ne_of_lines {L M : Submodule K W} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hLM : L ≠ M) {O A B : ℙ K W} (hOL : O.submodule ≤ L) (hOM : O.submodule ≤ M)
    (hA : A.submodule ≤ L) (hB : B.submodule ≤ M) (hOA : O ≠ A) : A ≠ B := by
  rintro rfl
  exact hLM ((eq_sup hL hOL hA hOA).trans (eq_sup hM hOM hB hOA).symm)

/-- Two different lines have at most one common point. -/
theorem common_unique {L M : Submodule K W} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hLM : L ≠ M) {P Q : ℙ K W} (hPL : P.submodule ≤ L) (hPM : P.submodule ≤ M)
    (hQL : Q.submodule ≤ L) (hQM : Q.submodule ≤ M) : P = Q := by
  by_contra h
  exact hLM ((eq_sup hL hPL hQL h).trans (eq_sup hM hPM hQM h).symm)

/-- Step 2: if `a + a' = b + b'`, the only common point of the lines `AB` and `A'B'` is `K (a - b)`. -/
theorem side {L M : Submodule K W} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hLM : L ≠ M) {O A A' B B' : ℙ K W} (hOL : O.submodule ≤ L) (hOM : O.submodule ≤ M)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hB : B.submodule ≤ M) (hB' : B'.submodule ≤ M)
    (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A') (hBB' : B ≠ B')
    {a a' b b' : W} (ha : IsPt A a) (ha' : IsPt A' a') (hb : IsPt B b) (hb' : IsPt B' b')
    (e : a + a' = b + b') :
    ∃ R : ℙ K W, IsPt R (a - b) ∧
      ∀ R' : ℙ K W, (R'.submodule ≤ A.submodule ⊔ B.submodule ∧
        R'.submodule ≤ A'.submodule ⊔ B'.submodule) ↔ R' = R := by
  have hAB : A ≠ B := ne_of_lines hL hM hLM hOL hOM hA hB hOA
  have hAB' : A' ≠ B' := ne_of_lines hL hM hLM hOL hOM hA' hB' hOA'
  -- the vector `a - b = b' - a'` is not `0`
  have h0 : a - b ≠ 0 := fun h => hAB (ha.eq (sub_eq_zero.1 h ▸ hb))
  have e' : a - b = b' - a' := by linear_combination (norm := module) e
  have hR : IsPt (Projectivization.mk K (a - b) h0) (a - b) := ⟨h0, rfl⟩
  refine ⟨_, hR, fun R' => ?_⟩
  have h1 := (hR.le_sup_iff ha hb).2 ⟨1, -1, by module⟩
  have h2 := (hR.le_sup_iff ha' hb').2 ⟨-1, 1, by rw [e']; module⟩
  -- the lines `AB` and `A'B'` are different
  have hne : A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule := by
    intro h
    have hN := finrank_sup hAB
    have i1 : A'.submodule ≤ A.submodule ⊔ B.submodule := h ▸ le_sup_left
    have i2 : B'.submodule ≤ A.submodule ⊔ B.submodule := h ▸ le_sup_right
    have j1 := eq_sup hN le_sup_left i1 hAA'
    have j2 := eq_sup hN le_sup_right i2 hBB'
    exact hLM ((eq_sup hL hA hA' hAA').trans (j1.symm.trans
      (j2.trans (eq_sup hM hB hB' hBB').symm)))
  constructor
  · rintro ⟨h3, h4⟩
    exact common_unique (finrank_sup hAB) (finrank_sup hAB') hne h3 h4 h1 h2
  · rintro rfl
    exact ⟨h1, h2⟩

/-- Certifies `geo.infinity.desargues.proof`. The lines `L`, `M`, `N` through `O` contain `A, A'` and
`B, B'` and `C, C'`. The first conclusions say that the sides are lines, that is, their end points are
different. Then the three common points exist, each is the only one, and they lie on one line. -/
theorem desargues {L M N : Submodule K W} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hN : finrank K N = 2) (hLM : L ≠ M) (hMN : M ≠ N) (hNL : N ≠ L) {O A A' B B' C C' : ℙ K W}
    (hOL : O.submodule ≤ L) (hOM : O.submodule ≤ M) (hON : O.submodule ≤ N)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hB : B.submodule ≤ M) (hB' : B'.submodule ≤ M)
    (hC : C.submodule ≤ N) (hC' : C'.submodule ≤ N)
    (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A') (hOB : O ≠ B) (hOB' : O ≠ B') (hBB' : B ≠ B')
    (hOC : O ≠ C) (hOC' : O ≠ C') (hCC' : C ≠ C') :
    (A ≠ B ∧ A' ≠ B' ∧ B ≠ C ∧ B' ≠ C' ∧ C ≠ A ∧ C' ≠ A') ∧
    (∃! R : ℙ K W, R.submodule ≤ A.submodule ⊔ B.submodule ∧
      R.submodule ≤ A'.submodule ⊔ B'.submodule) ∧
    (∃! P : ℙ K W, P.submodule ≤ B.submodule ⊔ C.submodule ∧
      P.submodule ≤ B'.submodule ⊔ C'.submodule) ∧
    (∃! Q : ℙ K W, Q.submodule ≤ C.submodule ⊔ A.submodule ∧
      Q.submodule ≤ C'.submodule ⊔ A'.submodule) ∧
    ∀ P Q R : ℙ K W,
      R.submodule ≤ A.submodule ⊔ B.submodule → R.submodule ≤ A'.submodule ⊔ B'.submodule →
      P.submodule ≤ B.submodule ⊔ C.submodule → P.submodule ≤ B'.submodule ⊔ C'.submodule →
      Q.submodule ≤ C.submodule ⊔ A.submodule → Q.submodule ≤ C'.submodule ⊔ A'.submodule →
      ∃ l : Submodule K W, finrank K l = 2 ∧ P.submodule ≤ l ∧ Q.submodule ≤ l ∧
        R.submodule ≤ l := by
  -- Step 1
  obtain ⟨o, ho⟩ := IsPt.exists O
  obtain ⟨a, a', ha, ha', ea⟩ := split hL hOL hA hA' hOA hOA' hAA' ho
  obtain ⟨b, b', hb, hb', eb⟩ := split hM hOM hB hB' hOB hOB' hBB' ho
  obtain ⟨c, c', hc, hc', ec⟩ := split hN hON hC hC' hOC hOC' hCC' ho
  -- Step 2
  obtain ⟨R₀, r, hR⟩ := side hL hM hLM hOL hOM hA hA' hB hB' hOA hOA' hAA' hBB' ha ha' hb hb'
    (ea.symm.trans eb)
  obtain ⟨P₀, p, hP⟩ := side hM hN hMN hOM hON hB hB' hC hC' hOB hOB' hBB' hCC' hb hb' hc hc'
    (eb.symm.trans ec)
  obtain ⟨Q₀, q, hQ⟩ := side hN hL hNL hON hOL hC hC' hA hA' hOC hOC' hCC' hAA' hc hc' ha ha'
    (ec.symm.trans ea)
  refine ⟨⟨ne_of_lines hL hM hLM hOL hOM hA hB hOA, ne_of_lines hL hM hLM hOL hOM hA' hB' hOA',
      ne_of_lines hM hN hMN hOM hON hB hC hOB, ne_of_lines hM hN hMN hOM hON hB' hC' hOB',
      ne_of_lines hN hL hNL hON hOL hC hA hOC, ne_of_lines hN hL hNL hON hOL hC' hA' hOC'⟩,
    ⟨R₀, (hR R₀).2 rfl, fun X hX => (hR X).1 hX⟩, ⟨P₀, (hP P₀).2 rfl, fun X hX => (hP X).1 hX⟩,
    ⟨Q₀, (hQ Q₀).2 rfl, fun X hX => (hQ X).1 hX⟩, ?_⟩
  intro P Q R hR1 hR2 hP1 hP2 hQ1 hQ2
  obtain rfl := (hR R).1 ⟨hR1, hR2⟩
  obtain rfl := (hP P).1 ⟨hP1, hP2⟩
  obtain rfl := (hQ Q).1 ⟨hQ1, hQ2⟩
  -- Step 3: `(a - b) + (b - c) + (c - a) = 0`
  have hsum : Q.submodule ≤ P.submodule ⊔ R.submodule :=
    (q.le_sup_iff p r).2 ⟨-1, -1, by module⟩
  by_cases hPR : P = R
  · -- then all three points are equal, and the line `BC` contains them
    subst hPR
    rw [sup_idem] at hsum
    exact ⟨_, finrank_sup (ne_of_lines hM hN hMN hOM hON hB hC hOB), hP1, hsum.trans hP1, hP1⟩
  · exact ⟨_, finrank_sup hPR, le_sup_left, hsum, le_sup_right⟩

end Arche.Lessons.First.G1Infinity.Desargues
