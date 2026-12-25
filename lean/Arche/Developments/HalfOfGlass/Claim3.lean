import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.geo.projective.moulton.half-of-glass`, stated in the section
"What the proof has used".

`K` is a division ring and `W` a left vector space over `K`. The projective space `P(W)` is Mathlib's
`ℙ K W`. The point `P` is also the subspace `P.submodule` of dimension 1; a line is a subspace `L`
with `finrank K L = 2`, and `P` lies on it if `P.submodule ≤ L`. The line through two different points
`P`, `Q` is `P.submodule ⊔ Q.submodule`. The proof is the one of `geo.infinity.desargues.proof`,
written again without the commutative law. The quaternions are Mathlib's `ℍ[ℝ]`.
-/

namespace Arche.Developments.HalfOfGlass.Claim3

open scoped LinearAlgebra.Projectivization Quaternion
open Module

section Desargues
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-- `P = K w`: the vector `w` is not `0` and belongs to the point `P`. -/
def IsPt (P : ℙ K W) (w : W) : Prop := w ≠ 0 ∧ P.submodule = Submodule.span K {w}

theorem IsPt.exists (P : ℙ K W) : ∃ w, IsPt P w := ⟨P.rep, P.rep_ne_zero, P.submodule_eq⟩

theorem isPt_mk {w : W} (h : w ≠ 0) : IsPt (Projectivization.mk K w h) w :=
  ⟨h, Projectivization.submodule_mk w h⟩

theorem IsPt.eq {P Q : ℙ K W} {w : W} (h : IsPt P w) (h' : IsPt Q w) : P = Q :=
  Projectivization.submodule_injective (h.2.trans h'.2.symm)

theorem IsPt.le_iff {P : ℙ K W} {w : W} (h : IsPt P w) (U : Submodule K W) :
    P.submodule ≤ U ↔ w ∈ U := by
  rw [h.2, Submodule.span_singleton_le_iff_mem]

theorem IsPt.smul {P : ℙ K W} {w : W} (h : IsPt P w) {c : K} (hc : c ≠ 0) : IsPt P (c • w) :=
  ⟨smul_ne_zero hc h.1, by rw [h.2, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]⟩

/-- The points of the line through `K v` and `K w` belong to the combinations of `v` and `w`. -/
theorem IsPt.le_sup_iff {P Q R : ℙ K W} {u v w : W} (hR : IsPt R u) (h : IsPt P v) (h' : IsPt Q w) :
    R.submodule ≤ P.submodule ⊔ Q.submodule ↔ ∃ s t : K, s • v + t • w = u := by
  rw [hR.le_iff, h.2, h'.2, ← Submodule.span_insert, Submodule.mem_span_pair]

/-- Vectors of two different points are linearly independent. -/
theorem IsPt.indep {P Q : ℙ K W} {v w : W} (h : IsPt P v) (h' : IsPt Q w) (hPQ : P ≠ Q)
    {s t : K} (e : s • v + t • w = 0) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by
    by_contra hs
    have e1 : s • v = (-t) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
    have ht : -t ≠ 0 := fun h0 => smul_ne_zero hs h.1 (by rw [e1, h0, zero_smul])
    exact hPQ ((h.smul hs).eq (e1 ▸ h'.smul ht))
  subst hs
  rw [zero_smul, zero_add] at e
  exact ⟨rfl, (smul_eq_zero.1 e).resolve_right h'.1⟩

/-- Two different points span a line. -/
theorem finrank_sup {P Q : ℙ K W} (hPQ : P ≠ Q) :
    finrank K ↥(P.submodule ⊔ Q.submodule) = 2 := by
  obtain ⟨v, hv⟩ := IsPt.exists P
  obtain ⟨w, hw⟩ := IsPt.exists Q
  have hli : LinearIndependent K ![v, w] :=
    LinearIndependent.pair_iff.2 fun s t e => hv.indep hw hPQ e
  have := finrank_span_eq_card hli
  rw [hv.2, hw.2, ← Submodule.span_insert]
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

/-- Through two different points there is exactly one line. -/
theorem eq_sup {L : Submodule K W} (hL : finrank K L = 2) {P Q : ℙ K W} (hP : P.submodule ≤ L)
    (hQ : Q.submodule ≤ L) (hPQ : P ≠ Q) : L = P.submodule ⊔ Q.submodule := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hP hQ) ((finrank_sup hPQ).trans hL.symm)).symm

/-- If `O`, `A`, `A'` are three different points of a line and `O = K o`, then `o = a + a'` with
vectors `a`, `a'` of `A` and `A'`. Here one divides by numbers different from `0`. -/
theorem split {L : Submodule K W} (hL : finrank K L = 2) {O A A' : ℙ K W} (hO : O.submodule ≤ L)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A')
    {o : W} (ho : IsPt O o) : ∃ a a' : W, IsPt A a ∧ IsPt A' a' ∧ o = a + a' := by
  obtain ⟨u, hu⟩ := IsPt.exists A
  obtain ⟨u', hu'⟩ := IsPt.exists A'
  rw [eq_sup hL hA hA' hAA', ho.le_sup_iff hu hu'] at hO
  obtain ⟨s, t, e⟩ := hO
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at e
    have ht : t ≠ 0 := by rintro rfl; exact ho.1 (by rw [← e, zero_smul])
    exact hOA' (ho.eq (e ▸ hu'.smul ht))
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at e
    exact hOA (ho.eq (e ▸ hu.smul hs))
  exact ⟨s • u, t • u', hu.smul hs, hu'.smul ht, e.symm⟩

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

/-- If `a + a' = b + b'`, the only common point of the lines `AB` and `A'B'` is `K (a - b)`. -/
theorem side {L M : Submodule K W} (hL : finrank K L = 2) (hM : finrank K M = 2)
    (hLM : L ≠ M) {O A A' B B' : ℙ K W} (hOL : O.submodule ≤ L) (hOM : O.submodule ≤ M)
    (hA : A.submodule ≤ L) (hA' : A'.submodule ≤ L) (hB : B.submodule ≤ M) (hB' : B'.submodule ≤ M)
    (hOA : O ≠ A) (hOA' : O ≠ A') (hAA' : A ≠ A') (hBB' : B ≠ B')
    {a a' b b' : W} (ha : IsPt A a) (ha' : IsPt A' a') (hb : IsPt B b) (hb' : IsPt B' b')
    (e : a + a' = b + b') :
    a - b = b' - a' ∧ A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule ∧
    ∃ R : ℙ K W, IsPt R (a - b) ∧
      ∀ R' : ℙ K W, (R'.submodule ≤ A.submodule ⊔ B.submodule ∧
        R'.submodule ≤ A'.submodule ⊔ B'.submodule) ↔ R' = R := by
  have hAB : A ≠ B := ne_of_lines hL hM hLM hOL hOM hA hB hOA
  have hAB' : A' ≠ B' := ne_of_lines hL hM hLM hOL hOM hA' hB' hOA'
  have h0 : a - b ≠ 0 := fun h => hAB (ha.eq (sub_eq_zero.1 h ▸ hb))
  have e' : a - b = b' - a' := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
  have hR := isPt_mk (K := K) h0
  have h1 := (hR.le_sup_iff ha hb).2 ⟨1, -1, by rw [one_smul, neg_one_smul]; abel⟩
  have h2 := (hR.le_sup_iff ha' hb').2 ⟨-1, 1, by rw [e', one_smul, neg_one_smul]; abel⟩
  have hne : A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule := by
    intro h
    have hN := finrank_sup hAB
    have i1 : A'.submodule ≤ A.submodule ⊔ B.submodule := h ▸ le_sup_left
    have i2 : B'.submodule ≤ A.submodule ⊔ B.submodule := h ▸ le_sup_right
    have j1 := eq_sup hN le_sup_left i1 hAA'
    have j2 := eq_sup hN le_sup_right i2 hBB'
    exact hLM ((eq_sup hL hA hA' hAA').trans (j1.symm.trans
      (j2.trans (eq_sup hM hB hB' hBB').symm)))
  refine ⟨e', hne, _, hR, fun R' => ⟨fun h => ?_, ?_⟩⟩
  · exact common_unique (finrank_sup hAB) (finrank_sup hAB') hne h.1 h.2 h1 h2
  · rintro rfl
    exact ⟨h1, h2⟩

/-- `O, A, A'` and `O, B, B'` and `O, C, C'` are three different points each, and they lie on three
different lines `L`, `M`, `N`: the triangles `ABC` and `A'B'C'` are seen from `O`. -/
structure Seen (L M N : Submodule K W) (O A A' B B' C C' : ℙ K W) : Prop where
  lines : finrank K L = 2 ∧ finrank K M = 2 ∧ finrank K N = 2
  different : L ≠ M ∧ M ≠ N ∧ N ≠ L
  onL : O.submodule ≤ L ∧ A.submodule ≤ L ∧ A'.submodule ≤ L
  onM : O.submodule ≤ M ∧ B.submodule ≤ M ∧ B'.submodule ≤ M
  onN : O.submodule ≤ N ∧ C.submodule ≤ N ∧ C'.submodule ≤ N
  neL : O ≠ A ∧ O ≠ A' ∧ A ≠ A'
  neM : O ≠ B ∧ O ≠ B' ∧ B ≠ B'
  neN : O ≠ C ∧ O ≠ C' ∧ C ≠ C'

/-- The theorem of Desargues over a division ring, with the three sums of its proof. -/
theorem desargues {L M N : Submodule K W} {O A A' B B' C C' : ℙ K W}
    (h : Seen L M N O A A' B B' C C') :
    -- the vectors: `o = a + a' = b + b' = c + c'`
    ∃ o a a' b b' c c' : W, IsPt O o ∧ IsPt A a ∧ IsPt A' a' ∧ IsPt B b ∧ IsPt B' b' ∧
      IsPt C c ∧ IsPt C' c' ∧ o = a + a' ∧ o = b + b' ∧ o = c + c' ∧
      a - b = b' - a' ∧ b - c = c' - b' ∧ c - a = a' - c' ∧ (a - b) + (b - c) + (c - a) = 0 ∧
      -- the end points of the sides are different, so that the sides are lines, and corresponding
      -- sides are different lines
      (A ≠ B ∧ A' ≠ B' ∧ B ≠ C ∧ B' ≠ C' ∧ C ≠ A ∧ C' ≠ A') ∧
      A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule ∧
      B.submodule ⊔ C.submodule ≠ B'.submodule ⊔ C'.submodule ∧
      C.submodule ⊔ A.submodule ≠ C'.submodule ⊔ A'.submodule ∧
      -- the common points: each is the only one, they belong to the three differences, and they lie
      -- on one line
      ∃ P Q R : ℙ K W, IsPt P (a - b) ∧ IsPt Q (b - c) ∧ IsPt R (c - a) ∧
        (∀ X : ℙ K W, (X.submodule ≤ A.submodule ⊔ B.submodule ∧
          X.submodule ≤ A'.submodule ⊔ B'.submodule) ↔ X = P) ∧
        (∀ X : ℙ K W, (X.submodule ≤ B.submodule ⊔ C.submodule ∧
          X.submodule ≤ B'.submodule ⊔ C'.submodule) ↔ X = Q) ∧
        (∀ X : ℙ K W, (X.submodule ≤ C.submodule ⊔ A.submodule ∧
          X.submodule ≤ C'.submodule ⊔ A'.submodule) ↔ X = R) ∧
        ∃ l : Submodule K W, finrank K l = 2 ∧ P.submodule ≤ l ∧ Q.submodule ≤ l ∧
          R.submodule ≤ l := by
  obtain ⟨⟨hL, hM, hN⟩, ⟨hLM, hMN, hNL⟩, ⟨hOL, hA, hA'⟩, ⟨hOM, hB, hB'⟩, ⟨hON, hC, hC'⟩,
    ⟨hOA, hOA', hAA'⟩, ⟨hOB, hOB', hBB'⟩, ⟨hOC, hOC', hCC'⟩⟩ := h
  obtain ⟨o, ho⟩ := IsPt.exists O
  obtain ⟨a, a', ha, ha', ea⟩ := split hL hOL hA hA' hOA hOA' hAA' ho
  obtain ⟨b, b', hb, hb', eb⟩ := split hM hOM hB hB' hOB hOB' hBB' ho
  obtain ⟨c, c', hc, hc', ec⟩ := split hN hON hC hC' hOC hOC' hCC' ho
  obtain ⟨e1, n1, P, p, hP⟩ := side hL hM hLM hOL hOM hA hA' hB hB' hOA hOA' hAA' hBB' ha ha' hb hb'
    (ea.symm.trans eb)
  obtain ⟨e2, n2, Q, q, hQ⟩ := side hM hN hMN hOM hON hB hB' hC hC' hOB hOB' hBB' hCC' hb hb' hc hc'
    (eb.symm.trans ec)
  obtain ⟨e3, n3, R, r, hR⟩ := side hN hL hNL hON hOL hC hC' hA hA' hOC hOC' hCC' hAA' hc hc' ha ha'
    (ec.symm.trans ea)
  have hBC := ne_of_lines hM hN hMN hOM hON hB hC hOB
  refine ⟨o, a, a', b, b', c, c', ho, ha, ha', hb, hb', hc, hc', ea, eb, ec, e1, e2, e3, by abel,
    ⟨ne_of_lines hL hM hLM hOL hOM hA hB hOA, ne_of_lines hL hM hLM hOL hOM hA' hB' hOA',
      hBC, ne_of_lines hM hN hMN hOM hON hB' hC' hOB',
      ne_of_lines hN hL hNL hON hOL hC hA hOC, ne_of_lines hN hL hNL hON hOL hC' hA' hOC'⟩,
    n1, n2, n3, P, Q, R, p, q, r, hP, hQ, hR, ?_⟩
  -- the sum of the three differences is `0`, so `R` lies on the line through `P` and `Q`
  have hsum : R.submodule ≤ P.submodule ⊔ Q.submodule :=
    (r.le_sup_iff p q).2 ⟨-1, -1, by simp only [neg_one_smul]; abel⟩
  by_cases hPQ : P = Q
  · subst hPQ
    rw [sup_idem] at hsum
    have := ((hQ P).2 rfl).1
    exact ⟨_, finrank_sup hBC, this, this, hsum.trans this⟩
  · exact ⟨_, finrank_sup hPQ, le_sup_left, le_sup_right, hsum⟩

end Desargues

/-- The quaternion `i`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- The quaternion `j`. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- The quaternion `k`. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The quaternion `a + bi + cj + dk`, written out as this sum. -/
def quat (a b c d : ℝ) : ℍ[ℝ] := (a : ℍ[ℝ]) + b * qi + c * qj + d * qk

theorem quat_eq (a b c d : ℝ) : quat a b c d = ⟨a, b, c, d⟩ := by
  ext <;> simp [quat, qi, qj, qk]

theorem rules : qi * qi = -1 ∧ qj * qj = -1 ∧ qk * qk = -1 ∧ qi * qj = qk ∧ qj * qi = -qk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [qi, qj, qk]

/-- "The other rules give `ki = j` and `jk = i`", in every ring. -/
theorem other_rules {R : Type*} [Ring R] {i j k : R} (hi : i * i = -1) (hj : j * j = -1)
    (hji : j * i = -k) : k * i = j ∧ j * k = i := by
  have h : k = -(j * i) := by rw [hji, neg_neg]
  constructor
  · rw [h, neg_mul, mul_assoc, hi, mul_neg, mul_one, neg_neg]
  · rw [h, mul_neg, ← mul_assoc, hj, neg_mul, one_mul, neg_neg]

theorem norm_mul (a b c d : ℝ) :
    quat a b c d * quat a (-b) (-c) (-d) = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℝ) : ℍ[ℝ]) ∧
      quat a (-b) (-c) (-d) * quat a b c d = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℝ) : ℍ[ℝ]) := by
  constructor <;> rw [quat_eq, quat_eq] <;> ext <;> simp [sq] <;> ring

theorem sum_ne_zero {a b c d : ℝ} (h : quat a b c d ≠ 0) : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 := by
  intro h0
  apply h
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  rw [quat_eq, ha, hb, hc, hd]
  rfl

/-- The inverse: divide `a - bi - cj - dk` by the real number `a² + b² + c² + d²`. -/
theorem inverse {a b c d : ℝ} (h : quat a b c d ≠ 0) :
    quat a b c d * (((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹ : ℝ) * quat a (-b) (-c) (-d)) = 1 ∧
      (((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹ : ℝ) * quat a (-b) (-c) (-d)) * quat a b c d = 1 := by
  have h0 := sum_ne_zero h
  constructor
  · rw [← mul_assoc, ← Quaternion.coe_commutes, mul_assoc, (norm_mul a b c d).1,
      ← Quaternion.coe_mul, inv_mul_cancel₀ h0, Quaternion.coe_one]
  · rw [mul_assoc, (norm_mul a b c d).2, ← Quaternion.coe_mul, inv_mul_cancel₀ h0,
      Quaternion.coe_one]

/-- The claim `m3`. -/
theorem certificate :
    -- the theorem of Desargues in `P(W)`, over every division ring, by the three sums
    (∀ (K W : Type*) [DivisionRing K] [AddCommGroup W] [Module K W] (L M N : Submodule K W)
      (O A A' B B' C C' : ℙ K W), Seen L M N O A A' B B' C C' →
      ∃ o a a' b b' c c' : W, IsPt O o ∧ IsPt A a ∧ IsPt A' a' ∧ IsPt B b ∧ IsPt B' b' ∧
        IsPt C c ∧ IsPt C' c' ∧ o = a + a' ∧ o = b + b' ∧ o = c + c' ∧
        a - b = b' - a' ∧ b - c = c' - b' ∧ c - a = a' - c' ∧ (a - b) + (b - c) + (c - a) = 0 ∧
        -- the sides are lines, and corresponding sides are different
        (A ≠ B ∧ A' ≠ B' ∧ B ≠ C ∧ B' ≠ C' ∧ C ≠ A ∧ C' ≠ A') ∧
        A.submodule ⊔ B.submodule ≠ A'.submodule ⊔ B'.submodule ∧
        B.submodule ⊔ C.submodule ≠ B'.submodule ⊔ C'.submodule ∧
        C.submodule ⊔ A.submodule ≠ C'.submodule ⊔ A'.submodule ∧
        -- the only common points belong to the differences, and lie on one line
        ∃ P Q R : ℙ K W, IsPt P (a - b) ∧ IsPt Q (b - c) ∧ IsPt R (c - a) ∧
          (∀ X : ℙ K W, (X.submodule ≤ A.submodule ⊔ B.submodule ∧
            X.submodule ≤ A'.submodule ⊔ B'.submodule) ↔ X = P) ∧
          (∀ X : ℙ K W, (X.submodule ≤ B.submodule ⊔ C.submodule ∧
            X.submodule ≤ B'.submodule ⊔ C'.submodule) ↔ X = Q) ∧
          (∀ X : ℙ K W, (X.submodule ≤ C.submodule ⊔ A.submodule ∧
            X.submodule ≤ C'.submodule ⊔ A'.submodule) ↔ X = R) ∧
          ∃ l : Submodule K W, finrank K l = 2 ∧ P.submodule ≤ l ∧ Q.submodule ≤ l ∧
            R.submodule ≤ l) ∧
    -- every quaternion is `a + bi + cj + dk` with exactly one choice of real numbers, and real
    -- numbers may be exchanged with all quaternions
    ((∀ q : ℍ[ℝ], ∃! t : ℝ × ℝ × ℝ × ℝ, quat t.1 t.2.1 t.2.2.1 t.2.2.2 = q) ∧
      ∀ (r : ℝ) (q : ℍ[ℝ]), (r : ℍ[ℝ]) * q = q * r) ∧
    -- the rules, and that the last two follow from the others in every ring
    (qi * qi = -1 ∧ qj * qj = -1 ∧ qk * qk = -1 ∧ qi * qj = qk ∧ qj * qi = -qk ∧ qk * qi = qj ∧
      qj * qk = qi) ∧
    (∀ (R : Type*) [Ring R] (i j k : R), i * i = -1 → j * j = -1 → i * j = k → j * i = -k →
      k * i = j ∧ j * k = i) ∧
    -- `(a + bi + cj + dk)(a - bi - cj - dk) = a² + b² + c² + d²`
    (∀ a b c d : ℝ, quat a b c d * (a - b * qi - c * qj - d * qk) =
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℝ) : ℍ[ℝ])) ∧
    -- every quaternion except `0` has an inverse: divide by this real number, which is not `0`
    (∀ a b c d : ℝ, quat a b c d ≠ 0 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 ∧
      quat a b c d *
        (((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹ : ℝ) * (a - b * qi - c * qj - d * qk)) = 1 ∧
      (((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹ : ℝ) * (a - b * qi - c * qj - d * qk)) *
        quat a b c d = 1) ∧
    -- the ring of quaternions is a division ring, and it is not commutative
    (∃ D : DivisionRing ℍ[ℝ], D.toRing = (inferInstance : Ring ℍ[ℝ])) ∧
    ¬ ∀ p q : ℍ[ℝ], p * q = q * p := by
  have hconj : ∀ a b c d : ℝ,
      (a - b * qi - c * qj - d * qk : ℍ[ℝ]) = quat a (-b) (-c) (-d) := by
    intro a b c d
    simp only [quat, Quaternion.coe_neg, neg_mul, sub_eq_add_neg]
  obtain ⟨h1, h2, h3, h4, h5⟩ := rules
  obtain ⟨h6, h7⟩ := other_rules h1 h2 h5
  refine ⟨fun K W _ _ _ L M N O A A' B B' C C' h => desargues h, ⟨fun q => ?_, fun r q => ?_⟩,
    ⟨h1, h2, h3, h4, h5, h6, h7⟩, fun R _ i j k hi hj _ hji => other_rules hi hj hji, fun a b c d => ?_,
    fun a b c d h => ?_, ⟨inferInstance, rfl⟩, fun h => ?_⟩
  · refine ⟨(q.re, q.imI, q.imJ, q.imK), quat_eq _ _ _ _, ?_⟩
    rintro ⟨a, b, c, d⟩ rfl
    simp only [quat_eq]
  · exact Quaternion.coe_commutes r q
  · rw [hconj]
    exact (norm_mul a b c d).1
  · rw [hconj]
    exact ⟨sum_ne_zero h, inverse h⟩
  · have h8 := congrArg QuaternionAlgebra.imK (h qi qj)
    norm_num [qi, qj] at h8

end Arche.Developments.HalfOfGlass.Claim3
