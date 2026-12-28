import Mathlib
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
Certificates for claims of the inquiry on the singular value decomposition (batch P3082B13).
-/

namespace Arche.Lessons.Claims.P3082B13

open Matrix Real

/-- `no-one-sided-corner`: every part of a table of signs with orthogonal rows has a small sum. -/
theorem no_one_sided_corner (n : ℕ) (_hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : ∀ i k, i ≠ k → ∑ j, H i j * H k j = 0)
    (I J : Finset (Fin n)) :
    |∑ i ∈ I, ∑ j ∈ J, H i j| ≤ √((n : ℝ) * I.card * J.card) := by
  set r : Fin n → ℝ := fun j => ∑ i ∈ I, H i j with hr
  have hself : ∀ i, ∑ j, H i j * H i j = (n : ℝ) := by
    intro i
    have : ∀ j, H i j * H i j = 1 := fun j => by rcases hpm i j with h | h <;> rw [h] <;> norm_num
    simp [this]
  have hr2 : ∑ j, r j ^ 2 = (n : ℝ) * I.card := by
    have h1 : ∑ j, r j ^ 2 = ∑ i ∈ I, ∑ k ∈ I, ∑ j, H i j * H k j := by
      simp only [hr, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    have h2 : ∀ i ∈ I, ∑ k ∈ I, ∑ j, H i j * H k j = (n : ℝ) := by
      intro i hi
      rw [Finset.sum_eq_single_of_mem i hi (fun k _ hk => horth i k (Ne.symm hk)), hself]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hswap : ∑ i ∈ I, ∑ j ∈ J, H i j = ∑ j ∈ J, r j := Finset.sum_comm
  rw [hswap]
  apply Real.abs_le_sqrt
  calc (∑ j ∈ J, r j) ^ 2 ≤ (J.card : ℝ) * ∑ j ∈ J, r j ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (J.card : ℝ) * ∑ j, r j ^ 2 := by
        gcongr
        exact Finset.subset_univ J
    _ = (n : ℝ) * I.card * J.card := by rw [hr2]; ring

/-- The largest singular value bounds the length of an image. -/
lemma norm_le_sv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin A x‖ ≤ (toEuclideanLin A).singularValues 0 * ‖x‖ := by
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact (LinearMap.toContinuousLinearMap (toEuclideanLin A)).le_opNorm x

lemma norm_sq_image {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin A x‖ ^ 2 = ∑ i, (∑ j, A i j * x j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- `signs-are-at-least-this-long`: the largest singular value of a table of signs is at least
`√n`, with equality exactly if the rows are pairwise orthogonal. -/
theorem signs_are_at_least_this_long (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1) :
    √(n : ℝ) ≤ (toEuclideanLin A).singularValues 0 ∧
      ((toEuclideanLin A).singularValues 0 = √(n : ℝ) ↔
        ∀ i k, i ≠ k → ∑ j, A i j * A k j = 0) := by
  set s := (toEuclideanLin A).singularValues 0 with hs
  have hs0 : 0 ≤ s := LinearMap.singularValues_nonneg _ _
  have hsq : ∀ i j, A i j ^ 2 = 1 := fun i j => by
    rcases hpm i j with h | h <;> rw [h] <;> norm_num
  have hself : ∀ i, ∑ j, A i j * A i j = (n : ℝ) := by
    intro i
    simp [← sq, hsq]
  have hlow : √(n : ℝ) ≤ s := by
    have j : Fin n := ⟨0, hn⟩
    have h := norm_le_sv A (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one, ← hs] at h
    have h2 : ‖toEuclideanLin A (EuclideanSpace.single j 1)‖ = √(n : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_image]
      congr 1
      have : ∀ i, ∑ k, A i k * (EuclideanSpace.single j (1 : ℝ)) k = A i j := by
        intro i
        simp [PiLp.single_apply]
      simp only [this, hsq]
      simp
    rwa [h2] at h
  refine ⟨hlow, ?_, ?_⟩
  · intro heq i k hik
    set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => A i j) with hx
    have hxj : ∀ j, x j = A i j := fun j => rfl
    have hxn : ‖x‖ ^ 2 = (n : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [hxj, hsq]
    have h := norm_le_sv A x
    have h2 : ‖toEuclideanLin A x‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, ← hs, heq, Real.sq_sqrt (Nat.cast_nonneg n), hxn] at this
      rw [sq (n : ℝ)]
      exact this
    rw [norm_sq_image] at h2
    simp only [hxj] at h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hself i] at h2
    have h3 : ∑ l ∈ Finset.univ.erase i, (∑ j, A l j * A i j) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 k
      (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ _⟩)
    have h5 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
    rw [← h5]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro horth
    have hAAt : A * Aᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i k
      rw [Matrix.mul_apply]
      by_cases hik : i = k
      · subst hik
        simp [hself i]
      · simpa [one_apply_ne hik] using horth i k hik
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1 : A * ((n : ℝ)⁻¹ • Aᵀ) = 1 := by
      rw [Matrix.mul_smul, hAAt, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    have h2 := mul_eq_one_comm.1 h1
    have hAtA : Aᵀ * A = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← h2, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin n), ‖toEuclideanLin A x‖ ≤ √(n : ℝ) * ‖x‖ := by
      intro x
      have e : ‖toEuclideanLin A x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
        have a : ‖toEuclideanLin A x‖ ^ 2 = (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := by
          rw [norm_sq_image]
          simp only [dotProduct, mulVec, sq]
        have b : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [dotProduct, sq]
        rw [a, b, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hAtA, smul_mulVec,
          one_mulVec, smul_dotProduct, smul_eq_mul]
      have := Real.sqrt_le_sqrt e.le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (norm_nonneg _)] at this
    refine le_antisymm ?_ hlow
    rw [hs, ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hnorm

section Plane

open Configuration Configuration.ProjectivePlane
open scoped Classical

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

lemma card_through (p : P) :
    (Finset.univ.filter fun l : L => p ∈ l).card = order P L + 1 := by
  rw [← lineCount_eq L p, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_on (l : L) :
    (Finset.univ.filter fun p : P => p ∈ l).card = order P L + 1 := by
  rw [← pointCount_eq P l, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Fintype P] in
lemma card_joining (p p' : P) (h : p ≠ p') :
    (Finset.univ.filter fun l : L => p ∈ l ∧ p' ∈ l).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨HasLines.mkLine h, ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hm := HasLines.mkLine_ax (L := L) h
  constructor
  · rintro ⟨h1, h2⟩
    exact ((Nondegenerate.eq_or_eq h1 h2 hm.1 hm.2).resolve_left h)
  · rintro rfl
    exact hm

/-- A vector with sum `0` is stretched by exactly `√q`. -/
lemma stretch (x : P → ℝ) (hx : ∑ p, x p = 0) :
    ∑ l : L, (∑ p, if p ∈ l then x p else 0) ^ 2 = (order P L : ℝ) * ∑ p, x p ^ 2 := by
  have hc : ∀ p p' : P, (∑ l : L, (if p ∈ l then x p else 0) * (if p' ∈ l then x p' else 0))
      = x p * x p' + (if p = p' then (order P L : ℝ) * x p ^ 2 else 0) := by
    intro p p'
    have h1 : (∑ l : L, (if p ∈ l then x p else 0) * (if p' ∈ l then x p' else 0))
        = ((Finset.univ.filter fun l : L => p ∈ l ∧ p' ∈ l).card : ℝ) * (x p * x p') := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases a : p ∈ l <;> by_cases b : p' ∈ l <;> simp [a, b]
    rw [h1]
    by_cases h : p = p'
    · subst h
      simp only [and_self, ite_true]
      rw [card_through]
      push_cast
      ring
    · rw [card_joining p p' h, ite_eq_right h]
      simp
  have : ∑ l : L, (∑ p, if p ∈ l then x p else 0) ^ 2
      = ∑ p, ∑ p', ∑ l : L, (if p ∈ l then x p else 0) * (if p' ∈ l then x p' else 0) := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [this]
  simp only [hc, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul_sum, hx, mul_zero, zero_add, Finset.mul_sum]

/-- `points-on-lines`: in a finite projective plane of order `q` the number of incidences between
`a` points and `b` lines differs from `(q+1)ab/N` by at most `√(qab)`. -/
theorem points_on_lines (q N : ℕ) (hq : order P L = q) (hN : N = q ^ 2 + q + 1)
    (S : Finset P) (T : Finset L) :
    |(((S ×ˢ T).filter fun z : P × L => z.1 ∈ z.2).card : ℝ)
        - ((q : ℝ) + 1) / N * S.card * T.card| ≤ √((q : ℝ) * S.card * T.card) := by
  have hcard : Fintype.card P = N := by rw [card_points P L, hq, hN]
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  set c : ℝ := (S.card : ℝ) / N with hc
  set x : P → ℝ := fun p => (if p ∈ S then 1 else 0) - c with hxdef
  have hind : ∑ p : P, (if p ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [Finset.sum_boole, Finset.filter_univ_mem]
  have hx : ∑ p, x p = 0 := by
    simp only [hxdef, Finset.sum_sub_distrib, hind, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, hc]
    field_simp
    ring
  have hx2 : ∑ p, x p ^ 2 ≤ (S.card : ℝ) := by
    have e : ∀ p, x p ^ 2 = (if p ∈ S then (1 : ℝ) else 0) - 2 * c * (if p ∈ S then 1 else 0)
        + c ^ 2 := by
      intro p
      simp only [hxdef]
      split <;> ring
    have : ∑ p, x p ^ 2 = (S.card : ℝ) - (S.card : ℝ) ^ 2 / N := by
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hind,
        Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hc]
      field_simp
      ring
    rw [this]
    have : 0 ≤ (S.card : ℝ) ^ 2 / N := by positivity
    linarith
  set y : L → ℝ := fun l => ∑ p, if p ∈ l then x p else 0 with hy
  have hI : (((S ×ˢ T).filter fun z : P × L => z.1 ∈ z.2).card : ℝ)
      = ∑ l ∈ T, ∑ p : P, if p ∈ l then (if p ∈ S then (1 : ℝ) else 0) else 0 := by
    rw [← Finset.sum_boole, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun p hp => by simp [hp]
    · intro p _ hp
      simp [hp]
  have hline : ∀ l : L, y l = (∑ p : P, if p ∈ l then (if p ∈ S then (1 : ℝ) else 0) else 0)
      - c * ((q : ℝ) + 1) := by
    intro l
    have h1 : ∑ p : P, (if p ∈ l then c else 0) = c * ((q : ℝ) + 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, card_on, hq, nsmul_eq_mul]
      push_cast
      ring
    rw [← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hxdef]
    split <;> simp
  have hdiff : (((S ×ˢ T).filter fun z : P × L => z.1 ∈ z.2).card : ℝ)
        - ((q : ℝ) + 1) / N * S.card * T.card = ∑ l ∈ T, y l := by
    rw [hI, Finset.sum_congr rfl fun l _ => hline l, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hc]
    ring
  rw [hdiff]
  apply Real.abs_le_sqrt
  have hall : ∑ l : L, y l ^ 2 = (q : ℝ) * ∑ p, x p ^ 2 := by
    rw [← hq]
    exact stretch x hx
  calc (∑ l ∈ T, y l) ^ 2 ≤ (T.card : ℝ) * ∑ l ∈ T, y l ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (T.card : ℝ) * ∑ l, y l ^ 2 := by
        gcongr
        exact Finset.subset_univ T
    _ ≤ (T.card : ℝ) * ((q : ℝ) * S.card) := by
        rw [hall]
        gcongr
    _ = (q : ℝ) * S.card * T.card := by ring

/-- `they-must-meet`: in a projective plane of order `31` any `173` points and `173` lines
contain an incident pair. -/
theorem they_must_meet (hq : order P L = 31) (S : Finset P) (T : Finset L)
    (hS : S.card = 173) (hT : T.card = 173) : ∃ p ∈ S, ∃ l ∈ T, p ∈ l := by
  by_contra h
  have h0 : ((S ×ˢ T).filter fun z : P × L => z.1 ∈ z.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨p, l⟩ hz hm
    rw [Finset.mem_product] at hz
    exact h ⟨p, hz.1, l, hz.2, hm⟩
  have key := points_on_lines 31 993 hq (by norm_num) S T
  rw [h0, hS, hT] at key
  have hlt : √((31 : ℕ) * (173 : ℕ) * (173 : ℕ) : ℝ) < ((31 : ℕ) + 1 : ℝ) / (993 : ℕ)
      * (173 : ℕ) * (173 : ℕ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg] at key
  exact absurd (lt_of_le_of_lt ((le_abs_self _).trans key) hlt) (lt_irrefl _)

end Plane

/-- `plans-win-three-of-four`: the sum of the four products is `2` or `-2`. -/
theorem plans_win_three_of_four (a₁ a₂ b₁ b₂ : ℤ) (ha₁ : a₁ = 1 ∨ a₁ = -1)
    (ha₂ : a₂ = 1 ∨ a₂ = -1) (hb₁ : b₁ = 1 ∨ b₁ = -1) (hb₂ : b₂ = 1 ∨ b₂ = -1) :
    a₁ * b₁ + a₁ * b₂ + a₂ * b₁ - a₂ * b₂ = 2 ∨
      a₁ * b₁ + a₁ * b₂ + a₂ * b₁ - a₂ * b₂ = -2 := by
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
    rcases hb₂ with rfl | rfl <;> decide

open scoped RealInnerProductSpace in
/-- `four-arrows`: the bound `2√2` for unit vectors, reached in the plane. -/
theorem four_arrows :
    (∀ (d : ℕ), 1 ≤ d → ∀ x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      ‖x₁‖ = 1 → ‖x₂‖ = 1 → ‖y₁‖ = 1 → ‖y₂‖ = 1 →
      ⟪x₁, y₁⟫ + ⟪x₁, y₂⟫ + ⟪x₂, y₁⟫ - ⟪x₂, y₂⟫ ≤ 2 * √2) ∧
    (∃ x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
      ‖x₁‖ = 1 ∧ ‖x₂‖ = 1 ∧ ‖y₁‖ = 1 ∧ ‖y₂‖ = 1 ∧
      ⟪x₁, y₁⟫ + ⟪x₁, y₂⟫ + ⟪x₂, y₁⟫ - ⟪x₂, y₂⟫ = 2 * √2) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · intro d _ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    have a : ⟪x₁, y₁ + y₂⟫ ≤ ‖y₁ + y₂‖ := by
      simpa [hx₁] using real_inner_le_norm x₁ (y₁ + y₂)
    have b : ⟪x₂, y₁ - y₂⟫ ≤ ‖y₁ - y₂‖ := by
      simpa [hx₂] using real_inner_le_norm x₂ (y₁ - y₂)
    have p := parallelogram_law_with_norm ℝ y₁ y₂
    rw [hy₁, hy₂] at p
    rw [inner_add_right] at a
    rw [inner_sub_right] at b
    have : ‖y₁ + y₂‖ + ‖y₁ - y₂‖ ≤ 2 * √2 := by
      nlinarith [sq_nonneg (‖y₁ + y₂‖ - ‖y₁ - y₂‖), Real.sqrt_nonneg 2, norm_nonneg (y₁ + y₂),
        norm_nonneg (y₁ - y₂)]
    linarith
  · have hn : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ^ 2 + v 1 ^ 2 = 1 → ‖v‖ = 1 := by
      intro v hv
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [hv]
    have hr : (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = (1 : ℝ) := by
      rw [div_pow, h2]
      norm_num
    refine ⟨!₂[√2 / 2, √2 / 2], !₂[√2 / 2, -(√2 / 2)], !₂[1, 0], !₂[0, 1],
      hn _ ?_, hn _ ?_, hn _ ?_, hn _ ?_, ?_⟩
    · simpa using hr
    · simpa using hr
    · simp
    · simp
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
      ring

/-- The sign belonging to the toss of a coin. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sum_sg_mul {n : ℕ} (j k : Fin n) :
    ∑ e : Fin n → Bool, sg (e j) * sg (e k) = if j = k then (2 : ℝ) ^ n else 0 := by
  split
  · rename_i h
    subst h
    have : ∀ b, sg b * sg b = 1 := fun b => by cases b <;> norm_num [sg]
    simp [this]
  · rename_i h
    refine Finset.sum_involution (fun e _ => Function.update e j (!e j)) ?_ ?_ (by simp) ?_
    · intro e _
      rw [Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases e j <;> cases hk : e k <;> simp [sg]
    · intro e _ _ he
      have := congrFun he j
      simp at this
    · intro e _
      simp

/-- `corners-of-the-cube`: the greatest length of the image of a corner of the cube lies between
`√S` and `s₁√n`. -/
theorem corners_of_the_cube (m n : ℕ) (_hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (S : ℝ)
    (hS : S = ∑ i, ∑ j, A i j ^ 2) :
    ∃ M : ℝ,
      IsGreatest {t : ℝ | ∃ e : EuclideanSpace ℝ (Fin n),
        (∀ j, e j = 1 ∨ e j = -1) ∧ t = ‖toEuclideanLin A e‖} M ∧
      √S ≤ M ∧ M ≤ (toEuclideanLin A).singularValues 0 * √(n : ℝ) := by
  set v : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) := fun e => WithLp.toLp 2 (fun j => sg (e j))
    with hv
  have hvj : ∀ e j, v e j = sg (e j) := fun _ _ => rfl
  obtain ⟨e₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun e => ‖toEuclideanLin A (v e)‖) Finset.univ_nonempty
  have hsum : ∑ e : Fin n → Bool, ‖toEuclideanLin A (v e)‖ ^ 2 = (2 : ℝ) ^ n * S := by
    simp only [norm_sq_image, hvj]
    rw [Finset.sum_comm, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ e : Fin n → Bool, (∑ j, A i j * sg (e j)) ^ 2
        = ∑ j, ∑ k, A i j * A i k * ∑ e : Fin n → Bool, sg (e j) * sg (e k) := by
      simp only [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => by ring
    rw [h1]
    simp only [sum_sg_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle : S ≤ ‖toEuclideanLin A (v e₀)‖ ^ 2 := by
    have h : ∑ e : Fin n → Bool, ‖toEuclideanLin A (v e)‖ ^ 2
        ≤ ∑ _e : Fin n → Bool, ‖toEuclideanLin A (v e₀)‖ ^ 2 :=
      Finset.sum_le_sum fun e he => pow_le_pow_left₀ (norm_nonneg _) (hmax e he) 2
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    exact le_of_mul_le_mul_left h (by positivity)
  have hpm : ∀ e j, v e j = 1 ∨ v e j = -1 := by
    intro e j
    rw [hvj]
    cases e j <;> simp [sg]
  refine ⟨‖toEuclideanLin A (v e₀)‖, ⟨⟨v e₀, hpm e₀, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro t ⟨e, he, rfl⟩
    have : e = v (fun j => decide (e j = 1)) := by
      ext j
      rw [hvj]
      rcases he j with h | h
      · simp [sg, h]
      · rw [h]
        norm_num [sg]
    rw [this]
    exact hmax _ (Finset.mem_univ _)
  · have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  · have h := norm_le_sv A (v e₀)
    have hnv : ‖v e₀‖ = √(n : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      congr 1
      have : ∀ j, v e₀ j ^ 2 = 1 := fun j => by
        rcases hpm e₀ j with h | h <;> rw [h] <;> norm_num
      simp [this]
    rwa [hnv] at h

section Line

open MeasureTheory intervalIntegral

lemma measurable_sign : Measurable Real.sign := by
  have : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := rfl
  rw [this]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- The product of the signs, after turning the plane. -/
noncomputable def F (θ t : ℝ) : ℝ := Real.sign (cos t) * Real.sign (cos (t - θ))

lemma F_int (θ a b : ℝ) : IntervalIntegrable (F θ) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact ((measurable_sign.comp Real.measurable_cos).mul (measurable_sign.comp
      (Real.measurable_cos.comp (measurable_id.sub_const θ)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    have h : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r => by
      rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num
    simp only [F, Real.norm_eq_abs, abs_mul]
    calc |Real.sign (cos t)| * |Real.sign (cos (t - θ))| ≤ 1 * 1 :=
          mul_le_mul (h _) (h _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma F_periodic (θ : ℝ) : Function.Periodic (F θ) (2 * π) := by
  intro t
  simp only [F]
  rw [Real.cos_add_two_pi, show t + 2 * π - θ = (t - θ) + 2 * π by ring, Real.cos_add_two_pi]

lemma integral_const_on (θ a b c : ℝ) (hab : a ≤ b) (h : ∀ t ∈ Set.Ioo a b, F θ t = c) :
    ∫ t in a..b, F θ t = c * (b - a) := by
  have : ∫ t in a..b, F θ t = ∫ _t in a..b, c := by
    refine integral_congr_ae ?_
    have hb : ∀ᵐ t : ℝ ∂volume, t ≠ b := by
      simp [ae_iff]
    filter_upwards [hb] with t ht htm
    rw [Set.uIoc_of_le hab] at htm
    exact h t ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩
  rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma cos_neg_of (t : ℝ) (h1 : π / 2 < t) (h2 : t < 3 * π / 2) : cos t < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)

lemma F_integral (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ∫ t in (0 : ℝ)..(2 * π), F θ t = 2 * π - 4 * θ := by
  have hπ := Real.pi_pos
  have shift := (F_periodic θ).intervalIntegral_add_eq 0 (-(π / 2))
  rw [zero_add] at shift
  rw [shift]
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  rw [e, ← integral_add_adjacent_intervals (F_int θ (-(π / 2)) (θ - π / 2)) (F_int θ _ _),
    ← integral_add_adjacent_intervals (F_int θ (θ - π / 2) (π / 2)) (F_int θ _ _),
    ← integral_add_adjacent_intervals (F_int θ (π / 2) (θ + π / 2)) (F_int θ _ _)]
  have pos : ∀ u, -(π / 2) < u → u < π / 2 → Real.sign (cos u) = 1 := fun u a b =>
    Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ⟨a, b⟩)
  have neg : ∀ u, π / 2 < u → u < 3 * π / 2 → Real.sign (cos u) = -1 := fun u a b =>
    Real.sign_of_neg (cos_neg_of u a b)
  have neg' : ∀ u, -(3 * π / 2) < u → u < -(π / 2) → Real.sign (cos u) = -1 := by
    intro u a b
    rw [← Real.cos_neg]
    exact neg _ (by linarith) (by linarith)
  rw [integral_const_on θ (-(π / 2)) (θ - π / 2) (-1) (by linarith) (fun t ht => by
      obtain ⟨a, b⟩ := ht
      simp only [F]
      rw [pos t a (by linarith), neg' (t - θ) (by linarith) (by linarith)]
      ring),
    integral_const_on θ (θ - π / 2) (π / 2) 1 (by linarith) (fun t ht => by
      obtain ⟨a, b⟩ := ht
      simp only [F]
      rw [pos t (by linarith) b, pos (t - θ) (by linarith) (by linarith)]
      ring),
    integral_const_on θ (π / 2) (θ + π / 2) (-1) (by linarith) (fun t ht => by
      obtain ⟨a, b⟩ := ht
      simp only [F]
      rw [neg t a (by linarith), pos (t - θ) (by linarith) (by linarith)]
      ring),
    integral_const_on θ (θ + π / 2) (3 * π / 2) 1 (by linarith) (fun t ht => by
      obtain ⟨a, b⟩ := ht
      simp only [F]
      rw [neg t (by linarith) b, neg (t - θ) (by linarith) (by linarith)]
      ring)]
  ring

lemma unit_angle (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
    ∃ α : ℝ, x 0 = cos α ∧ x 1 = sin α := by
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have h : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h2 : ‖x‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h2
    simp only [hz]
    rw [← sq, ← sq, h2, Real.sqrt_one]
  have e := Complex.norm_mul_exp_arg_mul_I z
  rw [h, Complex.ofReal_one, one_mul] at e
  refine ⟨z.arg, ?_, ?_⟩
  · have := congrArg Complex.re e
    rw [Complex.exp_ofReal_mul_I_re] at this
    exact this.symm
  · have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact this.symm

open scoped RealInnerProductSpace in
/-- `random-line`: the mean of the product of the signs is `1 - 2θ/π`. The random unit vector is
`(cos t, sin t)` with `t` uniform on `[0, 2π]`. -/
theorem random_line (x y : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (θ : ℝ)
    (hθ : θ ∈ Set.Icc 0 π) (hangle : InnerProductGeometry.angle x y = θ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
        Real.sign ⟪!₂[cos t, sin t], x⟫ * Real.sign ⟪!₂[cos t, sin t], y⟫
      = 1 - 2 * θ / π := by
  obtain ⟨α, hα0, hα1⟩ := unit_angle x hx
  obtain ⟨β, hβ0, hβ1⟩ := unit_angle y hy
  have hinner : ∀ (z : EuclideanSpace ℝ (Fin 2)) (γ t : ℝ), z 0 = cos γ → z 1 = sin γ →
      ⟪!₂[cos t, sin t], z⟫ = cos (t - γ) := by
    intro z γ t h0 h1
    rw [Real.cos_sub]
    simp [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
    ring
  have hcos : cos (β - α) = cos θ := by
    rw [← hangle, InnerProductGeometry.cos_angle, hx, hy, mul_one, div_one, Real.cos_sub]
    simp [PiLp.inner_apply, Fin.sum_univ_two, hα0, hα1, hβ0, hβ1]
  have hI : ∫ t in (0 : ℝ)..(2 * π),
        Real.sign ⟪!₂[cos t, sin t], x⟫ * Real.sign ⟪!₂[cos t, sin t], y⟫
      = ∫ t in (0 : ℝ)..(2 * π), F (β - α) t := by
    have h1 : ∀ t, Real.sign ⟪!₂[cos t, sin t], x⟫ * Real.sign ⟪!₂[cos t, sin t], y⟫
        = F (β - α) (t - α) := by
      intro t
      rw [hinner x α t hα0 hα1, hinner y β t hβ0 hβ1]
      simp only [F]
      rw [show t - α - (β - α) = t - β by ring]
    simp only [h1]
    rw [intervalIntegral.integral_comp_sub_right (F (β - α)) α]
    have := (F_periodic (β - α)).intervalIntegral_add_eq (-α) 0
    rw [zero_add, show -α + 2 * π = 2 * π - α by ring] at this
    rw [zero_sub]
    exact this
  have hJ : ∫ t in (0 : ℝ)..(2 * π), F (β - α) t = ∫ t in (0 : ℝ)..(2 * π), F θ t := by
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 hcos
    have per : ∀ u : ℝ, cos (u + k * (2 * π)) = cos u := fun u => Real.cos_add_int_mul_two_pi u k
    rcases hk with hk | hk
    · have : F (β - α) = F θ := by
        funext t
        simp only [F]
        rw [show t - θ = (t - (β - α)) + ((-k : ℤ) : ℝ) * (2 * π) by rw [hk]; push_cast; ring,
          Real.cos_add_int_mul_two_pi]
      rw [this]
    · have : F (β - α) = fun t => F θ (-t) := by
        funext t
        simp only [F, Real.cos_neg]
        rw [show -t - θ = -((t - (β - α)) + k * (2 * π)) by rw [hk]; ring, Real.cos_neg, per]
      rw [this, intervalIntegral.integral_comp_neg, neg_zero]
      have := (F_periodic θ).intervalIntegral_add_eq (-(2 * π)) 0
      rwa [zero_add, neg_add_cancel] at this
  rw [hI, hJ, F_integral θ hθ.1 hθ.2]
  have hπ := Real.pi_ne_zero
  field_simp
  ring

end Line

end Arche.Lessons.Claims.P3082B13
