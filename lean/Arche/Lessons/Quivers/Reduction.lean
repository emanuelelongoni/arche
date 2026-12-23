import Arche.Lessons.Quivers.Homology
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Order.WellFounded

/-! The reduction of the boundary matrix by column operations (`ring.quivers.barcode`, part (b)):
a reduced matrix can be reached, and each reduced matrix that is reached gives a basis of chains in
which each boundary is one basis vector or `0`. -/

namespace Arche.Lessons.Quivers.Reduction

open Finset Homology

universe u
variable {K : Type u} [Field K] {W : Type} [LinearOrder W] {N : ℕ}

/-- The stage `{σ 0, …, σ j}`. -/
def stage (σ : Fin N → Finset W) (j : Fin N) : Finset (Finset W) := (Iic j).image σ

/-- Different simplices, such that each stage is a simplicial complex. -/
structure Filtration (σ : Fin N → Finset W) : Prop where
  inj : Function.Injective σ
  cpx : ∀ j, IsComplex (stage σ j)

lemma mem_stage {σ : Fin N → Finset W} {j : Fin N} {t : Finset W} :
    t ∈ stage σ j ↔ ∃ i ≤ j, σ i = t := by simp [stage]

lemma stage_mono (σ : Fin N → Finset W) (i j : Fin N) (h : i ≤ j) : stage σ i ⊆ stage σ j :=
  image_subset_image (Iic_subset_Iic.2 h)

variable (K) in
/-- The matrix of the boundary map in the basis of the simplices. -/
noncomputable def bdMatrix (σ : Fin N → Finset W) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => bdS K (σ j) (σ i)

/-- `Reach M R`: one gets `R` from `M` by adding multiples of columns to later columns. -/
inductive Reach (M : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K → Prop
  | refl : Reach M M
  | step {R : Matrix (Fin N) (Fin N) K} (h : Reach M R) {j k : Fin N} (hjk : j < k) (c : K) :
      Reach M (R.updateCol k fun i => R i k + c * R i j)

/-- The last nonzero entry of the column `j` is in the row `i`. -/
def IsLow (R : Matrix (Fin N) (Fin N) K) (i j : Fin N) : Prop :=
  R i j ≠ 0 ∧ ∀ i', i < i' → R i' j = 0

/-- The last nonzero entries of different nonzero columns are in different rows. -/
def Reduced (R : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ i j k, IsLow R i j → IsLow R i k → j = k

lemma exists_low {R : Matrix (Fin N) (Fin N) K} {i j : Fin N} (h : R i j ≠ 0) :
    ∃ l, i ≤ l ∧ IsLow R l j := by
  classical
  let s := univ.filter fun i => R i j ≠ 0
  have hi : i ∈ s := by simp [s, h]
  refine ⟨s.max' ⟨i, hi⟩, s.le_max' _ hi, ?_, fun i' h' => ?_⟩
  · have := s.max'_mem ⟨i, hi⟩
    exact (mem_filter.1 this).2
  · by_contra h0
    exact absurd (s.le_max' i' (by simp [s, h0])) (not_le.2 h')

/-! ### Step 2: a reduced matrix can be reached -/

theorem exists_reduced (M : Matrix (Fin N) (Fin N) K) : ∃ R, Reach M R ∧ Reduced R := by
  classical
  -- the position of the last nonzero entry of a column, counted from `1`, and `0` for a zero column
  let p (R : Matrix (Fin N) (Fin N) K) (j : Fin N) : ℕ :=
    (univ.filter fun i => R i j ≠ 0).sup fun i => (i : ℕ) + 1
  suffices H : ∀ (n : ℕ) (R : Matrix (Fin N) (Fin N) K), Reach M R → ∑ j, p R j = n →
      ∃ R, Reach M R ∧ Reduced R from H _ M .refl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hR hn
    by_cases hr : Reduced R
    · exact ⟨R, hR, hr⟩
    have : ∃ i j k, IsLow R i j ∧ IsLow R i k ∧ j < k := by
      unfold Reduced at hr
      push Not at hr
      obtain ⟨i, j, k, h1, h2, h3⟩ := hr
      rcases lt_or_gt_of_ne h3 with h | h
      exacts [⟨i, j, k, h1, h2, h⟩, ⟨i, k, j, h2, h1, h⟩]
    obtain ⟨i, j, k, h1, h2, hjk⟩ := this
    let R' := R.updateCol k fun l => R l k + -(R i k / R i j) * R l j
    refine ih _ ?_ R' (hR.step hjk _) rfl
    rw [← hn]
    refine sum_lt_sum (fun l _ => ?_) ⟨k, mem_univ _, ?_⟩
    · by_cases hl : l = k
      · subst hl
        refine Finset.sup_le fun i' hi' => ?_
        have hi' : R' i' l ≠ 0 := (mem_filter.1 hi').2
        have h3 : i' ≤ i := by
          by_contra h3
          apply hi'
          simp [R', h1.2 i' (not_le.1 h3), h2.2 i' (not_le.1 h3)]
        have h4 : (i : ℕ) + 1 ≤ p R l := le_sup (f := fun i : Fin N => (i : ℕ) + 1)
          (mem_filter.2 ⟨mem_univ _, h2.1⟩)
        have : (i' : ℕ) ≤ i := h3
        omega
      · have : ∀ i, R' i l = R i l := fun i => Matrix.updateCol_ne hl
        simp only [p, this]
        exact le_rfl
    · have h4 : (i : ℕ) + 1 ≤ p R k := le_sup (f := fun i : Fin N => (i : ℕ) + 1)
        (mem_filter.2 ⟨mem_univ _, h2.1⟩)
      refine lt_of_lt_of_le ((Finset.sup_lt_iff (by simp)).2 fun i' hi' => ?_) h4
      have hi' : R' i' k ≠ 0 := (mem_filter.1 hi').2
      have h3 : i' < i := by
        by_contra h3
        apply hi'
        rcases (not_lt.1 h3).eq_or_lt with h3 | h3
        · subst h3
          have := h1.1
          simp only [R', Matrix.updateCol_self]
          field_simp
          ring
        · simp [R', h1.2 i' h3, h2.2 i' h3]
      have : (i' : ℕ) < i := h3
      omega

/-! ### Bases with leading simplices -/

variable {σ : Fin N → Finset W}

/-- A chain of the stage `i` that contains `σ i`. -/
def Lead (σ : Fin N → Finset W) (z : Finset W →₀ K) (i : Fin N) : Prop :=
  z ∈ Ch K (stage σ i) ∧ z (σ i) ≠ 0

lemma apply_eq_zero (hσ : Filtration σ) {z : Finset W →₀ K} {i l : Fin N}
    (hz : z ∈ Ch K (stage σ i)) (h : i < l) : z (σ l) = 0 := by
  by_contra h0
  have : σ l ∈ stage σ i := (Finsupp.mem_supported K z).1 hz (Finsupp.mem_support_iff.2 h0)
  obtain ⟨m, hm, e⟩ := mem_stage.1 this
  rw [hσ.inj e] at hm
  exact absurd hm (not_le.2 h)

lemma lead_indep (hσ : Filtration σ) {w : Fin N → Finset W →₀ K} (hw : ∀ i, Lead σ (w i) i)
    (c : Fin N → K) (hc : ∑ i, c i • w i = 0) : ∀ i, c i = 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have h1 := congrArg (fun z => z (σ i)) hc
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at h1
    rw [sum_eq_single i] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (hw i).2
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [apply_eq_zero hσ (hw l).1 h, mul_zero]
      · rw [ih l h, zero_mul]
    · simp

lemma lead_span {w : Fin N → Finset W →₀ K} (hw : ∀ i, Lead σ (w i) i)
    (k : Fin N) {y : Finset W →₀ K} (hy : y ∈ Ch K (stage σ k)) :
    ∃ c : Fin N → K, (∀ i, k < i → c i = 0) ∧ ∑ i, c i • w i = y := by
  classical
  suffices H : ∀ (m : ℕ) (y : Finset W →₀ K), (∀ t, y t ≠ 0 → ∃ i : Fin N, (i : ℕ) < m ∧ σ i = t) →
      ∃ c : Fin N → K, (∀ i : Fin N, m ≤ i → c i = 0) ∧ ∑ i, c i • w i = y by
    refine H (k + 1) y fun t ht => ?_
    obtain ⟨i, hi, e⟩ := mem_stage.1 ((Finsupp.mem_supported K y).1 hy (Finsupp.mem_support_iff.2 ht))
    exact ⟨i, Nat.lt_succ_of_le hi, e⟩
  intro m
  induction m with
  | zero =>
    intro y hy
    refine ⟨0, fun _ _ => rfl, ?_⟩
    have : y = 0 := by
      ext t
      by_contra h
      obtain ⟨i, hi, -⟩ := hy t h
      omega
    simp [this]
  | succ m ih =>
    intro y hy
    by_cases hm : m < N
    swap
    · obtain ⟨c, hc, e⟩ := ih y fun t ht => by
        obtain ⟨i, _, e⟩ := hy t ht
        exact ⟨i, by omega, e⟩
      exact ⟨c, fun i hi => hc i (by omega), e⟩
    let l : Fin N := ⟨m, hm⟩
    obtain ⟨c, hc, e⟩ := ih (y - (y (σ l) / w l (σ l)) • w l) fun t ht => by
      have hlt : ∃ i ≤ l, σ i = t := by
        by_cases h0 : y t = 0
        · have : w l t ≠ 0 := fun h => ht (by simp [h0, h])
          exact mem_stage.1 ((Finsupp.mem_supported K _).1 (hw l).1 (Finsupp.mem_support_iff.2 this))
        · obtain ⟨i, hi, e⟩ := hy t h0
          exact ⟨i, Nat.le_of_lt_succ hi, e⟩
      obtain ⟨i, hi, rfl⟩ := hlt
      refine ⟨i, lt_of_le_of_ne hi fun h => ht ?_, rfl⟩
      rw [show i = l from Fin.ext h]
      simp [(hw l).2]
    refine ⟨c + Pi.single l (y (σ l) / w l (σ l)), fun i hi => ?_, ?_⟩
    · have : i ≠ l := by rintro rfl; exact absurd hi (by simp [l])
      rw [Pi.add_apply, hc i (by omega), Pi.single_eq_of_ne this, add_zero]
    · simp only [Pi.add_apply, add_smul, sum_add_distrib, e]
      rw [sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (by simp),
        Pi.single_eq_same, sub_add_cancel]

/-- The chain with the coefficients in the column `j`. -/
noncomputable def col (σ : Fin N → Finset W) (R : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    Finset W →₀ K := ∑ i, R i j • Finsupp.single (σ i) 1

lemma col_apply (hσ : Filtration σ) (R : Matrix (Fin N) (Fin N) K) (i j : Fin N) :
    col σ R j (σ i) = R i j := by
  classical
  simp only [col, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [sum_eq_single i]
  · simp
  · intro l _ hl
    rw [Finsupp.single_eq_of_ne fun h => hl (hσ.inj h).symm, mul_zero]
  · simp

lemma col_lead (hσ : Filtration σ) {R : Matrix (Fin N) (Fin N) K} {i j : Fin N} (h : IsLow R i j) :
    Lead σ (col σ R j) i := by
  refine ⟨Submodule.sum_mem _ fun l _ => ?_, by rw [col_apply hσ]; exact h.1⟩
  by_cases hl : l ≤ i
  · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _ (mem_stage.2 ⟨l, hl, rfl⟩))
  · rw [h.2 l (not_le.1 hl), zero_smul]; exact Submodule.zero_mem _

/-- The columns of `U` in `R = ∂ U`: chains `u j` with the last simplex `σ j` whose boundaries are
the columns of `R`. -/
lemma exists_chains (hσ : Filtration σ) {R : Matrix (Fin N) (Fin N) K} (hR : Reach (bdMatrix K σ) R) :
    ∃ u : Fin N → Finset W →₀ K, (∀ j, Lead σ (u j) j) ∧ ∀ j, bd K (u j) = col σ R j := by
  classical
  induction hR with
  | refl =>
    have mem (j : Fin N) : Finsupp.single (σ j) (1 : K) ∈ Ch K (stage σ j) :=
      Finsupp.single_mem_supported K _ (mem_stage.2 ⟨j, le_rfl, rfl⟩)
    refine ⟨fun j => Finsupp.single (σ j) 1, fun j => ⟨mem j, by simp⟩, fun j => ?_⟩
    have h1 := bd_mem K (hσ.cpx j) (mem j)
    rw [bd_single] at h1 ⊢
    ext t
    by_cases ht : ∃ i, σ i = t
    · obtain ⟨i, rfl⟩ := ht
      rw [col_apply hσ]; rfl
    · have h2 : bdS K (σ j) t = 0 := by
        by_contra h0
        obtain ⟨i, -, e⟩ := mem_stage.1 ((Finsupp.mem_supported K _).1 h1
          (Finsupp.mem_support_iff.2 h0))
        exact ht ⟨i, e⟩
      rw [h2, col, _root_.sum_apply, sum_eq_zero]
      intro i _
      rw [_root_.smul_apply, Finsupp.single_eq_of_ne fun h => ht ⟨i, h.symm⟩, smul_zero]
  | @step R _ j k hjk c ih =>
    obtain ⟨u, hu, hb⟩ := ih
    refine ⟨Function.update u k (u k + c • u j), fun l => ?_, fun l => ?_⟩
    · by_cases hl : l = k
      · subst hl
        rw [Function.update_self]
        refine ⟨Submodule.add_mem _ (hu l).1
          (Submodule.smul_mem _ _ (Ch_mono (stage_mono σ _ _ hjk.le) (hu j).1)), ?_⟩
        rw [_root_.add_apply, _root_.smul_apply, apply_eq_zero hσ (hu j).1 hjk, smul_zero, add_zero]
        exact (hu l).2
      · rw [Function.update_of_ne hl]; exact hu l
    · by_cases hl : l = k
      · subst hl
        rw [Function.update_self, map_add, map_smul, hb, hb]
        simp only [col, Matrix.updateCol_self, smul_sum, ← sum_add_distrib, smul_smul, add_smul]
      · rw [Function.update_of_ne hl, hb]
        simp only [col, Matrix.updateCol_ne hl]

/-! ### Step 3: consequences for a reduced matrix -/

section Reduced

variable {R : Matrix (Fin N) (Fin N) K} {u : Fin N → Finset W →₀ K}

/-- The nonzero columns of a reduced matrix are linearly independent. -/
lemma col_indep (hσ : Filtration σ) (hr : Reduced R) (c : Fin N → K)
    (hc : ∑ k, c k • col σ R k = 0) : ∀ i k, IsLow R i k → c k = 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro k hk
    have h1 := congrArg (fun z => z (σ i)) hc
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply,
      col_apply hσ] at h1
    rw [sum_eq_single k] at h1
    · exact (mul_eq_zero.1 h1).resolve_right hk.1
    · intro l _ hl
      by_cases h0 : R i l = 0
      · rw [h0, mul_zero]
      · obtain ⟨i', hi', hl'⟩ := exists_low h0
        rcases hi'.eq_or_lt with e | h
        · subst e; exact absurd (hr _ _ _ hl' hk) hl
        · rw [ih i' h l hl', zero_mul]
    · simp

/-- If `i` is the row of the last nonzero entry of a column, the column `i` is `0`. -/
lemma col_low_zero (hσ : Filtration σ) (hr : Reduced R) (hu : ∀ j, Lead σ (u j) j)
    (hb : ∀ j, bd K (u j) = col σ R j) {i j : Fin N} (h : IsLow R i j) (l : Fin N) : R l i = 0 := by
  by_contra h0
  obtain ⟨m, -, hm⟩ := exists_low h0
  obtain ⟨c, hc, e⟩ := lead_span hu i (col_lead hσ h).1
  -- the boundary of the column `j` is `0`
  have h1 : ∑ k, c k • col σ R k = 0 := by
    have : bd K (∑ k, c k • u k) = 0 := by rw [e, ← hb, bd_bd]
    rw [map_sum] at this
    simpa only [map_smul, hb] using this
  have h2 := col_indep hσ hr c h1 m i hm
  -- but the coefficient of `u i` is not `0`
  have h3 := congrArg (fun z => z (σ i)) e
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, col_apply hσ] at h3
  refine h.1 (h3.symm.trans (sum_eq_zero fun k _ => ?_))
  rcases lt_trichotomy k i with hk | rfl | hk
  · rw [apply_eq_zero hσ (hu k).1 hk, mul_zero]
  · rw [h2, zero_mul]
  · rw [hc k hk, zero_mul]

/-- The last nonzero entry of the column `j` stands above the diagonal. -/
lemma low_lt (hσ : Filtration σ) (hr : Reduced R) (hu : ∀ j, Lead σ (u j) j)
    (hb : ∀ j, bd K (u j) = col σ R j) {i j : Fin N} (h : IsLow R i j) : i < j := by
  refine lt_of_le_of_ne ?_ ?_
  · have h1 := bd_mem K (hσ.cpx j) (hu j).1
    rw [hb] at h1
    by_contra h2
    exact h.1 (col_apply hσ R i j ▸ apply_eq_zero hσ h1 (not_le.1 h2))
  · rintro rfl
    exact h.1 (col_low_zero hσ hr hu hb h i)

/-- The new basis: `u i(j)` is replaced by the column `j`. In it the boundary map sends each member
to `0` or to another member. -/
lemma exists_basis (hσ : Filtration σ) (hr : Reduced R) (hu : ∀ j, Lead σ (u j) j)
    (hb : ∀ j, bd K (u j) = col σ R j) :
    ∃ w : Fin N → Finset W →₀ K, (∀ i, Lead σ (w i) i) ∧ (∀ i j, IsLow R i j → w i = bd K (u j)) ∧
      (∀ i, (∀ l, R l i = 0) → bd K (w i) = 0) ∧ ∀ i j, IsLow R i j → bd K (w j) = w i := by
  classical
  let w (i : Fin N) : Finset W →₀ K := if h : ∃ j, IsLow R i j then col σ R h.choose else u i
  have h1 {i j : Fin N} (h : IsLow R i j) : w i = col σ R j := by
    have h' : ∃ j, IsLow R i j := ⟨j, h⟩
    have : h'.choose = j := hr _ _ _ h'.choose_spec h
    simp only [w, dite_eq_left h', this]
  have h2 {i : Fin N} (h : ¬ ∃ j, IsLow R i j) : w i = u i := dite_eq_right h
  refine ⟨w, fun i => ?_, fun i j h => by rw [h1 h, hb], fun i hi => ?_, fun i j h => ?_⟩
  · by_cases h : ∃ j, IsLow R i j
    · obtain ⟨j, hj⟩ := h
      rw [h1 hj]; exact col_lead hσ hj
    · rw [h2 h]; exact hu i
  · by_cases h : ∃ j, IsLow R i j
    · obtain ⟨j, hj⟩ := h
      rw [h1 hj, ← hb, bd_bd]
    · rw [h2 h, hb, col]
      exact sum_eq_zero fun l _ => by rw [hi l, zero_smul]
  · rw [h2 fun ⟨k, hk⟩ => h.1 (col_low_zero hσ hr hu hb hk i), hb, h1 h]

end Reduced

end Arche.Lessons.Quivers.Reduction
