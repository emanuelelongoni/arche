import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.linearise.determinant.percents-add`, stated in the problem
"Where nothing begins to change". The derivative is taken in the space of matrices with its usual
topology, which every norm gives. The derivative itself is Mathlib's derivative of a multilinear map.
-/

open Matrix Finset Module Submodule

variable {n : ℕ}

/-- The sum over `j` of the determinant of `A` with the `j`-th column replaced by that of `H`. -/
noncomputable def D (A H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ j, (A.updateCol j (H.col j)).det

/-- The determinant as a function of the `n` rows, linear in each. -/
noncomputable def rows (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
  { (detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap with
    cont := Continuous.matrix_det (A := fun M : Matrix (Fin n) (Fin n) ℝ => M) continuous_id }

/-- Exchanging rows and columns. -/
noncomputable def flip (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → Fin n → ℝ) :=
  ⟨(transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap, continuous_id.matrix_transpose⟩

open scoped Matrix.Norms.Elementwise in
theorem derivative (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => X.det) L A ∧ ∀ H, L H = D A H := by
  refine ⟨_, (HasFDerivAt.comp A (f := flip n) ((rows n).hasFDerivAt (flip n A))
    (flip n).hasFDerivAt).congr_of_eventuallyEq
    (.of_forall fun X => (det_transpose X).symm), fun H => ?_⟩
  change (rows n).linearDeriv (flip n A) (flip n H) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [← det_transpose, ← updateRow_transpose]
  rfl

/-- If `n - 1` columns, all but the `j`-th, are independent, a new `j`-th column can be chosen such
that the determinant is not `0`. -/
theorem exists_col {A : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (h : LinearIndepOn ℝ A.col {j}ᶜ) : ∃ v, (A.updateCol j v).det ≠ 0 := by
  have small : span ℝ (A.col '' {j}ᶜ) ≠ ⊤ := by
    intro top
    have le := finrank_span_finset_le_card (R := ℝ) (({j}ᶜ : Finset (Fin n)).image A.col)
    rw [coe_image, coe_compl, coe_singleton, Set.finrank, top, finrank_top, finrank_fin_fun] at le
    have := le.trans card_image_le
    rw [card_compl, card_singleton, Fintype.card_fin] at this
    have := j.pos
    omega
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 small)
  refine ⟨v, ?_⟩
  set B := A.updateCol j v
  have same : Set.EqOn A.col B.col {j}ᶜ := fun i hi => by
    ext k
    exact (updateCol_ne hi).symm
  have hj : B.col j = v := by
    ext k
    exact updateCol_self
  have all : LinearIndepOn ℝ B.col (insert j {j}ᶜ) :=
    (h.congr same).insert (by rw [hj, ← same.image_eq]; exact hv)
  have univ : insert j ({j}ᶜ : Set (Fin n)) = Set.univ := by
    ext i
    simp [em]
  rw [univ, linearIndepOn_univ_iff] at all
  exact ((isUnit_iff_isUnit_det B).1 (linearIndependent_col_iff_isUnit.1 all)).ne_zero

/-- Of `n ≥ 1` columns that span at least `n - 1` dimensions, all but one are independent. -/
theorem exists_place {A : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n) (h : n ≤ A.rank + 1) :
    ∃ j, LinearIndepOn ℝ A.col {j}ᶜ := by
  classical
  obtain ⟨s, -, hs, hi⟩ := exists_linearIndepOn_extension (K := ℝ) (v := A.col)
    (linearIndepOn_empty ℝ A.col) (Set.subset_univ ∅)
  have card : A.rank ≤ s.toFinset.card := by
    rw [← finrank_span_range_col]
    have le : span ℝ (Set.range A.col) ≤ span ℝ (s.toFinset.image A.col : Set (Fin n → ℝ)) := by
      rw [span_le, ← Set.image_univ, coe_image, Set.coe_toFinset]
      exact hi.1
    exact (finrank_mono le).trans ((finrank_span_finset_le_card _).trans card_image_le)
  have few : s.toFinsetᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := card_le_one_iff_subset_singleton.1 few
  refine ⟨j, hi.2.mono fun i hi => ?_⟩
  by_contra his
  exact hi (mem_singleton.1 (hj (by simpa using his)))

/-- The derivative vanishes exactly if the columns span at most `n - 2` dimensions. -/
theorem zero_iff (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ H, D A H = 0) ↔ 2 ≤ n ∧ A.rank ≤ n - 2 := by
  constructor
  · intro zero
    by_contra no
    obtain ⟨j, hj⟩ := exists_place (A := A) hn (by omega)
    obtain ⟨v, hv⟩ := exists_col hj
    have h := zero ((0 : Matrix (Fin n) (Fin n) ℝ).updateCol j v)
    rw [D, sum_eq_single j] at h
    · apply hv
      convert h
      ext k
      exact updateCol_self.symm
    · intro i _ hi
      refine det_eq_zero_of_column_eq_zero i fun k => ?_
      rw [updateCol_self]
      exact updateCol_ne hi
    · exact fun h => absurd (mem_univ j) h
  · rintro ⟨h2, hr⟩ H
    refine sum_eq_zero fun j _ => ?_
    by_contra hd
    set B := A.updateCol j (H.col j)
    have ind : LinearIndependent ℝ B.col :=
      linearIndependent_col_iff_isUnit.2 ((isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hd))
    -- the other `n - 1` columns of `A` would be independent
    have others : LinearIndependent ℝ fun i : {i // i ≠ j} => A.col i := by
      convert ind.comp _ (Subtype.val_injective (p := (· ≠ j))) using 1
      ext i k
      exact (updateCol_ne i.2).symm
    have card := finrank_span_eq_card others
    have le : span ℝ (Set.range fun i : {i // i ≠ j} => A.col i) ≤ span ℝ (Set.range A.col) :=
      span_mono (Set.range_comp_subset_range Subtype.val A.col)
    have := finrank_mono le
    rw [finrank_span_range_col, card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique] at this
    omega

/-- The claim `m6`. -/
theorem certificate :
    -- the derivative at `A`, and where it is the zero map
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => X.det) L A ∧
      (∀ H, L H = ∑ j, (A.updateCol j (H.col j)).det) ∧
      (L = 0 ↔ 2 ≤ n ∧ A.rank ≤ n - 2)) ∧
    -- for `n = 2`
    ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ),
      HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ => X.det) L A → (L = 0 ↔ A = 0) := by
  have general (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
      ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => X.det) L A ∧
      (∀ H, L H = ∑ j, (A.updateCol j (H.col j)).det) ∧
      (L = 0 ↔ 2 ≤ n ∧ A.rank ≤ n - 2) := by
    obtain ⟨L, hL, h⟩ := derivative A
    refine ⟨L, hL, h, ?_⟩
    rw [← zero_iff hn A]
    exact ⟨fun z H => by rw [← h, z]; rfl, fun z => ContinuousLinearMap.ext fun H => by
      rw [h, z]; rfl⟩
  refine ⟨general, fun A L hL => ?_⟩
  obtain ⟨L', hL', -, h⟩ := general 2 one_le_two A
  open scoped Matrix.Norms.Elementwise in
  rw [HasFDerivAt.unique hL hL', h]
  simp only [le_refl, true_and, Nat.sub_self, Nat.le_zero]
  rw [← finrank_span_range_col, finrank_eq_zero, span_eq_bot, Set.forall_mem_range]
  exact ⟨fun z => by ext i j; exact congrFun (z j) i, fun z j => by rw [z]; rfl⟩

end Arche.Developments.PercentsAdd.Claim6
