import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! `ana.sparse.random.proof`, Step 2: a net on the unit sphere, by the proof of
`prob.concentration.random-matrix` (a), and why it is enough to look at the net. -/

namespace Arche.Lessons.Sparse.RandomNet

open Module MeasureTheory Metric
open scoped InnerProductSpace ENNReal

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### The net -/

/-- Unit vectors with distances greater than `δ` from each other. -/
def Apart (δ : ℝ) (N : Finset F) : Prop :=
  (∀ x ∈ N, ‖x‖ = 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → δ < ‖x - y‖

open scoped Function in
/-- Comparison of volumes: the balls with radius `δ / 2` are disjoint and lie in the ball with
radius `1 + δ / 2`. -/
lemma card_le {δ : ℝ} (hδ : 0 < δ) {N : Finset F} (h : Apart δ N) :
    (N.card : ℝ) ≤ (1 + 2 / δ) ^ finrank ℝ F := by
  borelize F
  let μ : Measure F := Measure.addHaar
  have r0 : 0 < δ / 2 := by linarith
  have R0 : 0 < 1 + δ / 2 := by linarith
  have disj : Set.Pairwise (N : Set F) (Disjoint on fun x => ball x (δ / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [h.2 x hx y hy hxy]
  have sub : (⋃ x ∈ N, ball x (δ / 2)) ⊆ ball (0 : F) (1 + δ / 2) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right, h.1 x hx, add_comm]
  have vol : (N.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + δ / 2) ^ finrank ℝ F) * μ (ball 0 1) := by
    calc _ = μ (⋃ x ∈ N, ball x (δ / 2)) := by
          rw [measure_biUnion_finset disj fun _ _ => measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ r0, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball 0 (1 + δ / 2)) := measure_mono sub
      _ = _ := μ.addHaar_ball_of_pos _ R0
  have vol' := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ zero_lt_one).ne'
    measure_ball_lt_top.ne).1 vol
  have real := ENNReal.toReal_le_of_le_ofReal (by positivity) vol'
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ← le_div_iff₀ (by positivity), ← div_pow] at real
  convert real using 2
  field_simp
  ring

/-- `prob.concentration.random-matrix` (a): as many points as possible with distances greater
than `δ`. -/
theorem exists_net (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset F, (∀ x ∈ N, ‖x‖ = 1) ∧ (N.card : ℝ) ≤ (1 + 2 / δ) ^ finrank ℝ F ∧
      ∀ u : F, ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ δ := by
  classical
  let C : Set ℕ := {c | ∃ N : Finset F, Apart δ N ∧ N.card = c}
  have ne : C.Nonempty := ⟨0, ∅, by simp [Apart], rfl⟩
  have bdd : BddAbove C := by
    refine ⟨⌊(1 + 2 / δ) ^ finrank ℝ F⌋₊, ?_⟩
    rintro _ ⟨N, hN, rfl⟩
    exact Nat.le_floor (card_le hδ hN)
  obtain ⟨N, hN, hc⟩ := Nat.sSup_mem ne bdd
  refine ⟨N, hN.1, card_le hδ hN, fun u hu => ?_⟩
  by_contra! far
  have hu' : u ∉ N := fun hm => by
    have := far u hm
    rw [sub_self, norm_zero] at this
    linarith
  have more : Apart δ (insert u N) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      exacts [hu, hN.1 x hx]
    · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact far y hy'
      · rw [norm_sub_rev]; exact far x hx'
      · exact hN.2 x hx' y hy' hxy
  have := le_csSup bdd ⟨_, more, rfl⟩
  rw [Finset.card_insert_of_notMem hu', hc] at this
  omega

/-! ### The net decides -/

/-- The largest value `M` of `|⟨Bu, u⟩|` on the unit sphere bounds `B`, by the spectral
theorem. -/
lemma norm_apply_le {B : F →ₗ[ℝ] F} (hB : B.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, ‖u‖ = 1 → |⟪B u, u⟫_ℝ| ≤ M) (v : F) : ‖B v‖ ≤ M * ‖v‖ := by
  let b := hB.eigenvectorBasis rfl
  have eig (i) : |hB.eigenvalues rfl i| ≤ M := by
    have := h (b i) (b.norm_eq_one i)
    rwa [hB.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one] at this
  have coord (i) : ⟪b i, B v⟫_ℝ = hB.eigenvalues rfl i * ⟪b i, v⟫_ℝ := by
    rw [← hB, hB.apply_eigenvectorBasis, real_inner_smul_left]
    rfl
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← b.sum_sq_inner_right, ← b.sum_sq_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coord, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((eig i).trans (le_abs_self M))) (sq_nonneg _)

/-- `ana.sparse.random.proof`, Step 2: if `N` comes within `1/4` of every unit vector, then the
distortion of the length on the whole sphere is at most twice the one on `N`. -/
theorem net_decides {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (A : F →ₗ[ℝ] H) {N : Finset F} (hN : ∀ x ∈ N, ‖x‖ = 1)
    (near : ∀ u : F, ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ 1 / 4) {c : ℝ}
    (hc : ∀ x ∈ N, |‖A x‖ ^ 2 - 1| ≤ c) {w : F} (hw : ‖w‖ = 1) : |‖A w‖ ^ 2 - 1| ≤ 2 * c := by
  let B : F →ₗ[ℝ] F := A.adjoint ∘ₗ A - LinearMap.id
  have hB : B.IsSymmetric := by
    intro x y
    simp only [B, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have form (u : F) (hu : ‖u‖ = 1) : ⟪B u, u⟫_ℝ = ‖A u‖ ^ 2 - 1 := by
    simp only [B, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, inner_sub_left,
      LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, hu, one_pow]
  have cont : Continuous fun u : F => |⟪B u, u⟫_ℝ| := by
    have := B.continuous_of_finiteDimensional
    fun_prop
  -- the maximum `M` is reached at `u`
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : F) 1).exists_isMaxOn
    ⟨w, by simpa using hw⟩ cont.continuousOn
  have hu : ‖u‖ = 1 := by simpa using hu
  set M := |⟪B u, u⟫_ℝ| with hM
  have max (v : F) (hv : ‖v‖ = 1) : |⟪B v, v⟫_ℝ| ≤ M := hmax (by simpa using hv)
  have bound := norm_apply_le hB (abs_nonneg _) max
  have M0 : 0 ≤ M := abs_nonneg _
  obtain ⟨x, hx, hux⟩ := near u hu
  have split : ⟪B u, u⟫_ℝ - ⟪B x, x⟫_ℝ = ⟪B (u - x), u⟫_ℝ + ⟪B x, u - x⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h1 : |⟪B (u - x), u⟫_ℝ| ≤ M / 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu, mul_one]
    refine (bound _).trans ?_
    nlinarith
  have h2 : |⟪B x, u - x⟫_ℝ| ≤ M / 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := bound x
    rw [hN x hx, mul_one] at this
    calc _ ≤ M * (1 / 4) := mul_le_mul this hux (norm_nonneg _) M0
      _ = _ := by ring
  have h3 : M ≤ |⟪B x, x⟫_ℝ| + (M / 4 + M / 4) := by
    calc M = |⟪B x, x⟫_ℝ + (⟪B (u - x), u⟫_ℝ + ⟪B x, u - x⟫_ℝ)| := by
          rw [← split, hM]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans
          (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add h1 h2)))
  have h4 := hc x hx
  rw [← form x (hN x hx)] at h4
  rw [← form w hw]
  linarith [max w hw]

end

end Arche.Lessons.Sparse.RandomNet
