import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Convergence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Converges (a b c d : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T L : ℝ), 0 < T → 0 ≤ L → ∀ (f : ℝ → V → V) (y : ℝ → V),
    ContinuousOn (fun p : ℝ × V => f p.1 p.2) (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L*‖x-w‖) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t) →
    ∀ z : ℕ → ℕ → V,
    (∀ N k : ℕ, k+2 ≤ N → let h := T/N
      z N (k+2) = a • z N (k+1) + b • z N k +
        h • (c • f ((k+1:ℕ)*h) (z N (k+1)) + d • f (k*h) (z N k))) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k : ℕ, k ≤ 1 → ‖z N k - y (k*(T/N))‖ < ε) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k ≤ N, ‖z N k - y (k*(T/N))‖ < ε

lemma localError {T η δ : ℝ} (f : ℝ → E → E) (y : ℝ → E)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t)
    (osc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, dist u v < δ → dist (f u (y u)) (f v (y v)) < η)
    (u v w : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ T)
    (short : w-u < δ) :
    ‖y w - (y u + (w-u) • f v (y v))‖ ≤ η*(w-u) := by
  let F := fun t => y t - t • f v (y v)
  have sub : Icc u w ⊆ Icc 0 T := Icc_subset_Icc hu hw
  have der (t : ℝ) (ht : t ∈ Icc u w) :
      HasDerivWithinAt F (f t (y t) - f v (y v)) (Icc u w) t := by
    simpa [F] using ((hy t (sub ht)).mono sub).sub
      (((hasDerivAt_id' t).smul_const (f v (y v))).hasDerivWithinAt)
  have bnd (t : ℝ) (ht : t ∈ Icc u w) : ‖f t (y t) - f v (y v)‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (osc _ (sub ht) _ (sub ⟨huv,hvw⟩) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1,ht.2])).le
  have uw := huv.trans hvw
  have h := (convex_Icc u w).norm_image_sub_le_of_norm_hasDerivWithin_le der bnd
    (left_mem_Icc.mpr uw) (right_mem_Icc.mpr uw)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr uw)] at h
  convert h using 2
  unfold F
  rw [sub_smul]
  abel

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Convergence
