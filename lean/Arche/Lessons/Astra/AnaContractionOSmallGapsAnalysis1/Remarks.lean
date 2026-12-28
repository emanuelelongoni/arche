import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Remarks
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

omit [FiniteDimensional ℝ E] in
lemma reverse (hx : Solves F U S x) :
    Solves (fun u => -F (-u.1,u.2)) U ((fun t : ℝ => -t) ⁻¹' S) (fun t => x (-t)) := by
  refine ⟨fun _ ht => hx.maps ht, fun t ht => ?_⟩
  have h := HasDerivWithinAt.scomp (g₁ := x) (h := fun s : ℝ => -s) t
    (hx.deriv (-t) ht) (hasDerivAt_neg t).hasDerivWithinAt
    (show MapsTo (fun s : ℝ => -s) ((fun s : ℝ => -s) ⁻¹' S) S from fun _ hs => hs)
  rw [neg_smul,one_smul] at h
  exact h

lemma explosion :
    let f := fun t : ℝ => (1-t)⁻¹
    f 0 = 1 ∧ Solves (fun u => u.2^2) univ (Ico 0 1) f ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → ∃ M, ∀ u ∈ K, ‖u.2^2‖ ≤ M) ∧
    ∀ R : ℝ, ∃ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ioo s 1, R < f t := by
  intro f
  refine ⟨by simp [f],⟨mapsTo_univ _ _,?_⟩,?_,?_⟩
  · intro t ht
    have d := (((hasDerivAt_id' t).const_sub 1).inv (sub_ne_zero.mpr ht.2.ne'))
    apply HasDerivAt.hasDerivWithinAt
    refine d.congr_deriv ?_
    dsimp [f]
    rw [neg_neg, one_div, inv_pow]
  · intro K k
    exact k.exists_bound_of_continuousOn (f := fun u => u.2^2) (by fun_prop)
  · intro R
    let M := max R 1 + 1
    have q : 1 < M := by unfold M; linarith [le_max_right R 1]
    have p : 0 < M := lt_trans zero_lt_one q
    refine ⟨1-M⁻¹, ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ q.le),
      sub_lt_self _ (inv_pos.mpr p)⟩,?_⟩
    intro t ht
    have lt : 1-t < M⁻¹ := by linarith [ht.1]
    have gt := one_div_lt_one_div_of_lt (sub_pos.mpr ht.2) lt
    rw [one_div, inv_inv, one_div] at gt
    exact (show R < M by unfold M; linarith [le_max_left R 1]).trans gt
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Remarks

