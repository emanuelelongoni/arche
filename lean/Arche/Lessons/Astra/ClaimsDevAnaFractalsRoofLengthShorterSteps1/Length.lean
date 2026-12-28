import Mathlib

/-! From bounded Euclidean polygon lengths to variation, continuous
Jordan decomposition and a finite derivative almost everywhere. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length
noncomputable section
open Filter Topology
open Finset (sum_congr sum_le_sum sum_range_succ sum_range_succ')

open Set MeasureTheory

def edge (h : ℝ → ℝ) (x y : ℝ) := Real.sqrt ((y-x)^2 + (h y - h x)^2)

def polygon (h : ℝ → ℝ) (n : ℕ) (u : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, edge h (u i) (u (i+1))

/-- The hypothesis only bounds polygons with both prescribed endpoints.
Only the entries numbered 0 through n are used. -/
def FiniteLength (h : ℝ → ℝ) (a b : ℝ) :=
  ∃ L : ℝ, ∀ n : ℕ, ∀ u : ℕ → ℝ, StrictMonoOn u (Iic n) →
    u 0 = a → u n = b → polygon h n u ≤ L

lemma bound_all {h : ℝ → ℝ} {a b : ℝ} (hf : FiniteLength h a b) :
    ∃ L : ℝ, ∀ n : ℕ, ∀ u : ℕ → ℝ, StrictMonoOn u (Iic n) →
      (∀ i ∈ Iic n, u i ∈ Icc a b) → polygon h n u ≤ L := by
  obtain ⟨L,hL⟩ := hf
  have right (n : ℕ) (u : ℕ → ℝ) (k : StrictMonoOn u (Iic n)) (e : u 0 = a)
      (w : u n ≤ b) : polygon h n u ≤ L := by
    rcases w.eq_or_lt with he|hl
    · exact hL n u k e he
    let v := fun i => if i ≤ n then u i else b
    have old (i) (hi : i ≤ n) : v i = u i := ite_eq_left hi
    have last : v (n+1) = b := by simp [v]
    have kv : StrictMonoOn v (Iic (n+1)) := by
      apply strictMonoOn_Iic_of_lt_succ
      intro i hi
      change v i < v (i+1)
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · rw [old i le_rfl,last]
        exact hl
      · rw [old i lt.le,old (i+1) lt]
        exact k lt.le lt (Nat.lt_succ_self _)
    have l := hL _ v kv ((old 0 (Nat.zero_le _)).trans e) last
    rw [polygon,sum_range_succ] at l
    have eq : polygon h n u = ∑ i ∈ Finset.range n, edge h (v i) (v (i+1)) := by
      apply sum_congr rfl
      intro i hi
      rw [old i (Finset.mem_range.mp hi).le,old (i+1) (Finset.mem_range.mp hi)]
    rw [eq]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans l
  refine ⟨L,fun n u k e => ?_⟩
  have w := (e n (Nat.le_refl n)).2
  rcases (e 0 (Nat.zero_le n)).1.eq_or_lt with he|hl
  · exact right n u k he.symm w
  let v : ℕ → ℝ := fun i => Nat.casesOn i a u
  have kv : StrictMonoOn v (Iic (n+1)) := by
    apply strictMonoOn_Iic_of_lt_succ
    rintro (_|i) hi
    · exact hl
    · have h' := Nat.lt_of_succ_lt_succ hi
      exact k h'.le h' (Nat.lt_succ_self _)
  have l := right _ v kv rfl w
  rw [polygon,sum_range_succ'] at l
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans l

lemma bv {h : ℝ → ℝ} {a b : ℝ} (hf : FiniteLength h a b) :
    BoundedVariationOn h (Icc a b) := by
  obtain ⟨L,k⟩ := bound_all hf
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := L)) ?_
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  change (∑ i ∈ Finset.range n, edist (h (u (i+1))) (h (u i))) ≤ _
  simp only [edist_dist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (k n u hu hs)
  apply sum_le_sum
  intro i _
  rw [Real.dist_eq]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- Increasing means nondecreasing. The first function v can be taken
to be the cumulative variation, exactly as in the reading. -/
theorem finite_graph {h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn h (Icc a b))
    (hf : FiniteLength h a b) :
    (∃ v w : ℝ → ℝ, ContinuousOn v (Icc a b) ∧ ContinuousOn w (Icc a b) ∧
      MonotoneOn v (Icc a b) ∧ MonotoneOn w (Icc a b) ∧ h = v - w) ∧
    (∀ᵐ x : ℝ, x ∈ Ioo a b → DifferentiableAt ℝ h x) := by
  have B := bv hf
  let v := variationOnFromTo h (Icc a b) a
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hv : ContinuousOn v (Icc a b) := fun x hx =>
    (B.continuousWithinAt_variationOnFromTo_iff ha hx).mpr (hc x hx)
  refine ⟨⟨v,v-h,hv,hv.sub hc,variationOnFromTo.monotoneOn B.locallyBoundedVariationOn ha,
    variationOnFromTo.sub_self_monotoneOn B.locallyBoundedVariationOn ha,by abel⟩,?_⟩
  rw [← uIcc_of_le hab.le] at B
  filter_upwards [B.ae_differentiableAt_of_mem_uIcc] with x hx h
  exact hx (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self h)

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length

