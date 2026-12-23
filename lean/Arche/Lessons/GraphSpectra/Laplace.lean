import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Laplace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def energy (f : V → ℝ) :=
  (∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2

lemma pairEnds (f : V → ℝ) : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = energy G f := by
  let a := fun i j => if G.Adj i j then f i * (f i - f j) else 0
  have expand : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = ∑ i, ∑ j, a i j := by
    unfold dotProduct
    refine sum_congr rfl fun i _ => ?_
    rw [lapMatrix_mulVec_apply',mul_sum]
    simp [a, ← sum_filter, show G.neighborFinset i = univ.filter (G.Adj i) by ext; simp]
  have pair (i j : V) : a i j + a j i = if G.Adj i j then (f i - f j)^2 else 0 := by
    simp only [a,G.adj_comm j i]
    split <;> ring
  rw [expand,energy,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib,pair]

lemma component (f : V → ℝ) :
    G.lapMatrix ℝ *ᵥ f = 0 ↔ ∀ i j, G.Reachable i j → f i = f j := by
  constructor
  · intro h
    have zero := (pairEnds G f).symm
    rw [h,dotProduct_zero] at zero
    have along : ∀ i j, G.Adj i j → f i = f j := by
      simpa (disch := intros; positivity)
        [energy,sum_eq_zero_iff_of_nonneg,sub_eq_zero] using zero
    rintro i j ⟨w⟩
    induction w with
    | nil => rfl
    | cons e _ ih => exact (along _ _ e).trans ih
  · intro h
    funext i
    rw [lapMatrix_mulVec_apply']
    exact sum_eq_zero fun j hj => sub_eq_zero.mpr (h i j ((G.mem_neighborFinset i j).mp hj).reachable)

-- Functions on components pull back to the component indicator expansion.
def componentsEquiv :
    (G.ConnectedComponent → ℝ) ≃ₗ[ℝ] LinearMap.ker (G.lapMatrix ℝ).toLin' where
  toFun g := ⟨fun i => g (G.connectedComponentMk i), by
    rw [LinearMap.mem_ker,toLin'_apply,component]
    exact fun i j hij => congrArg g (ConnectedComponent.eq.mpr hij)⟩
  invFun f := Quot.lift f.val ((component G f.val).mp f.property)
  left_inv g := by funext c; induction c using Quot.inductionOn; rfl
  right_inv f := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- comb.spectra.laplace.proof. Zero multiplicity is expressed geometrically. -/
theorem laplace :
    (∀ f, f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = energy G f) ∧
    (∀ (r : ℝ) (f : V → ℝ), f ≠ 0 → G.lapMatrix ℝ *ᵥ f = r • f → 0 ≤ r) ∧
    (∀ f, G.lapMatrix ℝ *ᵥ f = 0 ↔ ∀ i j, G.Reachable i j → f i = f j) ∧
    Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') = Fintype.card G.ConnectedComponent := by
  refine ⟨pairEnds G, ?_, component G, ?_⟩
  · intro r f ne e
    have h := pairEnds G f
    rw [e,dotProduct_smul,smul_eq_mul] at h
    have pos : 0 < f ⬝ᵥ f := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
    apply nonneg_of_mul_nonneg_left _ pos
    rw [h]
    unfold energy
    positivity
  · rw [← (componentsEquiv G).finrank_eq,Module.finrank_pi]

end Arche.Lessons.GraphSpectra.Laplace
