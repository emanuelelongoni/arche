import Arche.Lessons.Cells.CubeSphere
import Arche.Lessons.SimplicialSets.Realisation

/-! A chart of the geometric simplex by a closed Euclidean ball. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Ball

open Set Topology Filter
open Arche.Lessons.Cells.Complex Arche.Lessons.Cells.CubeSphere
open Arche.Lessons.SimplicialSets.Realisation

/-- Drop the last barycentric coordinate. -/
private def region (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private theorem convex_region (n : ℕ) : Convex ℝ (region n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (mul_le_of_le_one_right ha hx.2) (mul_le_of_le_one_right hb hy.2)).trans hab.le

private theorem compact_region (n : ℕ) : IsCompact (region n) := by
  have hc : IsClosed (region n) := by
    have e : region n = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
      ext x
      simp [region]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)) hc
  intro x hx
  exact ⟨hx.1, fun i => (Finset.single_le_sum (f := x) (fun j _ => hx.1 j)
    (Finset.mem_univ i)).trans hx.2⟩

private theorem mem_interior_region {n : ℕ} (x : Fin n → ℝ) :
    x ∈ interior (region n) ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1 := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro hx
    have hc : Continuous (fun t : ℝ => fun i => x i + t) := by fun_prop
    have he := (hc.tendsto' 0 x (by ext; simp)).eventually_mem hx
    obtain ⟨a, ha, h⟩ := he.exists_lt
    obtain ⟨b, hb, k⟩ := he.exists_gt
    refine ⟨fun i => ?_, ?_⟩
    · have h' : 0 ≤ x i + a := h.1 i
      linarith
    · have k' : ∑ i, (x i + b) ≤ 1 := k.2
      cases n with
      | zero => simp
      | succ m =>
        refine lt_of_lt_of_le ?_ k'
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => lt_add_of_pos_right _ hb
  · rintro ⟨hp, hs⟩
    have he : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i := eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hp i))
    have hc : Continuous (fun y : Fin n → ℝ => ∑ i, y i) := by fun_prop
    filter_upwards [he, hc.continuousAt.eventually (gt_mem_nhds hs)] with y hy h
    exact ⟨fun i => (hy i).le, le_of_lt h⟩

private noncomputable def chart (n : ℕ) : region n ≃ₜ Simplex n where
  toFun x := ⟨Fin.snoc (α := fun _ => ℝ) x.1 (1 - ∑ i, x.1 i), by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using sub_nonneg.mpr x.2.2
      · simpa using x.2.1 j
    · rw [Fin.sum_univ_castSucc]
      simp⟩
  invFun y := ⟨fun i => y.1 i.castSucc, fun i => y.2.1 i.castSucc, by
    have e := y.2.2
    rw [Fin.sum_univ_castSucc] at e
    exact (le_add_of_nonneg_right (y.2.1 (Fin.last n))).trans e.le⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp
  right_inv y := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e := y.2.2
      rw [Fin.sum_univ_castSucc] at e
      simp only [Fin.snoc_last]
      linarith
    · simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply i.castSucc).comp continuous_subtypeVal

theorem ball (n : ℕ) : ∃ θ : D n ≃ₜ Simplex n, ∀ z, ‖z.1‖ < 1 ↔ ∀ i, 0 < (θ z).1 i := by
  have hi : (interior (region n)).Nonempty := by
    refine ⟨fun _ => 1 / ((n : ℝ) + 1), (mem_interior_region _).mpr ⟨fun _ => by positivity, ?_⟩⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_div_assoc, mul_one]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨h, hh⟩ := ball_model (m := n) (by simp) _ (convex_region n) (compact_region n) hi
  refine ⟨h.symm.trans (chart n), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := h.surjective z
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, lt_iff_le_and_ne,
    and_iff_right (D_le (h x)), ne_eq, hh, not_not, mem_interior_region]
  change _ ↔ ∀ i, 0 < Fin.snoc (α := fun _ => ℝ) x.1 (1 - ∑ j, x.1 j) i
  constructor
  · rintro ⟨hp, hs⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using sub_pos.mpr hs
    · simpa using hp j
  · intro hp
    exact ⟨fun j => by simpa using hp j.castSucc, by simpa using hp (Fin.last n)⟩

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Ball
