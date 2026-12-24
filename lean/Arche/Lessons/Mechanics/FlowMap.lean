import Arche.Lessons.Mechanics.Solutions
import Mathlib.Tactic

/-!
The flow of `y' = f(y)` on an open set `U`: `flow f U t x` is the value at the time `t` of the
solution that starts at `x`, for all times `t`, positive or negative, up to which this solution
exists.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Arche.Lessons.Mechanics.FlowMap

open Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ_t(x)` exists: there is a solution in `U` with `y(0) = x` on the interval between `0`
and `t`. -/
def Reaches (f : E → E) (U : Set E) (t : ℝ) (x : E) : Prop :=
  ∃ y : ℝ → E, y 0 = x ∧ ∀ s ∈ uIcc 0 t, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) (uIcc 0 t) s

open Classical in
/-- `φ_t(x)`, the value of this solution at the time `t` (and `x` if there is none). -/
noncomputable def flow (f : E → E) (U : Set E) (t : ℝ) (x : E) : E :=
  if h : Reaches f U t x then h.choose t else x

variable {f : E → E} {U : Set E} {T t : ℝ} {x x' : E} {y : ℝ → E}

lemma reaches_iff (hT : 0 ≤ T) : Reaches f U T x ↔ ∃ y, y 0 = x ∧ Sol f U T y := by
  simp only [Reaches, Sol, uIcc_of_le hT]

/-- Reversal of the time changes the sign of `f`. -/
lemma reverse {t : ℝ} (hy : ∀ s ∈ uIcc 0 t, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) (uIcc 0 t) s) :
    ∀ s ∈ uIcc 0 (-t), y (-s) ∈ U ∧
      HasDerivWithinAt (fun r => y (-r)) ((-f) (y (-s))) (uIcc 0 (-t)) s := by
  have maps : ∀ s ∈ uIcc 0 (-t), -s ∈ uIcc 0 t := by
    intro s hs
    rw [mem_uIcc] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · exact Or.inl ⟨by linarith [hs.2], by linarith [hs.1]⟩
  intro s hs
  refine ⟨(hy _ (maps s hs)).1, ?_⟩
  have h := HasDerivWithinAt.scomp (g₁ := y) (h := fun r => -r) s (hy _ (maps s hs)).2
    (hasDerivAt_neg s).hasDerivWithinAt maps
  rw [neg_one_smul] at h
  exact h

variable [FiniteDimensional ℝ E]

lemma unique_path (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y z : ℝ → E}
    (hy : ∀ s ∈ uIcc 0 t, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) (uIcc 0 t) s)
    (hz : ∀ s ∈ uIcc 0 t, z s ∈ U ∧ HasDerivWithinAt z (f (z s)) (uIcc 0 t) s)
    (e : z 0 = y 0) : z t = y t := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hy hz
    exact unique hU hf hy hz e t ⟨ht, le_rfl⟩
  · have ry := reverse hy
    have rz := reverse hz
    have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    rw [uIcc_of_le ht'] at ry rz
    simpa using unique (f := -f) hU hf.neg (y := fun r => y (-r)) (z := fun r => z (-r)) ry rz
      (by simpa using e) (-t) ⟨ht', le_rfl⟩

/-- Every solution on the interval between `0` and `t` ends in `φ_t(x)`. -/
lemma flow_eq (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hy : ∀ s ∈ uIcc 0 t, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) (uIcc 0 t) s) :
    flow f U t (y 0) = y t := by
  have h : Reaches f U t (y 0) := ⟨y, rfl, hy⟩
  rw [flow, dite_eq_left h]
  exact unique_path hU hf hy h.choose_spec.2 h.choose_spec.1

/-- `t ↦ φ_t(x)` is the solution on the largest interval: every solution with `y(0) = x` on an
interval that contains `0` is a part of it. -/
theorem flow_largest (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : 0 ∈ I) (hy : ∀ s ∈ I, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) I s) :
    ∀ t ∈ I, Reaches f U t (y 0) ∧ flow f U t (y 0) = y t := by
  intro t ht
  have sub : uIcc 0 t ⊆ I := hI.uIcc_subset h0 ht
  have hy' : ∀ s ∈ uIcc 0 t, y s ∈ U ∧ HasDerivWithinAt y (f (y s)) (uIcc 0 t) s :=
    fun s hs => ⟨(hy s (sub hs)).1, (hy s (sub hs)).2.mono sub⟩
  exact ⟨⟨y, rfl, hy'⟩, flow_eq hU hf hy'⟩

/-- `t ↦ φ_t(x)` solves the equation where it exists. -/
theorem flow_solves (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h : Reaches f U T x) :
    flow f U 0 x = x ∧ ∀ s ∈ uIcc 0 T, Reaches f U s x ∧ flow f U s x ∈ U ∧
      HasDerivWithinAt (fun r => flow f U r x) (f (flow f U s x)) (uIcc 0 T) s := by
  obtain ⟨y, rfl, hy⟩ := h
  have e := flow_largest hU hf ordConnected_uIcc left_mem_uIcc hy
  refine ⟨(e 0 left_mem_uIcc).2, fun s hs => ⟨(e s hs).1, ?_, ?_⟩⟩
  · rw [(e s hs).2]
    exact (hy s hs).1
  · rw [(e s hs).2]
    exact (hy s hs).2.congr (fun r hr => (e r hr).2) (e s hs).2

lemma flow_sol (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hy : Sol f U T y) :
    ∀ t ∈ Icc 0 T, flow f U t (y 0) = y t := fun t ht =>
  flow_eq hU hf (by rw [uIcc_of_le ht.1]; exact hy.mono ht.2)

omit [FiniteDimensional ℝ E] in
/-- Negative times: `φ_{-t}` is the flow of `-f`. -/
lemma reaches_neg (h : Reaches f U t x) : Reaches (-f) U (-t) x := by
  obtain ⟨y, rfl, hy⟩ := h
  exact ⟨fun r => y (-r), by simp, reverse hy⟩

lemma flow_neg (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h : Reaches f U t x) :
    flow (-f) U (-t) x = flow f U t x := by
  obtain ⟨y, rfl, hy⟩ := h
  rw [flow_eq hU hf hy]
  have := flow_eq (f := -f) hU hf.neg (y := fun r => y (-r)) (reverse hy)
  simpa using this

/-- `φ_t` is injective, since solutions are unique. -/
lemma flow_injective (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : Reaches f U t x)
    (hx' : Reaches f U t x') (e : flow f U t x = flow f U t x') : x = x' := by
  obtain ⟨y, rfl, hy⟩ := hx
  obtain ⟨z, rfl, hz⟩ := hx'
  rw [flow_eq hU hf hy, flow_eq hU hf hz] at e
  -- run the solutions back from the common end
  have back : ∀ {w : ℝ → E},
      (∀ s ∈ uIcc 0 t, w s ∈ U ∧ HasDerivWithinAt w (f (w s)) (uIcc 0 t) s) →
      ∀ s ∈ uIcc 0 t, w (t - s) ∈ U ∧
        HasDerivWithinAt (fun r => w (t - r)) ((-f) (w (t - s))) (uIcc 0 t) s := by
    intro w hw s hs
    have maps : ∀ s ∈ uIcc 0 t, t - s ∈ uIcc 0 t := by
      intro s hs
      rw [mem_uIcc] at hs ⊢
      rcases hs with hs | hs
      · exact Or.inl ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · exact Or.inr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨(hw _ (maps s hs)).1, ?_⟩
    have h := HasDerivWithinAt.scomp (g₁ := w) (h := fun r => t - r) s (hw _ (maps s hs)).2
      ((hasDerivAt_id' s).const_sub t).hasDerivWithinAt maps
    rw [neg_one_smul] at h
    exact h
  have := unique_path (f := -f) hU hf.neg (back hz) (back hy) (by simpa using e)
  simpa using this

end Arche.Lessons.Mechanics.FlowMap
