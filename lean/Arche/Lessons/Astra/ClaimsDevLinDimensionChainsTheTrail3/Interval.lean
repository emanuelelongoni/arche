import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Interval
open Set
noncomputable section

abbrev I := Icc (0 : ℝ) 1

lemma den (x : I) : 0 < 1 + x.val := by linarith [x.property.1]

def f (x : I) : I :=
  ⟨x.val / (1 + x.val), div_nonneg x.property.1 (den x).le,
    (div_le_one (den x)).mpr (by linarith)⟩

def Claim : Prop :=
  (∀ x : I, (f x).val = x.val / (1 + x.val)) ∧
  Continuous f ∧ Function.Injective f ∧
  (∀ A : Set I, f '' closure A = closure (f '' A)) ∧
  (1 : I) ∉ range f ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ x : I, x.val = 1 / (n:ℝ) → (f x).val = 1 / ((n:ℝ)+1)) ∧
  (∀ n : ℕ, (f^[n] 1).val = 1 / ((n:ℝ)+1))

theorem interval : Claim := by
  have cf : Continuous f :=
    (continuous_subtypeVal.div (continuous_const.add continuous_subtypeVal)
      (fun x : I => (den x).ne')).subtype_mk _
  have step (n : ℕ) (hn : 1 ≤ n) (x : I) (hx : x.val = 1 / (n:ℝ)) :
      (f x).val = 1 / ((n:ℝ)+1) := by
    change x.val / (1 + x.val) = _
    rw [hx]
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  refine ⟨fun _ => rfl,cf,?_,?_,?_,step,?_⟩
  · intro x y e
    have eq : x.val / (1 + x.val) = y.val / (1 + y.val) := congrArg Subtype.val e
    rw [div_eq_div_iff (den x).ne' (den y).ne'] at eq
    exact Subtype.ext (by nlinarith)
  · intro A
    exact (image_closure_subset_closure_image cf).antisymm
      (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image cf).isClosed)
  · rintro ⟨x,h⟩
    have e : x.val / (1 + x.val) = 1 := congrArg Subtype.val h
    exact ((div_lt_one (den x)).mpr (by linarith)).ne e
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step (n+1) (by omega) _ (by simpa using ih) |>.trans (by simp)

end
end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Interval
