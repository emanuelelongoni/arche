import Mathlib

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups2.Converse
open Subgroup

abbrev C := Multiplicative (ZMod 2)
abbrev V := C × C

/-- An automorphism cycling the three nonidentity elements of the Klein group. -/
def cycle : V ≃* V where
  toFun z := (z.2,z.1*z.2)
  invFun z := (z.2*z.1,z.1)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

lemma trans : ∀ x y : V, x ≠ 1 → y ≠ 1 → y = x ∨ y = cycle x ∨ y = cycle (cycle x) := by
  decide

theorem example_exists : ∃ (G : Type) (_ : Group G) (N : Subgroup G),
    N.Normal ∧ Nontrivial N ∧
    (∀ C : Subgroup N, C.Characteristic → C = ⊥ ∨ C = ⊤) ∧
    ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H < N := by
  let T : Subgroup V := ⊤
  let e : T ≃* V := topEquiv
  refine ⟨V,inferInstance,T,inferInstance,e.symm.injective.nontrivial,?_,?_⟩
  · intro D h
    by_cases h0 : D = ⊥
    · exact Or.inl h0
    rw [eq_bot_iff_forall] at h0
    push Not at h0
    obtain ⟨x,hx,nx⟩ := h0
    let r := (e.trans cycle).trans e.symm
    have rot (z : T) (hz : z ∈ D) : r z ∈ D := characteristic_iff_le_comap.mp h r hz
    have er (z : T) : e (r z) = cycle (e z) := e.apply_symm_apply _
    refine Or.inr (top_unique fun y _ => ?_)
    by_cases ny : y = 1
    · exact ny.symm ▸ D.one_mem
    rcases trans (e x) (e y) (by simpa using nx) (by simpa using ny) with hy|hy|hy
    · rw [e.injective hy]; exact hx
    · rw [← er] at hy
      rw [e.injective hy]; exact rot x hx
    · rw [← er, ← er] at hy
      rw [e.injective hy]; exact rot _ (rot x hx)
  · let a : C := Multiplicative.ofAdd 1
    have ne : a ≠ 1 := by decide
    let H := (MonoidHom.snd C C).ker
    refine ⟨H,inferInstance,?_,lt_top_iff_ne_top.mpr ?_⟩
    · intro he
      have h : (a,1) ∈ H := rfl
      rw [he,mem_bot] at h
      exact ne (congrArg Prod.fst h)
    · intro he
      exact ne (show (1,a) ∈ H by rw [he]; trivial)

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups2.Converse
