import Mathlib
namespace Arche.Lessons.Galois.Independence
open Finset
variable {M L ι : Type*} [Monoid M] [Field L]

/-- fld.galois.independence.proof. Strong induction rules out a relation
of minimal nonempty support. -/
theorem characters (χ : ι → M →* L) (inj : Function.Injective χ)
    (s : Finset ι) (c : ι → L) (h : ∀ x, ∑ i ∈ s, c i * χ i x = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i hi
    by_contra ci
    obtain ⟨j, hj, cj⟩ : ∃ j ∈ s.erase i, c j ≠ 0 := by
      by_contra! hz
      have e := h 1
      rw [← add_sum_erase _ _ hi, sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul])] at e
      exact ci (by simpa using e)
    have ji := (mem_erase.mp hj).1
    obtain ⟨y, hy⟩ : ∃ y, χ j y ≠ χ i y := by
      by_contra! he
      exact ji (inj (MonoidHom.ext he))
    let d := fun k => c k * (χ k y - χ i y)
    have shorter : ∀ x, ∑ k ∈ s.erase i, d k * χ k x = 0 := by
      intro x
      have e : ∑ k ∈ s, d k * χ k x = 0 := by
        calc
          _ = ∑ k ∈ s, (c k * χ k (y*x) - χ i y * (c k * χ k x)) := by
            apply sum_congr rfl
            intro k _
            dsimp [d]
            rw [map_mul]
            ring
          _ = 0 := by rw [sum_sub_distrib, ← mul_sum, h, h, mul_zero, sub_zero]
      rw [← add_sum_erase _ _ hi, show d i = 0 by simp [d], zero_mul, zero_add] at e
      exact e
    exact mul_ne_zero cj (sub_ne_zero.mpr hy) (ih _ (erase_ssubset hi) d shorter j hj)

/-- fld.galois.independence.proof, automorphism specialization. -/
theorem automorphisms : LinearIndependent L (fun σ : L ≃+* L => (σ : L → L)) := by
  rw [linearIndependent_iff']
  intro s c h
  apply characters (fun σ : L ≃+* L => σ.toRingHom.toMonoidHom)
    (fun _ _ e => RingEquiv.ext fun x => DFunLike.congr_fun e x) s c
  intro x
  simpa [sum_apply] using congrFun h x
end Arche.Lessons.Galois.Independence
