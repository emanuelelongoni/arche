import Arche.Lessons.Astra.FreePresentations1.Shared
import Mathlib
import Arche.Lessons.GroupProofs.FreeUniversal2.Rationals

namespace Arche.Lessons.Astra.FreePresentations1.Rational
open Multiplicative
open Arche.Lessons.GroupProofs.FreeUniversal2.Rationals

variable {X I : Type*} [Fintype X] [Fintype I]

open Classical in
noncomputable def exponent (x : X) (w : FreeGroup X) : ℤ :=
  (FreeGroup.lift (fun y => ofAdd (if x = y then (1 : ℤ) else 0)) w).toAdd

lemma evaluate (q : X → ℚ) (w : FreeGroup X) :
    (FreeGroup.lift (fun x => ofAdd (q x)) w).toAdd =
      ∑ x, (exponent x w : ℚ) * q x := by
  classical
  induction w using FreeGroup.induction_on with
  | one => simp [exponent]
  | of y => simp [exponent]
  | inv_of y ih =>
    simp only [exponent, map_inv, toAdd_inv, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at *
    rw [ih]
  | mul u v hu hv =>
    simp only [exponent, map_mul, toAdd_mul, Int.cast_add, add_mul, Finset.sum_add_distrib] at *
    rw [hu,hv]

noncomputable def equations (r : I → FreeGroup X) : (X → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun q i := ∑ x, (exponent x (r i) : ℚ) * q x
  map_add' a b := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

lemma solution (r : I → FreeGroup X) (h : Fintype.card I < Fintype.card X) :
    ∃ q : X → ℚ, q ≠ 0 ∧ ∀ w ∈ Set.range r, FreeGroup.lift (fun x => ofAdd (q x)) w = 1 := by
  let L := equations r
  have rank := L.finrank_range_add_finrank_ker
  have bound := LinearMap.range L |>.finrank_le
  rw [Module.finrank_pi] at rank bound
  have pos : 0 < Module.finrank ℚ (LinearMap.ker L) := by omega
  obtain ⟨q,hq⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).mp pos
  refine ⟨q, fun e => hq (Subtype.ext e), ?_⟩
  rintro _ ⟨i,rfl⟩
  apply toAdd.injective
  rw [evaluate]
  exact congrFun (LinearMap.mem_ker.mp q.property) i

lemma cyclic {P : Type*} [Group P] (F : P →* Multiplicative ℚ)
    (q : X → ℚ) (hq : q ≠ 0) (eq : F.range.toAddSubgroup' = AddSubgroup.closure (Set.range q)) :
    Nonempty (Multiplicative ℤ ≃* F.range) := by
  have fg : F.range.toAddSubgroup'.FG := by
    rw [eq]
    exact AddSubgroup.isAddFG_iff.mpr ⟨(Set.finite_range q).toFinset, by simp⟩
  obtain ⟨a,ha⟩ := fg_cyclic _ fg
  have nz : a ≠ 0 := by
    intro zero
    apply hq
    ext x
    have hx : q x ∈ F.range.toAddSubgroup' := eq.symm ▸ AddSubgroup.subset_closure (Set.mem_range_self x)
    rw [ha,zero,AddSubgroup.zmultiples_zero_eq_bot] at hx
    exact AddSubgroup.mem_bot.mp hx
  let f : Multiplicative ℤ →* F.range := {
    toFun z := ⟨ofAdd (z.toAdd • a), by
      change z.toAdd • a ∈ F.range.toAddSubgroup'
      rw [ha]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨_,rfl⟩⟩
    map_one' := Subtype.ext (by simp)
    map_mul' u v := Subtype.ext (by simp [add_smul]) }
  refine ⟨MulEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro u v e
    have b : u.toAdd • a = v.toAdd • a := congrArg (fun w : F.range => w.val.toAdd) e
    rw [zsmul_eq_mul,zsmul_eq_mul] at b
    exact toAdd.injective (Int.cast_injective (α := ℚ) (mul_right_cancel₀ nz b))
  · intro w
    have hw : w.val.toAdd ∈ F.range.toAddSubgroup' := w.property
    rw [ha] at hw
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact ⟨ofAdd z, Subtype.ext (toAdd.injective hz)⟩

theorem rational (r : I → FreeGroup X) (h : Fintype.card I < Fintype.card X) :
    ∃ f : PresentedGroup (Set.range r) →* Multiplicative ℤ, Function.Surjective f := by
  obtain ⟨q,hq,rel⟩ := solution r h
  let F := PresentedGroup.toGroup rel
  have eq : F.range.toAddSubgroup' = AddSubgroup.closure (Set.range q) := by
    apply le_antisymm
    · have le : F.range ≤ (AddSubgroup.closure (Set.range q)).toSubgroup := by
        rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of,
          MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨x,rfl⟩, rfl⟩
        rw [show F (PresentedGroup.of x) = ofAdd (q x) from PresentedGroup.toGroup.of rel]
        change q x ∈ AddSubgroup.closure (Set.range q)
        exact AddSubgroup.subset_closure (Set.mem_range_self x)
      exact fun y hy => le (show ofAdd y ∈ F.range from hy)
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨x,rfl⟩
      exact ⟨PresentedGroup.of x, PresentedGroup.toGroup.of rel⟩
  obtain ⟨e⟩ := cyclic F q hq eq
  exact ⟨e.symm.toMonoidHom.comp F.rangeRestrict, e.symm.surjective.comp F.rangeRestrict_surjective⟩

open Arche.Lessons.GroupProofs.FreePresentations2.Shared

theorem certificate {Y : Type*} [Finite Y] (R : Set (Word Y)) (fin : R.Finite)
    (size : R.ncard < Nat.card Y) (G : Type*) [Group G] :
    (∃ f : Pres R →* Multiplicative ℤ, Function.Surjective f) ∧
    Infinite (Pres R) ∧ (Nonempty (G ≃* Pres R) → Infinite G) :=
  Shared.raw R fin size fun r h => rational r h

end Arche.Lessons.Astra.FreePresentations1.Rational
