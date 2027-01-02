import Mathlib

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Integers
open AddSubgroup

lemma formula (f : ℤ →+ ℤ) (a : ℤ) : f a = f 1 * a := by
  simpa only [zsmul_eq_mul, Int.cast_id, mul_one, mul_comm a (f 1)] using map_zsmul f a (1 : ℤ)

lemma image (f : ℤ →+ ℤ) : f.range = zmultiples (f 1) := by
  ext y
  rw [AddMonoidHom.mem_range, Int.mem_zmultiples_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm.trans (formula f a)⟩,fun ⟨a,h⟩ => ⟨a,(formula f a).trans h.symm⟩⟩

lemma generators (g : ℤ) : zmultiples g = ⊤ ↔ g = 1 ∨ g = -1 := by
  rw [← Int.zmultiples_natAbs]
  have eq : zmultiples (g.natAbs : ℤ) = ⊤ ↔ g.natAbs = 1 := by
    rw [← Int.zmultiples_one, ← Nat.cast_one (R := ℤ), le_antisymm_iff]
    simp only [zmultiples_le,Int.mem_zmultiples_iff,Int.natCast_dvd_natCast]
    simp
  rw [eq]
  omega

theorem certificate :
    (∀ f : ℤ →+ ℤ, (∀ a, f a = f 1 * a) ∧ f.range = zmultiples (f 1) ∧
      (Function.Surjective f ↔ f 1 = 1 ∨ f 1 = -1) ∧
      (f 1 = 1 ∨ f 1 = -1 → Function.Injective f)) ∧
    (∀ g : ℤ, zmultiples g = ⊤ ↔ g = 1 ∨ g = -1) ∧
    (∀ e : AddAut ℤ, e = AddEquiv.refl ℤ ∨ e = AddEquiv.neg ℤ) ∧
    Nat.card (AddAut ℤ) = 2 ∧ Nonempty (AddAut ℤ ≃+ ZMod 2) := by
  have surj (f : ℤ →+ ℤ) : Function.Surjective f ↔ f 1 = 1 ∨ f 1 = -1 := by
    rw [← AddMonoidHom.range_eq_top,image,generators]
  have cases (e : AddAut ℤ) : e = AddEquiv.refl ℤ ∨ e = AddEquiv.neg ℤ := by
    have eq (a : ℤ) : e a = e 1 * a := formula e.toAddMonoidHom a
    rcases (surj e.toAddMonoidHom).mp e.surjective with h|h
    · change e 1 = 1 at h
      left
      exact AddEquiv.ext fun a => (eq a).trans (by rw [h,one_mul]; rfl)
    · change e 1 = -1 at h
      right
      exact AddEquiv.ext fun a => (eq a).trans (by rw [h,neg_one_mul]; rfl)
  have card : Nat.card (AddAut ℤ) = 2 := by
    apply (Nat.card_eq_two_iff' (AddEquiv.refl ℤ)).mpr
    refine ⟨AddEquiv.neg ℤ,fun h => ?_,fun e he => (cases e).resolve_left he⟩
    have bad : -(1:ℤ) = 1 := congrArg (fun e : AddAut ℤ => e 1) h
    omega
  refine ⟨fun f => ⟨formula f,image f,surj f,?_⟩,generators,cases,card,
    ⟨addEquivOfPrimeCardEq card (Nat.card_zmod 2)⟩⟩
  intro h a b hab
  rw [formula f a,formula f b] at hab
  exact mul_left_cancel₀ (by omega : f 1 ≠ 0) hab

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Integers
