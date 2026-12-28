import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Five
open MeasureTheory Set Real Filter Topology
noncomputable section

open FreeAddCommGroup

theorem calculation {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (F : (M →+ M) → (N →+ N)) (hi : F (AddMonoidHom.id M) = AddMonoidHom.id N)
    (ha : ∀ f g, F (f+g) = F f + F g) :
    F ((5:ℕ) • AddMonoidHom.id M) = (5:ℕ) • AddMonoidHom.id N := by
  simp only [show (5:ℕ) = 1+1+1+1+1 from rfl, add_smul, one_smul, ha, hi]

theorem intended :
    (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
      (F : (M →+ M) → (N →+ N)), F (AddMonoidHom.id M) = AddMonoidHom.id N →
      (∀ f g, F (f+g) = F f + F g) →
      F ((5:ℕ) • AddMonoidHom.id M) = (5:ℕ) • AddMonoidHom.id N) ∧
    (∀ M : Type, FreeAddCommGroup.map (@id M) = AddMonoidHom.id _) ∧
    (∀ (M N P : Type) (f : M → N) (g : N → P),
      FreeAddCommGroup.map (g ∘ f) = (FreeAddCommGroup.map g).comp (FreeAddCommGroup.map f)) ∧
    (FreeAddCommGroup.map (fun x : ℤ => 5*x) (of 1) = of 5 ∧
      of (5:ℤ) ≠ (5:ℕ) • of (1:ℤ)) := by
  refine ⟨fun _ _ _ _ => calculation, fun _ => FreeAddCommGroup.map_id,
    fun _ _ _ _ _ => FreeAddCommGroup.map_comp, ?_, ?_⟩
  · rw [map_of_apply, mul_one]
  · intro e
    have h := congrArg (FreeAddCommGroup.lift (fun _ : ℤ => (1:ℤ))) e
    norm_num [map_nsmul] at h

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue2.Five
