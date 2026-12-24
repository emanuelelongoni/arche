import Mathlib

namespace Arche.Lessons.ExactSequences.Split

open Function
variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]

/-- mod.exact.split.proof. The three implications for the given arrows. -/
theorem splitCycle (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (i : Injective f) (e : Exact f g) (p : Surjective g) :
    let S := ∃ s : C →ₗ[R] B, ∀ c, g (s c) = c
    let T := ∃ r : B →ₗ[R] A, ∀ a, r (f a) = a
    let U := ∃ h : B ≃ₗ[R] A × C, (∀ a, h (f a) = (a, 0)) ∧ ∀ b, (h b).2 = g b
    (S → T) ∧ (T → U) ∧ (U → S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have lifts (b : B) : ∃ a, f a = b - s (g b) :=
      (e _).mp (by rw [map_sub, hs, sub_self])
    choose r hr using lifts
    let t : B →ₗ[R] A := {
      toFun := r
      map_add' := by intros; apply i; simp only [map_add, hr]; abel
      map_smul' := by intros; apply i; simp [hr, smul_sub] }
    exact ⟨t, fun a => i (by change f (r _) = _; rw [hr, e.apply_apply_eq_zero, map_zero, sub_zero])⟩
  · rintro ⟨r, hr⟩
    let h := r.prod g
    have inj : Injective h := by
      apply (injective_iff_map_eq_zero h).mpr
      intro b hb
      obtain ⟨a, ha⟩ := (e b).mp (congrArg Prod.snd hb)
      have ar : a = 0 := (hr a).symm.trans (by rw [ha]; exact congrArg Prod.fst hb)
      rw [← ha, ar, map_zero]
    have sur : Surjective h := by
      rintro ⟨a,c⟩
      obtain ⟨b,hb⟩ := p c
      refine ⟨b + f (a - r b), Prod.ext ?_ ?_⟩
      · change r _ = a
        rw [map_add, hr, add_sub_cancel]
      · change g _ = c
        rw [map_add, e.apply_apply_eq_zero, add_zero, hb]
    refine ⟨LinearEquiv.ofBijective h ⟨inj,sur⟩, fun a => ?_, fun _ => rfl⟩
    exact Prod.ext (hr a) (e.apply_apply_eq_zero a)
  · rintro ⟨h, -, hg⟩
    refine ⟨h.symm.toLinearMap.comp (LinearMap.inr R A C), fun c => ?_⟩
    change g (h.symm (0,c)) = c
    rw [← hg, h.apply_symm_apply]
end Arche.Lessons.ExactSequences.Split
