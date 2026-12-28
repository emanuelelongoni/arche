import Mathlib
import Arche.Lessons.Next.N9Scalars.OneModule

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Groups
noncomputable section

open Arche.Lessons.Next.N9Scalars.OneModule AddSubgroup

def reaches (M : Type*) [AddCommGroup M] : Prop :=
  ∃ (n : ℕ) (u : Fin n → M →+ ℤ) (x : Fin n → M), ∑ i, u i (x i) = 1

private lemma single {M : Type*} [AddCommGroup M] (u : M →+ ℤ) (x : M) (h : u x = 1) :
    reaches M := ⟨1,fun _ => u,fun _ => x,by simpa using h⟩

theorem reach : reaches (ℤ × ℤ) ∧ ¬ reaches ℚ ∧ reaches (zmultiples (6:ℤ)) ∧
    ¬ reaches (ZMod 6) := by
  let e := zmultiplesEquivInt (by decide : (6:ℤ) ≠ 0)
  refine ⟨single (AddMonoidHom.fst ℤ ℤ) (1,0) rfl,?_,
    single e.toAddMonoidHom (e.symm 1) (e.apply_symm_apply 1),?_⟩
  · rintro ⟨n,u,x,h⟩
    exact false_faithful.2.2.2.2.2.1 n u x h
  · have zero (u : ZMod 6 →+ ℤ) (x : ZMod 6) : u x = 0 := by
      have h := map_nsmul u 6 x
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero] at h
      change 0 = (6 : ℕ) • u x at h
      norm_num [nsmul_eq_mul] at h
      exact h
    rintro ⟨n,u,x,h⟩
    simp [zero] at h

def knows (M : Type*) [AddCommGroup M] : Prop :=
  ∀ t : M →+ M, (∀ (f : M →+ M) (x : M), t (f x) = f (t x)) →
    ∃ r : ℤ, ∀ x : M, t x = r • x

lemma cyclic (t : ZMod 12 →+ ZMod 12) : ∃ r : ℤ, ∀ x, t x = r • x := by
  obtain ⟨r,hr⟩ := ZMod.intCast_surjective (t 1)
  refine ⟨r,fun x => ?_⟩
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  calc
    t (n : ZMod 12) = t (n • (1 : ZMod 12)) := by rw [zsmul_eq_mul,mul_one]
    _ = r • (n : ZMod 12) := by rw [map_zsmul,← hr,zsmul_eq_mul,zsmul_eq_mul,mul_comm]

theorem groups : knows (ℤ × ℚ) ∧ ¬ knows ℚ ∧ knows (ZMod 12) ∧ knows (Fin 3 → ℤ) := by
  refine ⟨false_faithful.2.2.2.2.2.2,fun h => not_integer (h half half_comm),
    fun t _ => cyclic t,?_⟩
  intro t ht
  exact (int_value (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) 0).toAddMonoidHom
    (fun _ => 1) rfl t ht).exists

lemma rational (f : ℚ →+ ℚ) (x : ℚ) : f x = x * f 1 := by
  apply mul_left_cancel₀ (show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)
  rw [← nsmul_eq_mul, ← map_nsmul,nsmul_eq_mul,mul_comm (x.den : ℚ) x,
    Rat.mul_den_eq_num,← mul_assoc,mul_comm (x.den : ℚ) x,Rat.mul_den_eq_num]
  simpa [zsmul_eq_mul] using map_zsmul f x.num (1:ℚ)

theorem counterexample : (∀ (f : ℚ →+ ℚ) (x : ℚ), f x = x * f 1) ∧ ¬ Claim ∧
    (∀ r : ℤ, (∀ x : ℚ, r • x = 0) → r = 0) ∧
    (∀ (f : ℚ →+ ℚ) (x : ℚ), half (f x) = f (half x)) ∧
    (¬ ∃ r : ℤ, ∀ x : ℚ, half x = r • x) :=
  ⟨rational,false_faithful.1,faithful,half_comm,not_integer⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Groups
