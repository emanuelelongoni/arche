import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.General

variable {n m : ℕ}

def Good (h : m ∣ n) (e : ZMod n) :=
  ZMod.castHom h (ZMod m) e = 1 ∧ (m : ZMod n) * e = 0

lemma criterion (hm : 0 < m) (h : m ∣ n) :
    (∃ e, Good h e) ↔ (n/m).Coprime m := by
  let l := n/m
  have eq : m * l = n := Nat.mul_div_cancel' h
  rw [← ZMod.isUnit_iff_coprime]
  constructor
  · rintro ⟨e,he,hk⟩
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective e
    have div : (l:ℤ) ∣ b := by
      have hh : (n:ℤ) ∣ (m:ℤ) * b := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hk
      rw [← eq, Nat.cast_mul] at hh
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hm.ne' : (m:ℤ) ≠ 0)).mp hh
    obtain ⟨a,rfl⟩ := div
    rw [map_intCast,Int.cast_mul,Int.cast_natCast] at he
    exact IsUnit.of_mul_eq_one _ he
  · intro hu
    obtain ⟨e,he⟩ := ZMod.castHom_surjective h (↑hu.unit⁻¹ : ZMod m)
    refine ⟨(l : ZMod n) * e, ?_, ?_⟩
    · rw [map_mul, map_natCast, he]
      exact hu.unit.mul_inv
    · rw [← mul_assoc, ← Nat.cast_mul, eq, ZMod.natCast_self, zero_mul]

lemma acts {h : m ∣ n} {e : ZMod n} (he : Good h e)
    {A : Type*} [AddCommGroup A] [Module (ZMod n) A] (a : A) (ha : m • a = 0) :
    e • a = a := by
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (e-1)
  have div : (m:ℤ) ∣ b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← map_intCast (ZMod.castHom h (ZMod m)), hb, map_sub, he.1, map_one, sub_self]
  obtain ⟨d,rfl⟩ := div
  apply sub_eq_zero.mp
  have zero : (e-1) • a = 0 := by
    rw [← hb, Int.cast_mul, mul_comm, mul_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul, ha, smul_zero]
  simpa [sub_smul] using zero

theorem certificate (n m : ℕ) (_hn : 0 < n) (hm : 0 < m) (h : m ∣ n) :
    ((∃ e, Good h e) ↔ (n/m).Coprime m) ∧
    (∀ e f, Good h e → Good h f → e = f) ∧
    (∀ e, Good h e → e*e = e) ∧
    (∀ e, Good h e → ∀ {M N : Type*} [AddCommGroup M] [AddCommGroup N]
      [Module (ZMod n) M] [Module (ZMod n) N] (μ : M →ₗ[ZMod n] N) (y : M),
      m • μ y = 0 → μ (e • y) = μ y ∧ m • (e • y) = 0) := by
  have fixes (e f : ZMod n) (he : Good h e) (hf : Good h f) : e * f = f :=
    acts he f (by rw [nsmul_eq_mul]; exact hf.2)
  refine ⟨criterion hm h, ?_, fun e he => fixes e e he he, ?_⟩
  · intro e f he hf
    exact (fixes f e hf he).symm.trans ((mul_comm f e).trans (fixes e f he hf))
  · intro e he M N _ _ _ _ μ y hy
    refine ⟨(map_smul μ e y).trans (acts he _ hy), ?_⟩
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ← mul_smul, he.2, zero_smul]

end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.General
