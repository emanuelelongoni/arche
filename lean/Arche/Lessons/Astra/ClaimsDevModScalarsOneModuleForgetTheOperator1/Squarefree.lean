import Arche.Lessons.Next.N1Near.Squarefree

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Squarefree
open Arche.Lessons.Next.N1Near.Squarefree
noncomputable section

private def unit : M := ⟨1, 1, 1, good_one, by simp⟩
private def inv (p : ℕ) (hp : p.Prime) : M := ⟨1/p, inv_mem hp⟩

private theorem scale (p : ℕ) (hp : p.Prime) : p • inv p hp = unit := by
  apply Subtype.ext
  change p • (1 / (p:ℚ)) = 1
  rw [nsmul_eq_mul, mul_one_div, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]

private theorem clear (x : M) : (x : ℚ).den • x = (x : ℚ).num • unit := by
  apply Subtype.ext
  change (x : ℚ).den • (x : ℚ) = (x : ℚ).num • (1:ℚ)
  rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm, Rat.mul_den_eq_num]

private theorem den_dvd {x : ℚ} {a : ℤ} {b : ℕ} (e : x = a/b) : x.den ∣ b := by
  have h := Rat.den_dvd a (b:ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← e] at h
  exact Int.natCast_dvd_natCast.mp h

private theorem vanish (f : M →+ ℤ) : f = 0 := by
  have h : f unit = 0 := by
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes ((f unit).natAbs + 1)
    have hd : (p:ℤ) ∣ f unit := ⟨f (inv p hpr), by rw [← nsmul_eq_mul, ← map_nsmul, scale]⟩
    exact Int.eq_zero_of_abs_lt_dvd hd (by rw [Int.abs_eq_natAbs]; omega)
  ext x
  have e := congrArg f (clear x)
  rw [map_nsmul, map_zsmul, h, smul_zero, nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (x : ℚ).den_ne_zero)

private theorem integral (f : M →+ M) : (f unit : ℚ).den = 1 := by
  by_contra hb
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hb
  obtain ⟨a,b,hb',e⟩ := times_prime hp (f (inv p hp)).property
  have h : (f unit : ℚ) = a / b := by
    rw [← scale p hp, map_nsmul]
    change p • (f (inv p hp) : ℚ) = _
    rw [nsmul_eq_mul, e]
  exact hb' (hd.trans (den_dvd h))

theorem certificate :
    (∀ x : ℚ, x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p^2 ∣ x.den) ∧
    (∀ f : M →+ ℤ, f = 0) ∧
    (∀ f : M →+ M, ∃ n : ℤ, ∀ x, f x = n • x) := by
  refine ⟨fun x => ⟨?_, ?_⟩, vanish, fun f => ⟨(f unit : ℚ).num, fun x => ?_⟩⟩
  · rintro ⟨a,b,hb,e⟩ p hp hd
    exact hb.2 p hp (hd.trans (den_dvd e))
  · intro h
    exact ⟨x.num,x.den,⟨x.den_pos,h⟩,(Rat.num_div_den x).symm⟩
  · have hu := clear (f unit)
    rw [integral, one_smul] at hu
    have e := congrArg f (clear x)
    rw [map_nsmul, map_zsmul, hu, smul_comm, ← clear, smul_comm] at e
    exact smul_right_injective M (x : ℚ).den_ne_zero e

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Squarefree
