import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.Clock

open LocalizedModule
open scoped nonZeroDivisors
attribute [local instance 2000] OreLocalization.instModuleOfIsScalarTower

def outside (p : ℕ) [hp : Fact p.Prime] : Submonoid ℤ :=
  have : (Ideal.span {(p : ℤ)}).IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp.out)
  (Ideal.span {(p : ℤ)}).primeCompl

private theorem allowed (p : ℕ) [Fact p.Prime] (s : ℤ) :
    s ∈ outside p ↔ ¬ (p : ℤ) ∣ s := by
  change s ∉ Ideal.span {(p : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton]

private theorem iso (S : Submonoid ℤ) (n : ℕ) (hn : n ∣ 12) (k : ℤ) (hk : k ∈ S)
    (hkn : k * n = 12) (hu : ∀ s ∈ S, IsCoprime (n : ℤ) s) :
    ∃ e : LocalizedModule S (ZMod 12) ≃ₗ[ℤ] ZMod n, ∀ a : ℤ, e (mk (a : ZMod 12) 1) = a := by
  let f := (ZMod.castHom hn (ZMod n)).toAddMonoidHom.toIntLinearMap
  have hf (a : ℤ) : f a = (a : ZMod n) := map_intCast (ZMod.castHom hn (ZMod n)) a
  have : IsLocalizedModule S f := by
    constructor
    · intro s
      have h := (ZMod.isUnit_intCast_iff_isCoprime s.val n).mpr (hu _ s.property)
      have h' := h.map (Algebra.lmul ℤ (ZMod n))
      simpa using h'
    · intro y
      obtain ⟨a,rfl⟩ := ZMod.intCast_surjective y
      exact ⟨(a,1), by simp [hf]⟩
    · intro x y he
      obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
      rw [hf, hf, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
      refine ⟨⟨k,hk⟩, ?_⟩
      change k • (a : ZMod 12) = k • (b : ZMod 12)
      rw [zsmul_eq_mul, zsmul_eq_mul, ← Int.cast_mul, ← Int.cast_mul,
        ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub]
      norm_num
      rw [← hkn]
      exact mul_dvd_mul_left k he
  exact ⟨IsLocalizedModule.iso S f, fun a => by rw [IsLocalizedModule.iso_mk_one, hf]⟩

private theorem trivial_clock (S : Submonoid ℤ) (h : 12 ∈ S) :
    Subsingleton (LocalizedModule S (ZMod 12)) := by
  have hz (x : ZMod 12) : (12 : ℤ) • x = 0 := by
    rw [zsmul_eq_mul, show ((12 : ℤ) : ZMod 12) = 0 by decide, zero_mul]
  constructor
  intro x y
  induction x, y using LocalizedModule.induction_on₂
  exact mk_eq.mpr ⟨⟨12,h⟩, by simp only [Submonoid.mk_smul, hz]⟩

theorem m2 :
    (∃ e : LocalizedModule (outside 2) (ZMod 12) ≃ₗ[ℤ] ZMod 4,
      ∀ a : ℤ, e (mk (a : ZMod 12) 1) = a) ∧
    (∃ e : LocalizedModule (outside 3) (ZMod 12) ≃ₗ[ℤ] ZMod 3,
      ∀ a : ℤ, e (mk (a : ZMod 12) 1) = a) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], 3 < p → Subsingleton (LocalizedModule (outside p) (ZMod 12))) ∧
    Subsingleton (LocalizedModule ℤ⁰ (ZMod 12)) := by
  refine ⟨iso _ 4 (by decide) 3 ((allowed _ _).mpr (by decide)) (by decide) ?_,
    iso _ 3 (by decide) 4 ((allowed _ _).mpr (by decide)) (by decide) ?_, ?_,
    trivial_clock _ (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide))⟩
  · intro s hs
    have hc := (show Prime (2 : ℤ) by norm_num).coprime_iff_not_dvd.mpr ((allowed _ _).mp hs)
    exact hc.pow_left (m := 2)
  · intro s hs
    exact (show Prime (3 : ℤ) by norm_num).coprime_iff_not_dvd.mpr ((allowed _ _).mp hs)
  · intro p hp h3
    apply trivial_clock
    rw [allowed]
    intro hd
    have hd' : p ∣ 12 := by exact_mod_cast hd
    rcases hp.out.dvd_mul.mp (show p ∣ 2^2 * 3 from hd') with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.out.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.Clock
