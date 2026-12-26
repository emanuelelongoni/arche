import Arche.Lessons.Next.N1Circle.Numbers
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Split

open Arche.Lessons.Next.N1Circle.Numbers Ideal

def P : Ideal W := Ideal.span {(3 : W), (⟨1,1⟩ : W)}
def Q : Ideal W := Ideal.span {(3 : W), (⟨-1,1⟩ : W)}
def T : Ideal W := Ideal.span {(2 : W), (⟨0,1⟩ : W)}

private theorem evaluation (p : ℕ) (c : ℤ)
    (h : (-(c : ZMod p)) * (-c) = ((-14 : ℤ) : ZMod p)) :
    Ideal.span {(p : W), (⟨c,1⟩ : W)} =
      RingHom.ker (Zsqrtd.lift (d := -14) ⟨-(c : ZMod p), h⟩) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    simp [Set.insert_subset_iff, RingHom.mem_ker, Zsqrtd.lift_apply_apply]
  · intro z hz
    rw [RingHom.mem_ker, Zsqrtd.lift_apply_apply] at hz
    have hz' : ((z.re - z.im * c : ℤ) : ZMod p) = 0 := by
      simpa [sub_eq_add_neg] using hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz'
    refine Ideal.mem_span_pair.mpr ⟨k, z.im, ?_⟩
    ext <;> simp <;> nlinarith

theorem P_prime : P.IsPrime := by
  rw [P, ← Nat.cast_ofNat (R := W) (n := 3), evaluation 3 1 (by decide)]
  exact RingHom.ker_isPrime _

theorem Q_prime : Q.IsPrime := by
  rw [Q, ← Nat.cast_ofNat (R := W) (n := 3), evaluation 3 (-1) (by decide)]
  exact RingHom.ker_isPrime _

theorem T_prime : T.IsPrime := by
  rw [T, ← Nat.cast_ofNat (R := W) (n := 2), evaluation 2 0 (by decide)]
  exact RingHom.ker_isPrime _

theorem distinct : P ≠ Q := by
  intro h
  have ha : (⟨1,1⟩ : W) ∈ P := Ideal.subset_span (by simp)
  rw [h, Q, ← Nat.cast_ofNat (R := W) (n := 3), evaluation 3 (-1) (by decide),
      RingHom.mem_ker, Zsqrtd.lift_apply_apply] at ha
  exact (by decide : ¬ ((1 : ℤ) : ZMod 3) + ((1 : ℤ) : ZMod 3) * -((-1 : ℤ) : ZMod 3) = 0) ha

private theorem pair_ne {a b : W} (ha : a ≠ 0) : Ideal.span {a,b} ≠ 0 := by
  intro h
  have hm : a ∈ Ideal.span {a,b} := Ideal.subset_span (by simp)
  rw [h] at hm
  exact ha hm

theorem P_ne : P ≠ 0 := pair_ne (by decide)
theorem Q_ne : Q ≠ 0 := pair_ne (by decide)
theorem T_ne : T ≠ 0 := pair_ne (by decide)
