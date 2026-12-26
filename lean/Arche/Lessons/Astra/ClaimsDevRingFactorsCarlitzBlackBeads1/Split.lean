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
    ext <;> simp
    nlinarith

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

private theorem combine {a b c d z : W} (u v r s : W)
    (h : z = u*a + v*b + r*c + s*d) : z ∈ Ideal.span {a,b,c,d} := by
  rw [h]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

private theorem principal {a b c d z : W} (e f g i u v r s : W)
    (h₁ : a*c = z*e) (h₂ : a*d = z*f) (h₃ : b*c = z*g) (h₄ : b*d = z*i)
    (h : z = u*(a*c) + v*(a*d) + r*(b*c) + s*(b*d)) :
    Ideal.span {a,b} * Ideal.span {c,d} = Ideal.span {z} := by
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_span_singleton]
    exact ⟨⟨e,h₁⟩, ⟨f,h₂⟩, ⟨g,h₃⟩, ⟨i,h₄⟩⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (combine u v r s h))

theorem product : P * Q = Ideal.span {(3 : W)} := by
  unfold P Q
  apply principal 3 ⟨-1,1⟩ ⟨1,1⟩ (-5) 2 0 0 1 <;> decide

theorem two : T ^ 2 = Ideal.span {(2 : W)} := by
  rw [pow_two,T]
  apply principal 2 ⟨0,1⟩ ⟨0,1⟩ (-7) 4 0 0 1 <;> decide

theorem square : P ^ 2 = Ideal.span {(9 : W), (⟨-2,1⟩ : W)} := by
  rw [pow_two, P, Ideal.span_pair_mul_span_pair, le_antisymm_iff, Ideal.span_le, Ideal.span_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  refine ⟨⟨Ideal.mem_span_pair.mpr ⟨1,0,by decide⟩, Ideal.mem_span_pair.mpr ⟨1,3,by decide⟩,
    Ideal.mem_span_pair.mpr ⟨1,3,by decide⟩, Ideal.mem_span_pair.mpr ⟨-1,2,by decide⟩⟩,
    combine 1 0 0 0 (by decide), combine (-2) 1 0 (-1) (by decide)⟩

theorem fourth : P ^ 4 = Ideal.span {(⟨5,2⟩ : W)} := by
  rw [show 4 = 2*2 by rfl, pow_mul, square, pow_two]
  apply principal ⟨5,-2⟩ ⟨2,1⟩ ⟨2,1⟩ (-2) 1 2 0 4 <;> decide

theorem link : T * P ^ 2 = Ideal.span {(⟨2,-1⟩ : W)} := by
  rw [T, square]
  apply principal ⟨2,1⟩ (-2) ⟨-7,1⟩ ⟨0,-1⟩ (-1) (-5) 1 0 <;> decide

theorem square_nonprincipal : ¬ ∃ x : W, P ^ 2 = Ideal.span {x} := by
  rintro ⟨x,hx⟩
  have he : Ideal.span {(⟨5,2⟩ : W)} = Ideal.span {x ^ 2} := by
    rw [← fourth, show 4 = 2*2 by rfl, pow_mul, hx, Ideal.span_singleton_pow]
  have hi := (Ideal.span_singleton_eq_span_singleton.mp he).irreducible
    (irreducible_81 (by decide) (three_not_dvd 2))
  have hu := (hi.isUnit_or_isUnit (pow_two x)).elim id id
  exact hi.not_isUnit (hu.pow 2)

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Split
