import Arche.Lessons.Rings.GaussianAxes

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Far
open Arche.Gauss

def Conditions (w : GaussianInt) := 1+i ∣ w ∧ 2+i ∣ w+1 ∧ (3 : G) ∣ w+i

private lemma sqN (z : G) : ‖(z : ℂ)‖ ^ 2 = (N z : ℝ) := by
  rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm, N]
  have h : (z.norm.natAbs : ℤ) = z.norm := by have := GaussianInt.norm_nonneg z; omega
  simpa only [Int.cast_natCast] using congrArg (fun m : ℤ => (m : ℝ)) h.symm

private lemma large {z d : G} (hd : d ∣ z) (hn : 1 < N d) (hu : N d ≤ 9)
    (hz : 3 < ‖(z : ℂ)‖) :
    (∃ q, z = d*q ∧ ¬ IsUnit q) ∧ ¬ Prime z := by
  have lt : N d < N z := by
    have u : (N d : ℝ) ≤ 9 := by exact_mod_cast hu
    have v : (N d : ℝ) < N z := by nlinarith [sqN z]
    exact_mod_cast v
  obtain ⟨q,rfl⟩ := hd
  have hq : ¬ IsUnit q := by
    intro h
    rw [normMul,unit.mpr h,mul_one] at lt
    exact lt.false
  exact ⟨⟨q,rfl,hq⟩,fun p => (p.irreducible.isUnit_or_isUnit rfl).elim
    (fun h => hn.ne (unit.mpr h).symm) hq⟩

theorem far_enough_out :
    (∀ w : GaussianInt, Conditions w → 4 < ‖(w : ℂ)‖ →
      3 < ‖(w : ℂ)‖ ∧ 3 < ‖((w+1 : G) : ℂ)‖ ∧ 3 < ‖((w+i : G) : ℂ)‖ ∧
      (∃ q, w = (1+i)*q ∧ ¬ IsUnit q) ∧
      (∃ q, w+1 = (2+i)*q ∧ ¬ IsUnit q) ∧
      (∃ q, w+i = (3:G)*q ∧ ¬ IsUnit q) ∧
      ¬ Prime w ∧ ¬ Prime (w+1) ∧ ¬ Prime (w+i)) ∧
    (let w : G := -3-i
     Conditions w ∧ w ≠ 0 ∧ ‖(w : ℂ)‖ = Real.sqrt 10 ∧ 3 < ‖(w : ℂ)‖ ∧
       w+1 = -2-i ∧ Prime (w+1)) := by
  constructor
  · rintro w ⟨h₀,h₁,hi⟩ hw
    have far (u : G) (hu : N u = 1) : 3 < ‖((w+u : G) : ℂ)‖ := by
      have un : ‖(u : ℂ)‖ = 1 := by
        have sq := sqN u
        rw [hu, Nat.cast_one] at sq
        nlinarith [norm_nonneg (u : ℂ)]
      have h := norm_sub_le ((w+u : G) : ℂ) (u : ℂ)
      rw [un,GaussianInt.toComplex_add,add_sub_cancel_right] at h
      rw [GaussianInt.toComplex_add]
      linarith
    have a : 3 < ‖(w : ℂ)‖ := by linarith
    have b := far 1 rfl
    have c := far i rfl
    obtain ⟨x,hx⟩ := large h₀ (by decide) (by decide) a
    obtain ⟨y,hy⟩ := large h₁ (by decide) (by decide) b
    obtain ⟨z,hz⟩ := large hi (by decide) (by decide) c
    exact ⟨a,b,c,x,y,z,hx,hy,hz⟩
  · let w : G := -3-i
    have sq := sqN w
    rw [show N w = 10 from rfl] at sq
    norm_num at sq
    have gt : 3 < ‖(w : ℂ)‖ := by nlinarith [norm_nonneg (w : ℂ)]
    refine ⟨⟨⟨⟨-2,1⟩,rfl⟩,⟨-1,rfl⟩,⟨-1,rfl⟩⟩,?_,?_,gt,rfl,normPrime ?_⟩
    · change w ≠ 0
      intro eq
      norm_num [eq,GaussianInt.toComplex_zero] at gt
    · exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr sq.symm |>.symm
    · exact (by decide : Nat.Prime 5)

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Far
