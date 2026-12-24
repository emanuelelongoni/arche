import Mathlib
import Arche.Lessons.QuadraticIdeals.Rabinowitsch
namespace Arche.Lessons.QuadraticIdeals.NotEuclidean
open QuadraticAlgebra Ideal
abbrev R := QuadraticAlgebra ℤ (-5) 1

instance : Fact (¬ IsSquare (discr (-5 : ℤ) 1)) := by
  constructor
  rintro ⟨x,h⟩
  norm_num [discr] at h
  nlinarith [sq_nonneg x]

instance : Fact (Int.IsFundamentalDiscr (discr (-5 : ℤ) 1)) := by
  constructor
  change Int.IsFundamentalDiscr (-19)
  refine ⟨by decide,fun x h => by omega,fun p hp _ dv => ?_⟩
  have t := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow,Int.natAbs_natCast] at t
  change p^2 ∣ 19 at t
  have le := Nat.le_of_dvd (by decide : 0 < 19) t
  have := hp.two_le
  have : p ≤ 4 := by nlinarith
  interval_cases p <;> revert t <;> decide

instance : IsDedekindDomain R := by
  let : Ring.DimensionLEOne R := Ring.DimensionLEOne.of_isIntegral ℤ R
  let : IsNoetherianRing R := IsNoetherianRing.of_finite ℤ R
  exact {}

/-- nt.ideals.not-euclidean.proof, step 1. Small norms and units. -/
theorem small (z : R) (h : (QuadraticAlgebra.norm z).natAbs ≤ 3) :
    z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨x,y⟩ := z
  simp [norm_def] at h
  have t : x*x+x*y+ 5*y*y ≤ 3 := by omega
  have e : y = 0 := by
    by_contra hy
    have : 1 ≤ y^2 := by have := sq_pos_of_ne_zero hy; omega
    nlinarith [sq_nonneg (2*x+y)]
  subst y
  have l : -1 ≤ x := by nlinarith
  have u : x ≤ 1 := by nlinarith
  interval_cases x <;> decide

def Division (δ : {z : R // z ≠ 0} → ℕ) :=
  ∀ (a : R) (b : {z : R // z ≠ 0}), ∃ q r : R, a = q*b.val+r ∧
    (r = 0 ∨ ∃ h : r ≠ 0, δ ⟨r,h⟩ < δ b)

/-- nt.ideals.not-euclidean.proof, step 2. A least nonunit forces at most three residues. -/
theorem noDivision : ¬ ∃ δ, Division δ := by
  classical
  rintro ⟨δ,H⟩
  have ex : ∃ n, ∃ b : {z : R // z ≠ 0}, ¬ IsUnit b.val ∧ δ b = n := by
    refine ⟨_,⟨2,by decide⟩,?_,rfl⟩
    rw [isUnit_iff_norm_isUnit,Int.isUnit_iff]
    decide
  obtain ⟨b,hb,eq⟩ := Nat.find_spec ex
  let I := span ({b.val} : Set R)
  let f : Fin 3 → R ⧸ I := ![0,1,-1]
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨q,r,e,l⟩ := H a b
    have m : Ideal.Quotient.mk I a = Ideal.Quotient.mk I r := by
      rw [Ideal.Quotient.eq, e,add_sub_cancel_right]
      exact mem_span_singleton.mpr (dvd_mul_left _ _)
    rw [m]
    have s : r = 0 ∨ r = 1 ∨ r = -1 := by
      rcases l with h|⟨h,t⟩
      · exact .inl h
      have u : IsUnit r := by
        by_contra v
        have := Nat.find_min' ex (m:=δ ⟨r,h⟩) ⟨⟨r,h⟩,v,rfl⟩
        omega
      apply small
      rw [isUnit_iff_norm_isUnit,Int.isUnit_iff] at u
      rcases u with u|u <;> rw [u] <;> decide
    rcases s with rfl|rfl|rfl
    · exact ⟨0,by simp [f]⟩
    · exact ⟨1,by simp [f]⟩
    · exact ⟨2,by simp [f]⟩
  have bound : absNorm I ≤ 3 := by
    rw [absNorm_apply]
    change Nat.card (R ⧸ I) ≤ 3
    simpa using Nat.card_le_card_of_surjective f sur
  unfold I at bound
  rw [absNorm_span_singleton,Algebra.norm_quadraticAlgebra_apply] at bound
  rcases small b.val bound with z|z|z
  · exact b.property z
  · exact hb (z.symm ▸ isUnit_one)
  · apply hb; rw [z]; exact isUnit_one.neg


/-- nt.ideals.not-euclidean.proof. Apply the q = 5 criterion before excluding division. -/
theorem principalNotEuclidean : IsPrincipalIdealRing R ∧ ¬ ∃ δ, Division δ :=
  ⟨Rabinowitsch.nineteen,noDivision⟩
end Arche.Lessons.QuadraticIdeals.NotEuclidean
