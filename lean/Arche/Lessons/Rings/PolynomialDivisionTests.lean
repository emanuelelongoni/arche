import Arche.Lessons.Rings.RightDivision
import Arche.Lessons.Rings.Euclid

namespace Arche.RightDivision
open Polynomial Arche.Lessons.Rings.Euclid

theorem modFour : ¬ ∃ (q : (ZMod 4)[X]) (r : ZMod 4), X = q*(C 2*X) + C r := by
  rintro ⟨q,r,h⟩
  rw [← mul_assoc] at h
  have c := congrArg (fun p : (ZMod 4)[X] => p.coeff 0) h
  simp at c
  rw [← c,map_zero,add_zero] at h
  have d := congrArg (fun p : (ZMod 4)[X] => p.coeff (0+1)) h
  simp only [coeff_mul_X,coeff_mul_C] at d
  change (X : (ZMod 4)[X]).coeff 1 = q.coeff 0 * 2 at d
  rw [coeff_X_one] at d
  exact (by decide : ∀ x : ZMod 4, 1 ≠ x*2) _ d

variable (R : Type*) [Ring R]

def Full := ∀ f g : R[X], g ≠ 0 → ∃ q r, Good f g q r

theorem criterion : Full R ↔ ∀ a : R, a ≠ 0 → IsUnit a := by
  constructor
  · intro h
    have left : ∀ a : R, a ≠ 0 → ∃ b, b*a = 1 := by
      intro a ha
      obtain ⟨q,r,e,lt⟩ := h 1 (C a) (by simpa)
      rw [degree_C ha] at lt
      have zr : r = 0 := by
        by_contra hn
        rw [degree_eq_natDegree hn] at lt
        exact lt.not_ge (Nat.cast_nonneg _)
      rw [zr,add_zero] at e
      exact ⟨q.coeff 0,by simpa using congrArg (fun p : R[X] => p.coeff 0) e.symm⟩
    intro a ha
    obtain ⟨b,hb⟩ := left a ha
    have bn : b ≠ 0 := by
      intro t
      have z : (0:R) = 1 := by simpa [t] using hb
      exact ha (by rw [← mul_one a,← z,mul_zero])
    obtain ⟨c,hc⟩ := left b bn
    have eq : c = a := by rw [← mul_one c,← hb,← mul_assoc,hc,one_mul]
    exact ⟨⟨a,b,eq ▸ hc,hb⟩,rfl⟩
  · intro h f g hg
    obtain ⟨q,r,good,_⟩ := division f g hg (h _ (mt leadingCoeff_eq_zero.mp hg))
    exact ⟨q,r,good⟩

theorem fieldTest (A : Type*) [CommRing A] [Nontrivial A] :
    Full A ↔ IsField A := by
  rw [criterion]
  constructor
  · intro all
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro a ha
    obtain ⟨u,rfl⟩ := all a ha
    exact ⟨↑(u⁻¹),u.val_inv⟩
  · intro h a ha
    obtain ⟨b,e⟩ := h.mul_inv_cancel ha
    exact IsUnit.of_mul_eq_one b e

/-- A constant divisor detects a field directly in the commutative case. -/
theorem fieldExercise (A : Type*) [CommRing A] [Nontrivial A] :
    Full A ↔ IsField A := by
  constructor
  · intro h
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro a ha
    obtain ⟨q,r,e,lt⟩ := h 1 (C a) (by simpa)
    rw [degree_C ha] at lt
    have zr : r = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at lt
      exact lt.not_ge (Nat.cast_nonneg _)
    rw [zr,add_zero] at e
    have inverse : q.coeff 0 * a = 1 :=
      by simpa using congrArg (fun p : A[X] => p.coeff 0) e.symm
    exact ⟨q.coeff 0,(mul_comm _ _).trans inverse⟩
  · intro h f g hg
    obtain ⟨b,e⟩ := h.mul_inv_cancel (mt leadingCoeff_eq_zero.mp hg)
    obtain ⟨q,r,good,_⟩ := division f g hg (IsUnit.of_mul_eq_one b e)
    exact ⟨q,r,good⟩

theorem euclidean (K : Type*) [Field K] :
    IsDomain K[X] ∧ IsPair (fun a : Nonzero K[X] => a.val.natDegree) := by
  refine ⟨inferInstance,?_,?_⟩
  · intro a b
    change a.val.natDegree ≤ (a.val*b.val).natDegree
    rw [natDegree_mul a.property b.property]
    omega
  · intro a b
    obtain ⟨q,r,e,lt⟩ := (criterion K).mpr (fun _ hn => isUnit_iff_ne_zero.mpr hn)
      b a.val a.property
    refine ⟨q,r,e,?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    exact Or.inr ⟨hr,natDegree_lt_natDegree hr lt⟩

theorem fullDivision :
    (Full R ↔ ∀ a : R, a ≠ 0 → IsUnit a) ∧
    (∀ K : Type*, [Field K] → IsDomain K[X] ∧ IsPair (fun a : Nonzero K[X] => a.val.natDegree)) :=
  ⟨criterion R,fun K _ => euclidean K⟩

theorem obstruction : IsDomain ℤ ∧ UniqueFactorizationMonoid ℤ[X] ∧
    (¬ ∃ q r, Good (1 : ℤ[X]) (C 2) q r) ∧ ¬ Full ℤ := by
  suffices n : ¬ ∃ q r, Good (1 : ℤ[X]) (C 2) q r from
    ⟨inferInstance,inferInstance,n,fun h => n (h 1 (C 2) (by simp))⟩
  rintro ⟨q,r,e,lt⟩
  rw [degree_C (by decide : (2 : ℤ) ≠ 0)] at lt
  have zr : r = 0 := by
    by_contra hn
    rw [degree_eq_natDegree hn] at lt
    exact lt.not_ge (Nat.cast_nonneg _)
  rw [zr,add_zero] at e
  have eq : (1:ℤ) = q.coeff 0 * 2 := by simpa using congrArg (fun p : ℤ[X] => p.coeff 0) e
  omega

end Arche.RightDivision
