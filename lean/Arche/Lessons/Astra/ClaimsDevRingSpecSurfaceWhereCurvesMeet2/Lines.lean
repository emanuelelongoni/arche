import Mathlib
import Arche.Lessons.Next.N1Shape.CurvesMeet

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Lines

open Polynomial Arche.Lessons.Next.N1Shape.CurvesMeet

def meet (f g : ℤ[X]) := {P : PrimeSpectrum ℤ[X] | f ∈ P.asIdeal ∧ g ∈ P.asIdeal}

/-- The different prime divisors, once each, parameterise the points. -/
theorem card (f : ℤ[X]) (a : ℤ) (hf : f.eval a ≠ 0) :
    (meet f (X - C a)).Finite ∧ (meet f (X - C a)).ncard = (f.eval a).natAbs.primeFactors.card := by
  let D := (f.eval a).natAbs.primeFactors
  have spec (p : D) : (p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ∣ f.eval a := by
    obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp p.2
    exact ⟨hp,Int.natCast_dvd.mpr hd⟩
  let point (p : D) : PrimeSpectrum ℤ[X] :=
    ⟨_,line_prime a (spec p).1⟩
  have divides (p q : D) (h : point p = point q) : (p : ℕ) ∣ (q : ℕ) := by
    have m : C ((q : ℕ) : ℤ) ∈ (point p).asIdeal := by
      rw [h]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have d := (mem_line a ((p : ℕ) : ℤ) _).mp m
    rw [eval_C] at d
    exact Int.natCast_dvd_natCast.mp d
  have hi : Function.Injective point := fun p q h =>
    Subtype.ext (Nat.dvd_antisymm (divides p q h) (divides q p h.symm))
  have eq : meet f (X - C a) = Set.range point := by
    ext P
    constructor
    · rintro ⟨hp,hq⟩
      obtain ⟨p,pr,dv,e⟩ := (on_line f a hf P.asIdeal).mp ⟨P.isPrime,hp,hq⟩
      have h : p ∈ D := Nat.mem_primeFactors.mpr
        ⟨pr,Int.natCast_dvd.mp dv,Int.natAbs_ne_zero.mpr hf⟩
      exact ⟨⟨p,h⟩,PrimeSpectrum.ext e.symm⟩
    rintro ⟨p,rfl⟩
    exact ((on_line f a hf (point p).asIdeal).mpr
      ⟨p,(spec p).1,(spec p).2,rfl⟩).2
  refine ⟨eq.symm ▸ Set.finite_range point, ?_⟩
  rw [eq,Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem meet_a_line :
    (meet (X^2 + 1) (X - 8)).ncard = 2 ∧
    (meet (X^2 + 2) (X - 4)).ncard = 2 ∧
    (meet (X^2 + X + 1) (X - 3)).ncard = 1 ∧
    (meet (X^2 + 1) X).ncard = 0 ∧ meet (X^2 + 1) X = ∅ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [show (X - 8 : ℤ[X]) = X - C 8 by simp, (card _ _ (by norm_num)).2]
    norm_num
    rw [show 65 = 5*13 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 5 by decide).primeFactors,(show Nat.Prime 13 by decide).primeFactors]
    decide
  · rw [show (X - 4 : ℤ[X]) = X - C 4 by simp, (card _ _ (by norm_num)).2]
    norm_num
    rw [show 18 = 2*3^2 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors,Nat.primeFactors_prime_pow (by decide) Nat.prime_three]
    decide
  · rw [show (X - 3 : ℤ[X]) = X - C 3 by simp, (card _ _ (by norm_num)).2]
    norm_num
  · have empty : meet (X^2 + 1) X = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro P ⟨hF,hX⟩
      have one : (1 : ℤ[X]) ∈ P.asIdeal := by
        simpa [← sq] using P.asIdeal.sub_mem hF (P.asIdeal.mul_mem_left X hX)
      exact P.isPrime.ne_top (Ideal.eq_top_iff_one P.asIdeal |>.mpr one)
    exact ⟨by rw [empty, Set.ncard_empty], empty⟩

end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Lines
