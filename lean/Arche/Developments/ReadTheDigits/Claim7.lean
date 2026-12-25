import Arche.Lessons.Next.N1Factoring.Digits
import Mathlib.Analysis.Polynomial.CauchyBound

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.factoring.prime-digits.read-the-digits`: one prime value
far from the zeros proves that a polynomial is irreducible, and the coefficients say how far is far
enough.
-/

open Polynomial Finset
open Arche.Lessons.Next.N1Factoring

/-- `H` is the greatest of the numbers `|a_k| / |a_n|` for `k < n`, where `n` is the degree of `f`
and the `a_k` are its coefficients. -/
def IsRatioBound (f : ℤ[X]) (H : ℝ) : Prop :=
  IsGreatest ((fun k => |(f.coeff k : ℝ)| / |(f.coeff f.natDegree : ℝ)|) '' Set.Iio f.natDegree) H

/-- Every complex zero is smaller than `H + 1`. -/
theorem zero_lt {f : ℤ[X]} (hf : 1 ≤ f.natDegree) {H : ℝ} (hH : IsRatioBound f H) {z : ℂ}
    (hz : aeval z f = 0) : ‖z‖ < H + 1 := by
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have fz : f ≠ 0 := by rintro rfl; simp at hf
  have lead : (0 : ℝ) < |(f.coeff f.natDegree : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast leadingCoeff_ne_zero.2 fz
  have H0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ _).trans (hH.2 ⟨0, hf, rfl⟩)
  lift H to NNReal using H0
  have root : (f.map (Int.castRingHom ℂ)).IsRoot z := by
    rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
  have b := root.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff inj).2 fz)
  have c : cauchyBound (f.map (Int.castRingHom ℂ)) ≤ H + 1 := by
    rw [cauchyBound, natDegree_map_eq_of_injective inj, leadingCoeff_map_of_injective inj]
    gcongr
    refine NNReal.div_le_of_le_mul (Finset.sup_le fun k hk => ?_)
    rw [← NNReal.coe_le_coe]
    have := hH.2 ⟨k, mem_range.1 hk, rfl⟩
    rw [div_le_iff₀ lead] at this
    rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, coeff_map, eq_intCast, eq_intCast,
      Complex.norm_intCast, Complex.norm_intCast]
    exact this
  have := NNReal.coe_lt_coe.2 (b.trans_le c)
  simpa using this

/-- If `|f(m)|` is a prime number and every complex zero of `f` has a distance greater than `1` from
the whole number `m`, then `f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_far {f : ℤ[X]} (hf : 1 ≤ f.natDegree) (m : ℕ)
    (far : ∀ z : ℂ, aeval z f = 0 → 1 < ‖(m : ℂ) - z‖) (p : (f.eval (m : ℤ)).natAbs.Prime) :
    Irreducible f := by
  have fz : f ≠ 0 := by rintro rfl; simp at hf
  have big : ∀ q : ℤ[X], q ∣ f → ¬ IsUnit q → (q.eval (m : ℤ)).natAbs ≠ 1 := by
    intro q hq hu
    by_cases d : 0 < q.natDegree
    · have := Digits.value_big d m fun z hz => far z (by
        obtain ⟨s, rfl⟩ := hq
        rw [map_mul, hz, zero_mul])
      rw [Int.abs_eq_natAbs] at this
      omega
    · obtain ⟨c, rfl⟩ : ∃ c, q = C c := ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
      rwa [isUnit_C, Int.isUnit_iff_natAbs_eq, ← eval_C (x := (m : ℤ)) (a := c)] at hu
  refine ⟨fun u => ?_, fun g h e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit u
    omega
  · by_contra! no
    have vg := big g ⟨h, e⟩ no.1
    have vh := big h ⟨g, by rw [e, mul_comm]⟩ no.2
    rw [e, eval_mul, Int.natAbs_mul] at p
    rcases Nat.prime_mul_iff.1 p with ⟨_, t⟩ | ⟨_, t⟩
    · exact vh t
    · exact vg t

/-- The claim `m7`. For an integer polynomial `f` of degree `n ≥ 1` the number `H`, the greatest of
the `|a_k| / |a_n|` for `k < n`, exists; every complex zero has absolute value less than `H + 1`; and
if `m` is an integer with `m ≥ H + 2` for which `|f(m)|` is a prime number, then `f` is irreducible
in `ℤ[X]`. Last part: `X⁴ - X² + 1` has degree `4` and `H = 1`, its value at `3` is the prime number
`73`, and it is irreducible. -/
theorem certificate :
    (∀ f : ℤ[X], 1 ≤ f.natDegree → (∃ H, IsRatioBound f H) ∧ ∀ H, IsRatioBound f H →
      (∀ z : ℂ, aeval z f = 0 → ‖z‖ < H + 1) ∧
      (∀ m : ℤ, H + 2 ≤ m → (f.eval m).natAbs.Prime → Irreducible f)) ∧
    ((X ^ 4 - X ^ 2 + 1 : ℤ[X]).natDegree = 4 ∧ IsRatioBound (X ^ 4 - X ^ 2 + 1) 1 ∧
      (X ^ 4 - X ^ 2 + 1 : ℤ[X]).eval 3 = 73 ∧ Nat.Prime 73 ∧
      Irreducible (X ^ 4 - X ^ 2 + 1 : ℤ[X])) := by
  have main : ∀ f : ℤ[X], 1 ≤ f.natDegree → ∀ H, IsRatioBound f H →
      (∀ z : ℂ, aeval z f = 0 → ‖z‖ < H + 1) ∧
      (∀ m : ℤ, H + 2 ≤ m → (f.eval m).natAbs.Prime → Irreducible f) := by
    intro f hf H hH
    refine ⟨fun z => zero_lt hf hH, fun m hm p => ?_⟩
    have H0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ _).trans (hH.2 ⟨0, hf, rfl⟩)
    have m0 : 0 ≤ m := by
      have : (0 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    lift m to ℕ using m0
    refine irreducible_of_far hf m (fun z hz => ?_) p
    have t := norm_sub_norm_le (m : ℂ) z
    rw [Complex.norm_natCast] at t
    have := zero_lt hf hH hz
    push_cast at hm
    linarith
  have deg : (X ^ 4 - X ^ 2 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  have ratio : IsRatioBound (X ^ 4 - X ^ 2 + 1) 1 := by
    rw [IsRatioBound, deg]
    constructor
    · exact ⟨2, by simp, by simp [coeff_X_pow, coeff_one]⟩
    · rintro _ ⟨k, hk, rfl⟩
      have hk : k < 4 := hk
      interval_cases k <;> simp [coeff_X_pow, coeff_one]
  refine ⟨fun f hf => ⟨?_, main f hf⟩, deg, ratio, by norm_num, by norm_num, ?_⟩
  · obtain ⟨k, hk, h⟩ := Set.exists_max_image (Set.Iio f.natDegree)
      (fun k => |(f.coeff k : ℝ)| / |(f.coeff f.natDegree : ℝ)|) (Set.finite_Iio _) ⟨0, hf⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by rintro _ ⟨j, hj, rfl⟩; exact h j hj⟩
  · refine (main _ (by omega) 1 ratio).2 3 (by norm_num) ?_
    rw [show (X ^ 4 - X ^ 2 + 1 : ℤ[X]).eval 3 = 73 by norm_num]
    norm_num

end Arche.Developments.ReadTheDigits.Claim7
