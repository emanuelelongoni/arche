import Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Shared
import Mathlib.FieldTheory.IsRealClosed.Real

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Six

open Polynomial Arche.Lessons.Next.N1Factoring.Weights
open Arche.Lessons.Next.N1Factoring.OneEdge (padic_int)

/-- The edge with endpoints (0,2) and (6,0) forces a multiple of three. -/
private theorem degree_dvd (g q : ℚ[X]) (he : X ^ 6 + 4 = g * q) :
    (6 : ℤ) ∣ 2 * g.natDegree := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have v4 : (padic 2).ord (4 : ℚ) = 2 := by
    have h1 := (padic_int 2 (a := 4) (by norm_num) 2).2 (by norm_num)
    have h2 := mt (padic_int 2 (a := 4) (by norm_num) 3).1 (by norm_num)
    push_cast at *
    omega
  let f : ℚ[X] := X ^ 6 + C 4
  have hd : f.natDegree = 6 := natDegree_X_pow_add_C
  have h0 : f.coeff 0 = 4 := by norm_num [f, coeff_add, coeff_X_pow]
  have h6 : f.coeff 6 = 1 := by norm_num [f, coeff_add, coeff_X_pow, coeff_C]
  have he' : f = g * q := by simpa only [f, map_ofNat] using he
  have h := Shared.divides (padic 2) f (by omega) (by rw [h0]; norm_num) (by
    rw [hd, h0, h6, (padic 2).ord_one, v4]
    intro i hi hne
    by_cases hz : i = 0
    · subst i; rw [h0, v4]; norm_num
    by_cases hl : i = 6
    · subst i; rw [h6, (padic 2).ord_one]; norm_num
    exact (hne (by simp [f, coeff_X_pow, coeff_C, hz, hl])).elim
    ) g q he'
  rw [hd, h0, h6, (padic 2).ord_one, v4, sub_zero] at h
  exact h

private theorem no_cubic (g q : ℚ[X]) (he : X ^ 6 + 4 = g * q) (hg : g.natDegree = 3) :
    False := by
  let ι := algebraMap ℚ ℝ
  have ho : Odd (g.map ι).natDegree := by
    rw [natDegree_map_eq_of_injective ι.injective, hg]
    exact ⟨1, rfl⟩
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  change (g.map ι).eval x = 0 at hx
  have hz : ((X ^ 6 + 4 : ℚ[X]).map ι).eval x = 0 := by
    rw [he, Polynomial.map_mul, eval_mul, hx, zero_mul]
  have h : x ^ 6 + 4 = 0 := by simpa using hz
  have hp : 0 ≤ x ^ 6 := by positivity
  linarith

private theorem unit_of_constant {g : ℚ[X]} (hg : g ≠ 0) (hd : g.natDegree = 0) : IsUnit g := by
  rw [eq_C_of_natDegree_eq_zero hd] at hg ⊢
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hg))

theorem m5 :
    (X ^ 6 - 4 : ℚ[X]) = (X ^ 3 - 2) * (X ^ 3 + 2) ∧ Irreducible (X ^ 6 + 4 : ℚ[X]) := by
  have hd : (X ^ 6 + 4 : ℚ[X]).natDegree = 6 := by
    simpa only [map_ofNat] using (natDegree_X_pow_add_C (n := 6) (r := (4 : ℚ)))
  refine ⟨by ring, fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g q he
  have hn : g * q ≠ 0 := by
    intro hz
    rw [he, hz, natDegree_zero] at hd
    contradiction
  have hg := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  rw [he, natDegree_mul hg hq] at hd
  obtain ⟨k, hk⟩ := degree_dvd g q he
  have hn3 : g.natDegree ≠ 3 := no_cubic g q he
  rcases (show g.natDegree = 0 ∨ q.natDegree = 0 by omega) with h | h
  · exact Or.inl (unit_of_constant hg h)
  · exact Or.inr (unit_of_constant hq h)

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Six
