import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
import Arche.Lessons.LatticePaths.MacMahon

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Kernel

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
open Arche.Lessons.LatticePaths Finset Polynomial

noncomputable section

/-- On the right of the cut the two displacements add up to the number
of remaining steps. Unreachable sites give zero on both sides. -/
theorem flip (n t : ℕ) (ht : t ≤ n + n) (j : Fin n) (x : ℤ) :
    ways (n + n - t) x ((n : ℤ) + j.val) =
      ways (n + n - t) j.val (x + ((n : ℤ) - t)) := by
  unfold ways
  split_ifs
  · exact congrArg Nat.cast (Nat.choose_symm_of_eq_add (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

def weight (n t y : ℕ) : ℝ :=
  (t.factorial : ℝ) / ((t + n - 1 - y).factorial * (y.factorial : ℝ))

/-- Keep each binomial row unchanged. Its two products are the upper and
lower factorial ratios, including a zero whenever that row cannot reach y. -/
private lemma site {n t y : ℕ} (i : Fin n) (hy : y < t + n) :
    ways t i.val y = weight n t y *
      ((∏ l ∈ Ioo i.val n, ((t : ℝ) + l - y)) * ∏ l ∈ Ioc 0 i.val, ((y : ℝ) + 1 - l)) := by
  rw [ways]
  split_ifs with h
  · rw [show ((y : ℤ) - i.val).toNat = y - i.val by omega]
    by_cases h' : y ≤ t + i.val
    · have u := congrArg (fun q : ℚ => (q : ℝ)) (MacMahon.upper h' i.isLt)
      have l := congrArg (fun q : ℚ => (q : ℝ))
        (MacMahon.lower (b := 0) (i := y) (j := i.val) (by omega))
      push_cast at u l
      simp only [zero_add] at l
      have ch := Nat.choose_mul_factorial_mul_factorial (show y - i.val ≤ t by omega)
      rw [show t - (y - i.val) = t + i.val - y by omega] at ch
      have ch' : (t.choose (y - i.val) : ℝ) * (y - i.val).factorial *
          (t + i.val - y).factorial = t.factorial := by exact_mod_cast ch
      have ne (m : ℕ) : (m.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [weight, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (ne _) (ne _)), ← u, ← l, ← ch']
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), prod_eq_zero (s := Ioo i.val n) (i := y - t)
        (mem_Ioo.mpr ⟨by omega, by omega⟩) (by rw [Nat.cast_sub (by omega)]; ring)]
      simp
  · rw [prod_eq_zero (s := Ioc 0 i.val) (i := y + 1)
      (mem_Ioc.mpr ⟨by omega, by omega⟩) (by push_cast; ring)]
    simp

/-- Translating the roots lets both halves of the cut use powers of x. -/
private def row {n : ℕ} (t : ℕ) (shift : ℤ) (i : Fin n) : ℝ[X] :=
  MacMahon.column n (fun l => (t : ℝ) + l - shift) (fun l => (l : ℝ) - 1 - shift) i.val

private lemma expansion {n : ℕ} (t : ℕ) (shift : ℤ) (i : Fin n) (x : ℤ) :
    (∑ k : Fin n, (-1 : ℝ)^i.val * (row t shift i).coeff k.val * (x : ℝ)^k.val) =
      (∏ l ∈ Ioo i.val n, ((t : ℝ) + l - (↑(x + shift) : ℝ))) *
      ∏ l ∈ Ioc 0 i.val, ((↑(x + shift) : ℝ) + 1 - l) := by
  have deg : (row t shift i).natDegree < n := MacMahon.degree_column n _ _ i
  calc
    _ = (-1 : ℝ)^i.val * (row t shift i).eval (x : ℝ) := by
      rw [eval_eq_sum_range' deg, ← Fin.sum_univ_eq_sum_range
        (fun k => (row t shift i).coeff k * (x : ℝ)^k)]
      simp only [mul_sum, mul_assoc]
    _ = _ := by
      rw [row, MacMahon.eval_column, mul_left_comm]
      congr 1
      · exact prod_congr rfl fun l _ => by push_cast; ring
      · have sign : (-1 : ℝ)^i.val = ∏ _l ∈ Ioc 0 i.val, (-1 : ℝ) := by simp
        rw [sign, ← prod_mul_distrib]
        exact prod_congr rfl fun l _ => by push_cast; ring


def mass (n t : ℕ) (x : ℤ) : ℝ :=
  if 0 ≤ x ∧ x < (t : ℤ) + n then weight n t x.toNat else 0

theorem mass_nn (n t : ℕ) (x : ℤ) : 0 ≤ mass n t x := by
  unfold mass
  split
  · unfold weight
    positivity
  · exact le_rfl

/-- All rows share this explicit nonnegative site weight. The coefficient matrix
is independent of the site, including when the shifted site is out of range. -/
theorem factor (n t : ℕ) (shift : ℤ) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, ∀ (i : Fin n) (x : ℤ),
      ways t i.val (x + shift) = mass n t (x + shift) * ∑ k : Fin n, L i k * (x : ℝ)^k.val := by
  refine ⟨Matrix.of fun i k => (-1 : ℝ)^i.val * (row t shift i).coeff k.val, ?_⟩
  intro i x
  simp only [Matrix.of_apply]
  rw [expansion]
  generalize x + shift = y
  unfold mass
  split_ifs with h
  · lift y to ℕ using h.1
    simpa only [Int.toNat_natCast, Int.cast_natCast] using
      (site (t := t) (y := y) i (by omega))
  · rw [zero_mul, ways]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl

theorem mass_pos {n t : ℕ} {x : ℤ} (hx : 0 ≤ x ∧ x < (t : ℤ) + n) :
    0 < mass n t x := by
  rw [mass,ite_eq_left hx,weight]
  positivity

theorem balance {n t : ℕ} {x : ℤ} (hx : 0 ≤ x) (h : x + 1 < (t : ℤ) + n) :
    mass n t x * (t + (n : ℝ) - 1 - (x : ℝ)) = mass n t (x+1) * ((x : ℝ)+1) := by
  rw [mass, mass, ite_eq_left (by omega), ite_eq_left (by omega)]
  lift x to ℕ using hx
  simp only [Int.toNat_natCast,Int.cast_natCast]
  rw [show ((x : ℤ)+1).toNat = x+1 by omega,weight,weight]
  let z := t+n-1-(x+1)
  have he : t+n-1-x = z + 1 := by dsimp [z]; omega
  have he' : (t:ℝ)+n-1-x = (z:ℝ)+1 := by
    have e : t+n = z+1+1+x := by omega
    have er : (t:ℝ)+n = z+1+1+(x:ℝ) := by exact_mod_cast e
    linarith
  rw [he,he',Nat.factorial_succ z,Nat.factorial_succ x]
  change ((t.factorial : ℝ) / _ * _) = (t.factorial : ℝ) /
    ((z.factorial : ℝ) * ((↑((x+1)*x.factorial) : ℝ))) * _
  push_cast
  field_simp

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Kernel
