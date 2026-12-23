import Arche.Lessons.PadicAnalysis.Shared
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Step 1 of nt.padic-analysis.skolem.proof: a recurrent sequence is given by the powers of a matrix,
and some power of the matrix is the identity modulo a suitable prime. -/

open Finset Matrix
namespace Arche.Lessons.PadicAnalysis.SkolemMatrices

/-- There is an odd prime that divides no numerator and no denominator of finitely many given
rational numbers, except for the numerator of `0`. -/
lemma good_prime (S : Finset ℚ) : ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧
    ∀ x ∈ S, ‖(x : ℚ_[p])‖ ≤ 1 ∧ (x ≠ 0 → ‖(x : ℚ_[p])‖ = 1) := by
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes (3 + ∑ x ∈ S, (x.den + x⁻¹.den))
  have : Fact p.Prime := ⟨prime⟩
  refine ⟨p, this, by omega, fun x hx => ?_⟩
  have le := single_le_sum (f := fun x : ℚ => x.den + x⁻¹.den) (fun _ _ => Nat.zero_le _) hx
  have int (y : ℚ) (hy : y.den < p) : ‖(y : ℚ_[p])‖ ≤ 1 :=
    Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt y.den_pos hy)
  have a := int x (by omega)
  have b := int x⁻¹ (by omega)
  refine ⟨a, fun ne => a.antisymm ?_⟩
  rw [Rat.cast_inv, norm_inv] at b
  exact (inv_le_one₀ (norm_pos_iff.mpr (by exact_mod_cast ne))).mp b

section companion
variable {R : Type*} [CommRing R] {e : ℕ}

/-- The matrix that sends `(u n, …, u (n+e))` to `(u (n+1), …, u (n+e+1))`. -/
def companion (c : ℕ → R) : Matrix (Fin (e+1)) (Fin (e+1)) R := fun i j =>
  if i = Fin.last e then c (e+1-j) else if (j:ℕ) = i+1 then 1 else 0

lemma companion_mulVec {c u : ℕ → R}
    (h : ∀ n, u (n+(e+1)) = ∑ j ∈ range (e+1), c (e+1-j) * u (n+j)) (n : ℕ) :
    companion c *ᵥ (fun i : Fin (e+1) => u (n+i)) = fun i : Fin (e+1) => u (n+1+i) := by
  funext i
  simp only [mulVec, dotProduct, companion]
  split_ifs with hi
  · subst hi
    rw [Fin.val_last, add_assoc, add_comm 1 e, h, sum_range]
  · have lt : (i:ℕ) + 1 < e+1 := by
      have := Fin.val_ne_of_ne hi
      have := i.2
      simp only [Fin.val_last] at *
      omega
    rw [sum_eq_single (⟨i+1, lt⟩ : Fin (e+1)) (fun j _ ne => ?_) (by simp)]
    · simp only [ite_true, one_mul]
      congr 1
      omega
    · rw [ite_eq_right fun h => ne (Fin.ext h), zero_mul]

/-- `u n` is the first coordinate of `M^n w`. -/
lemma companion_pow {c u : ℕ → R}
    (h : ∀ n, u (n+(e+1)) = ∑ j ∈ range (e+1), c (e+1-j) * u (n+j)) (n : ℕ) :
    companion c ^ n *ᵥ (fun i : Fin (e+1) => u i) = fun i : Fin (e+1) => u (n+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, companion_mulVec h]

/-- `det M = ± c_d`. -/
lemma companion_det (c : ℕ → R) : (companion (e := e) c).det = (-1)^e * c (e+1) := by
  rw [det_succ_column_zero, sum_eq_single (Fin.last e) (fun i _ hi => ?_) (by simp)]
  · have : (companion c).submatrix (Fin.last e).succAbove Fin.succ = 1 := by
      refine Matrix.ext fun i j => ?_
      have : i.castSucc ≠ Fin.last e := (Fin.castSucc_lt_last i).ne
      rw [submatrix_apply, Fin.succAbove_last, companion, ite_eq_right this, Matrix.one_apply]
      simp [Fin.ext_iff, eq_comm]
    rw [this, det_one, mul_one]
    simp [companion]
  · simp [companion, hi]

end companion

/-- Step 1, the exponent `N`: a matrix over `ℤ_p` whose determinant is a unit is invertible modulo
`p`, so some power is the identity modulo `p`. -/
lemma exists_power {p : ℕ} [Fact p.Prime] {e : ℕ} (M : Matrix (Fin e) (Fin e) ℤ_[p])
    (h : IsUnit M.det) : ∃ N, 1 ≤ N ∧ ∃ B : Matrix (Fin e) (Fin e) ℤ_[p], M^N = 1 + (p:ℤ_[p]) • B := by
  let φ := (PadicInt.toZMod (p := p)).mapMatrix (m := Fin e)
  have unit : IsUnit (φ M) := by
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact h.map _
  obtain ⟨g, hg⟩ := unit
  refine ⟨Nat.card (Matrix (Fin e) (Fin e) (ZMod p))ˣ, Nat.card_pos, ?_⟩
  set N := Nat.card (Matrix (Fin e) (Fin e) (ZMod p))ˣ
  have one : φ (M^N) = 1 := by
    rw [map_pow, ← hg, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  have dvd (i j) : (p:ℤ_[p]) ∣ (M^N - 1) i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    have : φ (M^N - 1) = 0 := by rw [map_sub, one, map_one, sub_self]
    exact congrFun (congrFun this i) j
  choose B hB using dvd
  refine ⟨B, ?_⟩
  rw [← sub_eq_iff_eq_add']
  refine Matrix.ext fun i j => ?_
  rw [hB]
  rfl

/-- Step 1. There are an odd prime `p`, an exponent `N ≥ 1` and matrices over `ℤ_p` such that
`u (r + N m) = ℓ M^r (1 + pB)^m w`. -/
theorem matrices (u c : ℕ → ℚ) (d : ℕ) (hd : 1 ≤ d) (hc : c d ≠ 0)
    (h : ∀ n, u (n+d) = ∑ i ∈ Icc 1 d, c i * u (n+d-i)) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ ∃ N, 1 ≤ N ∧
      ∃ (M B : Matrix (Fin d) (Fin d) ℤ_[p]) (l w : Fin d → ℤ_[p]), ∀ r m : ℕ,
        (u (r + N*m) : ℚ_[p]) = (l ⬝ᵥ (M^r * (1 + (p:ℤ_[p]) • B)^m) *ᵥ w : ℤ_[p]) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e+1 := ⟨d-1, by omega⟩
  have rec' (n : ℕ) : u (n+(e+1)) = ∑ j ∈ range (e+1), c (e+1-j) * u (n+j) := by
    rw [h]
    refine sum_bij' (fun i _ => e+1-i) (fun j _ => e+1-j) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; first | rw [mem_Icc] at hi | rw [mem_range] at hi
    · rw [mem_range]; omega
    · rw [mem_Icc]; omega
    · omega
    · omega
    · rw [show e+1-(e+1-i) = i by omega, show n+(e+1)-i = n+(e+1-i) by omega]
  obtain ⟨p, prime, odd, good⟩ := good_prime ((Icc 1 (e+1)).image c ∪ (range (e+1)).image u)
  have cint (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ e+1) := good (c i)
    (mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨h1, h2⟩)))
  have uint (n : ℕ) : ‖(u n : ℚ_[p])‖ ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < e+1
      · exact (good (u n) (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hn)))).1
      · obtain ⟨m, rfl⟩ : ∃ m, n = m+(e+1) := ⟨n-(e+1), by omega⟩
        rw [rec', Rat.cast_sum]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j hj => ?_
        have := mem_range.mp hj
        rw [Rat.cast_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (cint _ (by omega) (by omega)).1).trans
          (ih _ (by omega))
  let U (n : ℕ) : ℤ_[p] := ⟨u n, uint n⟩
  have lift (i : ℕ) : ∃ z : ℤ_[p], 1 ≤ i → i ≤ e+1 → (z : ℚ_[p]) = c i := by
    by_cases b : 1 ≤ i ∧ i ≤ e+1
    · exact ⟨⟨c i, (cint i b.1 b.2).1⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => (b ⟨h1, h2⟩).elim⟩
  choose C hC using lift
  have recU (n : ℕ) : U (n+(e+1)) = ∑ j ∈ range (e+1), C (e+1-j) * U (n+j) := by
    refine PadicInt.ext ?_
    change (u (n+(e+1)) : ℚ_[p]) = _
    rw [rec', PadicInt.coe_sum, Rat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [Rat.cast_mul, PadicInt.coe_mul, hC _ (by omega) (by omega)]
  have unit : IsUnit (companion (e := e) C).det := by
    rw [companion_det]
    refine (isUnit_one.neg.pow e).mul (PadicInt.isUnit_iff.mpr ?_)
    rw [PadicInt.norm_def, hC _ (by omega) le_rfl]
    exact (cint _ (by omega) le_rfl).2 hc
  obtain ⟨N, hN, B, hB⟩ := exists_power _ unit
  refine ⟨p, prime, odd, N, hN, companion C, B, Pi.single 0 1, fun i => U i, fun r m => ?_⟩
  rw [← hB, ← pow_mul, ← pow_add, companion_pow recU, single_dotProduct, one_mul]
  rfl

end Arche.Lessons.PadicAnalysis.SkolemMatrices
