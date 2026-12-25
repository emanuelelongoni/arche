import Arche.Developments.NoFirstTerm.Claim2

set_option autoImplicit false

namespace Arche.Developments.NoFirstTerm.Claim4

/-!
Certificate for the claim `m4` of `dev.top.filters.unordered-sums.no-first-term`: the problem
"Adding by columns". The definitions are those of `Claim1`. The term `a_ik` is `a i k`.
-/

open Set Claim1 Claim2

/-- If all terms are `≥ 0` and the column sums `c k` have the sum `s`, so has the whole family. -/
theorem columns {I K : Type*} {a : I → K → ℝ} (h : ∀ i k, 0 ≤ a i k) {c : K → ℝ} {s : ℝ}
    (hc : ∀ k, IsUnorderedSum (fun i => a i k) (c k)) (hs : IsUnorderedSum c s) :
    IsUnorderedSum (fun p : I × K => a p.1 p.2) s := by
  simp only [iff_hasSum] at *
  have h1 : Summable fun p : K × I => a p.2 p.1 := by
    refine (summable_prod_of_nonneg fun p => h _ _).2 ⟨fun k => (hc k).summable, ?_⟩
    simpa only [(hc _).tsum_eq] using hs.summable
  have h2 := h1.hasSum
  rw [(h2.prod_fiberwise hc).unique hs] at h2
  exact (Equiv.prodComm I K).hasSum_iff.2 h2

/-- The pairs `(n, k)` of whole numbers `n, k ≥ 2`. -/
def S : Set (ℕ × ℕ) := {p | 2 ≤ p.1 ∧ 2 ≤ p.2}

/-- `n + 2, k + 2` run through the pairs in `S`. -/
def equivS : ℕ × ℕ ≃ S where
  toFun p := ⟨(p.1 + 2, p.2 + 2), by constructor <;> simp⟩
  invFun p := (p.1.1 - 2, p.1.2 - 2)
  left_inv p := by simp
  right_inv p := by
    obtain ⟨⟨n, k⟩, hn, hk⟩ := p
    exact Subtype.ext (Prod.ext (Nat.sub_add_cancel hn) (Nat.sub_add_cancel hk))

/-- For fixed `n + 2` the sum over `k` is `1/((n+2)(n+1))`. -/
theorem geometric (n : ℕ) :
    HasSum (fun k : ℕ => 1 / ((n : ℝ) + 2) ^ (k + 2)) (1 / (((n : ℝ) + 2) * (n + 1))) := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  have h := (hasSum_geometric_of_lt_one (r := 1 / ((n : ℝ) + 2)) (by positivity)
    ((div_lt_one hn).2 (by linarith [n.cast_nonneg (α := ℝ)]))).mul_left (1 / ((n : ℝ) + 2) ^ 2)
  have e : 1 / ((n : ℝ) + 2) ^ 2 * (1 - 1 / ((n : ℝ) + 2))⁻¹ = 1 / (((n : ℝ) + 2) * (n + 1)) := by
    have h1 : 1 - 1 / ((n : ℝ) + 2) = (n + 1) / (n + 2) := by field_simp; ring
    rw [h1]
    field_simp
  rw [e] at h
  refine h.congr_fun fun k => ?_
  simp only [one_div, inv_pow, pow_add]
  field_simp

/-- The sum of `1/(m-1) - 1/m` for `m = 2, …, N + 1` is `1 - 1/(N + 1)`. -/
theorem telescope (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 2) * (n + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem telescoped : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 2) * (n + 1))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by positivity]
  simp only [telescope]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

/-- `1/n^k` over `S` has the sum `1`. -/
theorem powers : IsUnorderedSum (fun p : S => 1 / ((p.1.1 : ℝ) ^ p.1.2)) 1 := by
  have h := columns (a := fun k n : ℕ => 1 / ((n : ℝ) + 2) ^ (k + 2)) (fun _ _ => by positivity)
    (fun n => (iff_hasSum _ _).2 (geometric n)) ((iff_hasSum _ _).2 telescoped)
  rw [iff_hasSum] at h ⊢
  rw [← equivS.hasSum_iff]
  have h' := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h
  refine h'.congr_fun fun p => ?_
  simp [equivS]

/-- `1` if `k = i`, `-1` if `k = i + 1`, and `0` otherwise. -/
def m (i k : ℕ+) : ℝ := if k = i then 1 else if k = i + 1 then -1 else 0

theorem row (i : ℕ+) : HasSum (fun k => m i k) 0 := by
  have hne : i ≠ i + 1 := (PNat.lt_add_right i 1).ne
  have h : HasSum (fun k => m i k) (∑ k ∈ {i, i + 1}, m i k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [m, hk.1, hk.2]
  rw [Finset.sum_pair hne] at h
  simpa [m, hne.symm] using h

theorem column (k : ℕ+) : HasSum (fun i => m i k) (if k = 1 then 1 else 0) := by
  rcases eq_or_ne k 1 with rfl | hk
  · have h : HasSum (fun i => m i 1) (m 1 1) := hasSum_single 1 fun i hi => by
      have : (1 : ℕ+) ≠ i + 1 := (PNat.lt_add_left 1 i).ne
      simp [m, hi.symm, this]
    simpa [m] using h
  · obtain ⟨j, rfl⟩ := PNat.exists_eq_succ_of_ne_one hk
    have hne : j ≠ j + 1 := (PNat.lt_add_right j 1).ne
    have h : HasSum (fun i => m i (j + 1)) (∑ i ∈ {j, j + 1}, m i (j + 1)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h1 : j + 1 ≠ i := fun e => hi.2 e.symm
        have h2 : j + 1 ≠ i + 1 := fun e => hi.1 (add_right_cancel e).symm
        simp [m, h1, h2]
    rw [Finset.sum_pair hne] at h
    simpa [m, hne.symm, hk] using h

theorem column_total : HasSum (fun k : ℕ+ => if k = 1 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 1 1

/-- Rows and columns give different numbers, so there is no unordered sum. -/
theorem no_sum : ¬ ∃ s, IsUnorderedSum (fun p : ℕ+ × ℕ+ => m p.1 p.2) s := by
  rintro ⟨s, hs⟩
  rw [iff_hasSum] at hs
  have h0 : s = 0 := (hs.prod_fiberwise row).unique hasSum_zero
  have hs' : HasSum (fun p : ℕ+ × ℕ+ => m p.2 p.1) s := (Equiv.prodComm ℕ+ ℕ+).hasSum_iff.2 hs
  have h1 : s = 1 := (hs'.prod_fiberwise column).unique column_total
  linarith

/-- The claim `m4`.
1. If `a i k ≥ 0`, each column has the unordered sum `c k` and these have the unordered sum `s`,
   then `s` is the unordered sum of all `a i k`.
2. For each `n ≥ 2` the numbers `1/n^k`, `k ≥ 2`, have the unordered sum `1/(n(n-1))`, here for
   `n + 2` and `k + 2`.
3. The numbers `1/n^k` with `n, k ≥ 2` have the unordered sum `1`.
4. For the family `m` the column sums are `1, 0, 0, …` with the sum `1`, and the row sums are all
   `0` with the sum `0`.
5. This family has no unordered sum, and the sums of its absolute values are not bounded. -/
theorem certificate :
    (∀ (I K : Type*) (a : I → K → ℝ) (c : K → ℝ) (s : ℝ), (∀ i k, 0 ≤ a i k) →
      (∀ k, IsUnorderedSum (fun i => a i k) (c k)) → IsUnorderedSum c s →
      IsUnorderedSum (fun p : I × K => a p.1 p.2) s) ∧
    (∀ n : ℕ, IsUnorderedSum (fun k : ℕ => 1 / ((n : ℝ) + 2) ^ (k + 2))
      (1 / (((n : ℝ) + 2) * (n + 1)))) ∧
    IsUnorderedSum (fun p : {p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2} => 1 / ((p.1.1 : ℝ) ^ p.1.2)) 1 ∧
    ((∀ k, IsUnorderedSum (fun i => m i k) (if k = 1 then 1 else 0)) ∧
      IsUnorderedSum (fun k : ℕ+ => if k = 1 then (1 : ℝ) else 0) 1 ∧
      (∀ i, IsUnorderedSum (fun k => m i k) 0) ∧ IsUnorderedSum (fun _ : ℕ+ => (0 : ℝ)) 0) ∧
    (¬ ∃ s, IsUnorderedSum (fun p : ℕ+ × ℕ+ => m p.1 p.2) s) ∧
    ¬ BoundedSums fun p : ℕ+ × ℕ+ => |m p.1 p.2| :=
  ⟨fun _ _ _ _ _ h hc hs => columns h hc hs, fun n => (iff_hasSum _ _).2 (geometric n), powers,
    ⟨fun k => (iff_hasSum _ _).2 (column k), (iff_hasSum _ _).2 column_total,
      fun i => (iff_hasSum _ _).2 (row i), (iff_hasSum _ _).2 hasSum_zero⟩,
    no_sum, fun h => no_sum ((sum_iff _).2 h)⟩

end Arche.Developments.NoFirstTerm.Claim4
