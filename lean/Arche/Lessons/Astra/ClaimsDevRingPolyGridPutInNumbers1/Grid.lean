import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Grid

open MvPolynomial Finset Fintype
open scoped NNRat
variable {K : Type*} [Field K] [DecidableEq K]

theorem m2 {n : ℕ} (hn : 1 ≤ n) (S : Finset K) (hs : S.Nonempty)
    (f : MvPolynomial (Fin n) K) :
    (f ≠ 0 → #{x ∈ piFinset (fun _ : Fin n => S) | eval x f = 0} ≤
      f.totalDegree * S.card^(n-1)) ∧
    (f.totalDegree < S.card → (∀ x : Fin n → K, (∀ i, x i ∈ S) → eval x f = 0) → f = 0) := by
  have pos := card_pos.mpr hs
  have pos' : (0 : ℚ≥0) < S.card := by positivity
  have bound : f ≠ 0 → #{x ∈ piFinset (fun _ : Fin n => S) | eval x f = 0} ≤
      f.totalDegree * S.card^(n-1) := by
    intro hf
    have h := schwartz_zippel_totalDegree hf S
    rw [div_le_div_iff₀ (by positivity) pos', (show (S.card : ℚ≥0)^n = (S.card : ℚ≥0)^(n-1)*S.card by rw [← pow_succ, Nat.sub_add_cancel hn]), ← mul_assoc,
      mul_le_mul_iff_left₀ pos'] at h
    exact_mod_cast h
  refine ⟨bound, fun hd hall => ?_⟩
  by_contra hf
  have h := bound hf
  rw [filter_true_of_mem (fun x hx => hall x (mem_piFinset.mp hx)), card_piFinset] at h
  simp at h
  have hh := Nat.mul_lt_mul_of_pos_right hd (show 0 < S.card^(n-1) by positivity)
  rw [← pow_succ', Nat.sub_add_cancel hn] at hh
  exact hh.not_ge h

def side : Finset ℚ := (range 10000).image (fun i : ℕ => (i : ℚ) + 1)

theorem m1 (f : MvPolynomial (Fin 3) ℚ) (hf : f ≠ 0) (hd : f.totalDegree ≤ 100) :
    #{x ∈ piFinset (fun _ : Fin 3 => side) | eval x f = 0} ≤ 100 * 10000^2 := by
  have hc : side.card = 10000 := by
    unfold side
    rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h), card_range]
  have h := (m2 (by decide : 1 ≤ 3) side (card_pos.mp (by omega)) f).1 hf
  rw [hc] at h
  exact h.trans (Nat.mul_le_mul_right _ hd)

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Grid
