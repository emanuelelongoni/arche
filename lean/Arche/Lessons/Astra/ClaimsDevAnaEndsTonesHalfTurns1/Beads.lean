import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Beads
open Matrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Successively using row i-1 determines the i-th coordinate. -/
lemma zero_of_first
    (next : ∀ i j : Fin n, j.val = i.val + 1 → A i j ≠ 0)
    (band : ∀ i j : Fin n, i.val + 1 < j.val → A i j = 0)
    {x : Fin n → ℝ} {r : ℝ} (hx : A *ᵥ x = r • x)
    (o : Fin n) (ho : o.val = 0) (h : x o = 0) : x = 0 := by
  funext i
  change x i = 0
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i.val = 0
    · rwa [show i = o from Fin.ext (hi.trans ho.symm)]
    let p : Fin n := ⟨i.val - 1, by omega⟩
    have hp : i.val = p.val + 1 := by simp [p]; omega
    have e := congrFun hx p
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ih p (by omega), mul_zero] at e
    rw [Finset.sum_eq_single i] at e
    · exact (mul_eq_zero.mp e).resolve_left (next p i hp)
    · intro j _ hj
      by_cases hji : j < i
      · rw [ih j hji, mul_zero]
      · rw [band p j (by omega), zero_mul]
    · simp

/-- The spectrum contains exactly n distinct real eigenvalues. Only the
upper half of the band assumptions is needed by the recurrence. -/
theorem certificate (A : Matrix (Fin n) (Fin n) ℝ) (symm : A.IsSymm)
    (next : ∀ i j : Fin n, j.val = i.val + 1 → A i j ≠ 0)
    (band : ∀ i j : Fin n, i.val + 1 < j.val → A i j = 0) :
    (spectrum ℝ A).ncard = n := by
  have H : A.IsHermitian := isHermitian_iff_isSymm.mpr symm
  rw [H.spectrum_real_eq_range_eigenvalues]
  suffices Function.Injective H.eigenvalues by
    rw [Set.ncard_range_of_injective this, Nat.card_fin]
  intro i j h
  by_contra hij
  let o : Fin n := ⟨0, by omega⟩
  let b := H.eigenvectorBasis
  have nz : b i o ≠ 0 := by
    intro hz
    have hv := zero_of_first next band (H.mulVec_eigenvectorBasis i) o rfl hz
    exact b.orthonormal.ne_zero i (by ext k; exact congrFun hv k)
  let c := b j o / b i o
  have he : A *ᵥ (⇑(b j) - c • ⇑(b i)) =
      H.eigenvalues j • (⇑(b j) - c • ⇑(b i)) := by
    unfold b
    rw [mulVec_sub, mulVec_smul, H.mulVec_eigenvectorBasis, H.mulVec_eigenvectorBasis,
      h, smul_sub, smul_comm c]
  have hz := zero_of_first next band he o rfl (by
    change b j o - c * b i o = 0
    rw [show c * b i o = b j o from div_mul_cancel₀ _ nz, sub_self])
  have eq : b j = c • b i := by
    ext k
    exact congrFun (sub_eq_zero.mp hz) k
  have bad := congrArg (fun x => b.toBasis.repr x j) eq
  simp [Ne.symm hij] at bad

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Beads
