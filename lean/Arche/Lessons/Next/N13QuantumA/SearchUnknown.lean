import Arche.Lessons.Quantum.Grover

/-! ana.quantum.search-unknown.proof: search without knowing how many there are. `O`, `D`, `s` and the
probability after `r` steps are those of the certificate of ana.quantum.grover. -/

open Finset Matrix
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Grover

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.SearchUnknown

variable {N : ℕ}

/-- Step 1. `∑_{r<m} cos((2r+1)α) = sin 2mα / (2 sin α)`. -/
theorem step1 {α : ℝ} (h : Real.sin α ≠ 0) (m : ℕ) :
    ∑ r ∈ range m, Real.cos ((2 * r + 1) * α) = Real.sin (2 * m * α) / (2 * Real.sin α) := by
  have d (r : ℕ) : 2 * Real.sin α * Real.cos ((2 * r + 1) * α) =
      Real.sin (2 * (r + 1 : ℕ) * α) - Real.sin (2 * r * α) := by
    rw [show 2 * ((r + 1 : ℕ) : ℝ) * α = (2 * r + 1) * α + α by push_cast; ring,
      show 2 * (r : ℝ) * α = (2 * r + 1) * α - α by ring, Real.sin_add, Real.sin_sub]
    ring
  rw [eq_div_iff (by simpa using h), mul_comm, Finset.mul_sum, Finset.sum_congr rfl fun r _ => d r,
    Finset.sum_range_sub (fun r : ℕ => Real.sin (2 * r * α))]
  simp

theorem sin_two_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : 0 < Real.sin (2 * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The probability for a random number of steps. -/
def chance (m : ℕ) (θ : ℝ) : ℝ := 1 / 2 - Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ))

/-- Step 2. The mean of `sin²((2r+1)θ)`. -/
theorem step2 {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ range m, 1 / (m : ℝ) * Real.sin ((2 * r + 1) * θ) ^ 2 = chance m θ := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hs := (sin_two_pos h0 h1).ne'
  have e (r : ℕ) : Real.sin ((2 * r + 1) * θ) ^ 2 =
      1 / 2 - 1 / 2 * Real.cos ((2 * r + 1) * (2 * θ)) := by
    rw [Real.sin_sq_eq_half_sub, show 2 * ((2 * (r : ℝ) + 1) * θ) = (2 * r + 1) * (2 * θ) by ring]
    ring
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib,
    ← Finset.mul_sum, step1 hs, chance, show 2 * (m : ℝ) * (2 * θ) = 4 * m * θ by ring]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Step 2, the bound. -/
theorem bound {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {m : ℕ} (h : 1 / Real.sin (2 * θ) ≤ m) :
    1 / 4 ≤ chance m θ := by
  have hs := sin_two_pos h0 h1
  rw [div_le_iff₀ hs] at h
  have hp : 0 < 4 * (m : ℝ) * Real.sin (2 * θ) := by linarith
  have : Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hp]
    linarith [Real.sin_le_one (4 * m * θ)]
  unfold chance
  linarith

/-- The number of steps `⌈N / (2√(N-1))⌉`. -/
def steps (N : ℕ) : ℕ := ⌈(N : ℝ) / (2 * √((N : ℝ) - 1))⌉₊

/-- Step 3. This number is large enough for every `M`. -/
theorem step3 {M : Finset (Fin N)} (h0 : 0 < M.card) (h1 : M.card < N) {θ : ℝ}
    (hs : Real.sin θ = √((M.card : ℝ) / N)) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    1 / Real.sin (2 * θ) ≤ steps N := by
  refine le_trans ?_ (Nat.le_ceil _)
  have hk : (1 : ℝ) ≤ M.card := by exact_mod_cast h0
  have hk' : (M.card : ℝ) ≤ N - 1 := by
    have : (M.card : ℝ) + 1 ≤ N := by exact_mod_cast h1
    linarith
  set k : ℝ := (M.card : ℝ)
  have hN : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsq : Real.sin θ ^ 2 = k / N := by rw [hs, Real.sq_sqrt (by positivity)]
  -- `sin 2θ = 2 √(k(N-k)) / N`
  have hdouble : Real.sin (2 * θ) = 2 * √(k * (N - k)) / N := by
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
    have hcs : Real.cos θ = √((N - k) / N) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos hc, ← sq, Real.cos_sq', hsq]
      field_simp
    rw [Real.sin_two_mul, hs, hcs, mul_assoc, ← Real.sqrt_mul (by positivity),
      show k / N * ((N - k) / N) = k * (N - k) / N ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hN.le]
    ring
  -- `k(N-k) - (N-1) = (k-1)(N-1-k) ≥ 0`
  have hprod : (N : ℝ) - 1 ≤ k * (N - k) := by nlinarith
  rw [hdouble, one_div_div]
  have := Real.sqrt_le_sqrt hprod
  have hpos := Real.sqrt_pos.2 hN1
  exact div_le_div_of_nonneg_left hN.le (by positivity) (by linarith)

/-- ana.quantum.search-unknown.proof. The angle `θ` exists and is unique by the certificate of
ana.quantum.grover. The first part is the probability that `(DO)^r s` is found in `M`, where `r` is
chosen from `0, …, m-1` with the probabilities `1/m`. -/
theorem search_unknown (M : Finset (Fin N)) (h0 : 0 < M.card) (h1 : M.card < N) (θ : ℝ)
    (hs : Real.sin θ = √((M.card : ℝ) / N)) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    (∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ range m, (1 / (m : ℂ)) *
          ∑ x ∈ M, mean (ketbra ((D N * O M) ^ r *ᵥ s N)) (ketbra (Pi.single x 1)) =
        ((1 / 2 - Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ)) : ℝ) : ℂ) ∧
      (1 / Real.sin (2 * θ) ≤ m →
        1 / 4 ≤ 1 / 2 - Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ)))) ∧
    1 ≤ ⌈(N : ℝ) / (2 * √((N : ℝ) - 1))⌉₊ ∧
    1 / Real.sin (2 * θ) ≤ ⌈(N : ℝ) / (2 * √((N : ℝ) - 1))⌉₊ := by
  have h3 := step3 h0 h1 hs hθ hθ'
  refine ⟨fun m hm => ⟨?_, bound hθ hθ'⟩, ?_, h3⟩
  · have hg := ((grover M h0 h1).2 θ hs hθ hθ').1
    simp only [(hg _).2]
    have := congrArg (fun a : ℝ => (a : ℂ)) (step2 hθ hθ' hm)
    simpa [chance] using this
  · have : (0 : ℝ) < steps N := (one_div_pos.2 (sin_two_pos hθ hθ')).trans_le h3
    have h4 : 0 < steps N := by exact_mod_cast this
    exact h4

end Arche.Lessons.Next.N13QuantumA.SearchUnknown
