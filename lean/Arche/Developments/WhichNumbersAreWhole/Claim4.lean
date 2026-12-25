import Mathlib

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the pause
on `φ^20`. `√` is the real square root.
-/

open Filter Topology

/-- `φ = (1 + √5)/2`. -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- `ψ = (1 - √5)/2`. -/
noncomputable def psi : ℝ := (1 - √5) / 2

theorem sq_five : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem phi_sq : phi ^ 2 = phi + 1 := by rw [phi]; linear_combination sq_five / 4

theorem psi_sq : psi ^ 2 = psi + 1 := by rw [psi]; linear_combination sq_five / 4

/-- For two neighbouring exponents the sums are integers. -/
theorem sums (k : ℕ) : (∃ n : ℤ, phi ^ k + psi ^ k = n) ∧
    ∃ n : ℤ, phi ^ (k + 1) + psi ^ (k + 1) = n := by
  induction k with
  | zero => exact ⟨⟨2, by norm_num⟩, 1, by rw [phi, psi]; push_cast; ring⟩
  | succ k ih =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := ih
    refine ⟨⟨b, hb⟩, a + b, ?_⟩
    push_cast
    rw [← ha, ← hb]
    linear_combination phi ^ k * phi_sq + psi ^ k * psi_sq

/-- The twentieth power of a root of `X² - X - 1`. -/
theorem twenty {t : ℝ} (h : t ^ 2 = t + 1) : t ^ 20 = 6765 * t + 4181 := by
  have h4 : t ^ 4 = 3 * t + 2 := by linear_combination (t ^ 2 + t + 2) * h
  have h5 : t ^ 5 = 5 * t + 3 := by linear_combination t * h4 + 3 * h
  have h10 : t ^ 10 = 55 * t + 34 := by linear_combination (t ^ 5 + 5 * t + 3) * h5 + 25 * h
  linear_combination (t ^ 10 + 55 * t + 34) * h10 + 3025 * h

/-- The claim `m4`. -/
theorem certificate :
    -- all sums φ^k + ψ^k are integers
    (∀ k : ℕ, ∃ n : ℤ, phi ^ k + psi ^ k = n) ∧
    -- for k = 20 the sum is 15127
    phi ^ 20 + psi ^ 20 = 15127 ∧
    -- the distance of φ^k from it is |ψ|^k
    (∀ k : ℕ, |phi ^ k - (phi ^ k + psi ^ k)| = |psi| ^ k) ∧
    -- this distance tends to 0 and becomes strictly smaller with k
    Tendsto (fun k : ℕ => |psi| ^ k) atTop (𝓝 0) ∧
    StrictAnti (fun k : ℕ => |psi| ^ k) ∧
    -- the numbers for k = 20
    (0.00006 < psi ^ 20 ∧ psi ^ 20 < 0.00007) ∧
    (15126.99993 < phi ^ 20 ∧ phi ^ 20 < 15126.99994) := by
  have lo : 2.2360679774 < √(5 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : √(5 : ℝ) < 2.2360679775 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e1 := twenty phi_sq
  have e2 := twenty psi_sq
  have hs : phi + psi = 1 := by rw [phi, psi]; ring
  have hneg : psi < 0 := by rw [psi]; linarith
  have h0 : 0 < |psi| := abs_pos.2 hneg.ne
  have h1 : |psi| < 1 := by rw [abs_of_neg hneg, psi]; linarith
  have b1 : 0.00006 < psi ^ 20 := by rw [e2, psi]; linarith
  have b2 : psi ^ 20 < 0.00007 := by rw [e2, psi]; linarith
  have h20 : phi ^ 20 + psi ^ 20 = 15127 := by rw [e1, e2]; linear_combination 6765 * hs
  refine ⟨fun k => (sums k).1, h20, fun k => ?_, tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1,
    pow_right_strictAnti₀ h0 h1, ⟨b1, b2⟩, by linarith, by linarith⟩
  rw [sub_add_cancel_left, abs_neg, abs_pow]

end Arche.Developments.WhichNumbersAreWhole.Claim4
