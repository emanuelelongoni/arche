import Arche.Lessons.First.W8Digits.Order

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.approx.convergents.name-for-every-number`, stated in the
section "Is every list a name?". The digit `a_k` of `x` is `a x k`; see `Common.lean`.
-/

open Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction (a)
open Arche.Lessons.First.W8Digits.Order (golden golden_facts golden_digits golden_irrational)

/-- Nested closed intervals with lengths tending to `0` have exactly one common point. -/
theorem nested (l r : ℕ → ℝ) (hlr : ∀ k, l k ≤ r k)
    (hsub : ∀ k, Set.Icc (l (k + 1)) (r (k + 1)) ⊆ Set.Icc (l k) (r k))
    (hlen : Tendsto (fun k => r k - l k) atTop (𝓝 0)) : ∃! x, ∀ k, x ∈ Set.Icc (l k) (r k) := by
  have ml : Monotone l := monotone_nat_of_le_succ fun k =>
    (hsub k (Set.left_mem_Icc.mpr (hlr (k + 1)))).1
  have mr : Antitone r := antitone_nat_of_succ_le fun k =>
    (hsub k (Set.right_mem_Icc.mpr (hlr (k + 1)))).2
  have cross (n k : ℕ) : l n ≤ r k :=
    (ml (le_max_left n k)).trans ((hlr _).trans (mr (le_max_right n k)))
  refine ⟨⨆ n, l n, fun k => ⟨le_ciSup ⟨r 0, ?_⟩ k, ciSup_le fun n => cross n k⟩, fun y hy => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact cross n 0
  · have hz (k : ℕ) : (⨆ n, l n) ∈ Set.Icc (l k) (r k) :=
      ⟨le_ciSup ⟨r 0, by rintro _ ⟨n, rfl⟩; exact cross n 0⟩ k, ciSup_le fun n => cross n k⟩
    have : |y - ⨆ n, l n| ≤ 0 := ge_of_tendsto' hlen fun k => by
      rw [abs_le]
      constructor <;> linarith [(hy k).1, (hy k).2, (hz k).1, (hz k).2]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- A number that is approached too well by other fractions is not a fraction. -/
theorem irrational_of_close (x : ℝ) (p q : ℕ → ℤ) (h0 : ∀ k, 0 < |q k * x - p k|)
    (h : Tendsto (fun k => |q k * x - p k|) atTop (𝓝 0)) : Irrational x := by
  rintro ⟨u, rfl⟩
  have y : (0 : ℝ) < u.den := by exact_mod_cast u.den_pos
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (one_div_pos.mpr y))).exists
  have E : |(q k : ℝ) * u - p k| * u.den = |((q k * u.num - p k * u.den : ℤ) : ℝ)| := by
    conv_lhs => rw [← abs_of_pos y, ← abs_mul]
    congr 1
    have : (u : ℝ) = u.num / u.den := by exact_mod_cast (Rat.num_div_den u).symm
    rw [this]
    push_cast
    field_simp
  have z : (0 : ℝ) < |((q k * u.num - p k * u.den : ℤ) : ℝ)| := by
    rw [← E]; exact mul_pos (h0 k) y
  have one : (1 : ℝ) ≤ |((q k * u.num - p k * u.den : ℤ) : ℝ)| := by
    have : q k * u.num - p k * u.den ≠ 0 := by
      intro c
      rw [c] at z
      simp at z
    exact_mod_cast Int.one_le_abs this
  rw [← E] at one
  rw [lt_div_iff₀ y] at hk
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- the golden number is the only positive real x with x = 1 + 1/x
    (∀ x : ℝ, 0 < x ∧ x = 1 + 1 / x ↔ x = (1 + √5) / 2) ∧
    -- it is irrational, and all its digits are 1
    Irrational ((1 + √5) / 2) ∧ (∀ k, a ((1 + √5) / 2) k = 1) ∧
    -- nested closed intervals with lengths tending to 0 have exactly one common point
    (∀ l r : ℕ → ℝ, (∀ k, l k ≤ r k) →
      (∀ k, Set.Icc (l (k + 1)) (r (k + 1)) ⊆ Set.Icc (l k) (r k)) →
      Tendsto (fun k => r k - l k) atTop (𝓝 0) → ∃! x, ∀ k, x ∈ Set.Icc (l k) (r k)) ∧
    -- a number that is approached too well is irrational
    (∀ (x : ℝ) (p q : ℕ → ℤ), (∀ k, 0 < |q k * x - p k|) →
      Tendsto (fun k => |q k * x - p k|) atTop (𝓝 0) → Irrational x) := by
  obtain ⟨g1, g2, g3, -, -⟩ := golden_facts
  refine ⟨fun x => ⟨fun ⟨x0, hx⟩ => ?_, ?_⟩, golden_irrational, golden_digits, nested,
    irrational_of_close⟩
  · have e : x ^ 2 = x + 1 := by
      have := congrArg (· * x) hx
      simp only [add_mul, div_mul_cancel₀ _ x0.ne'] at this
      linarith
    have f : (x - golden) * (x + golden - 1) = 0 := by linear_combination e - g1
    rcases mul_eq_zero.mp f with h | h
    · exact sub_eq_zero.mp h
    · linarith
  · rintro rfl
    exact ⟨one_pos.trans g3, g2⟩

end Arche.Developments.NameForEveryNumber.Claim5
