import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Candidates
open Set
def circle (x y z : ℝ) := x+y+z = 0 ∧ x^2+y^2+z^2 = 6

def proportional (x y : ℝ) :=
  ∃ l : ℝ, deriv (fun t => t+y) x = l * deriv (fun t => t*y) x ∧
    deriv (fun t => x+t) y = l * deriv (fun t => x*t) y

theorem certificate :
    circle (-1) (-1) 2 ∧
    (∀ x y z, circle x y z → z ≤ 2 ∧ (z = 2 → x = -1 ∧ y = -1)) ∧
    (∀ x y z, circle x y z → ∀ l m : ℝ, 0 = l + m*(2*x) → 0 = l + m*(2*y) →
      1 = l + m*(2*z) → (x = -1 ∧ y = -1 ∧ z = 2) ∨ (x = 1 ∧ y = 1 ∧ z = -2)) ∧
    (∀ B : ℝ, (∃ x y : ℝ, x*y = 1 ∧ B < x+y) ∧ (∃ x y : ℝ, x*y = 1 ∧ x+y < B)) ∧
    ∀ x y : ℝ, x*y = 1 → (proportional x y ↔ (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) := by
  refine ⟨by norm_num [circle],?_,?_,?_,?_⟩
  · rintro x y z ⟨s,e⟩
    have h : (x-y)^2 + 3*z^2 = 12 := by
      linear_combination 2*e - (x+y-z)*s
    refine ⟨by nlinarith [sq_nonneg (x-y)],?_⟩
    intro hz
    have : x = y := by nlinarith
    constructor <;> linarith
  · rintro x y z ⟨s,e⟩ l m a b d
    have ne : m ≠ 0 := by intro t; subst m; linarith
    have xy : x = y := mul_left_cancel₀ ne (by linarith)
    subst y
    have h : z = -2*x := by linarith
    subst z
    rcases (mul_eq_zero.mp (show (x+1)*(x-1) = 0 by nlinarith)) with q|q
    · left; refine ⟨by linarith,by linarith,by linarith⟩
    · right; refine ⟨by linarith,by linarith,by linarith⟩
  · intro B
    let t := |B|+1
    have h : 0 < t := by unfold t; positivity
    have k := inv_pos.mpr h
    exact ⟨⟨t,t⁻¹,mul_inv_cancel₀ h.ne',by unfold t at *; linarith [le_abs_self B]⟩,
      ⟨-t,-t⁻¹,by rw [neg_mul_neg,mul_inv_cancel₀ h.ne'],by unfold t at *; linarith [neg_le_abs B]⟩⟩
  intro x y h
  unfold proportional
  simp only [((hasDerivAt_id' x).add_const y).deriv, ((hasDerivAt_id' x).mul_const y).deriv,
    ((hasDerivAt_id' y).const_add x).deriv, ((hasDerivAt_id' y).const_mul x).deriv, one_mul,mul_one]
  constructor
  · rintro ⟨l,a,b⟩
    have ne : l ≠ 0 := by intro t; subst l; linarith
    have xy : x = y := mul_left_cancel₀ ne (by linarith)
    subst y
    rcases (mul_eq_zero.mp (show (x-1)*(x+1) = 0 by nlinarith)) with q|q
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨1,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Candidates
