import Arche.Lessons.Solvable.CommutatorCalculus

set_option autoImplicit false
namespace Arche.Lessons.Astra.SolvableCommutators1.Product
noncomputable section

open scoped commutatorElement
open Arche.Lessons.Solvable.CommutatorCalculus

def tri (n : ℤ) := n*(n-1)/2

lemma double (n : ℤ) : 2*tri n = n*(n-1) := by
  apply Int.mul_ediv_cancel'
  rcases Int.even_or_odd n with h|h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · exact dvd_mul_of_dvd_right (by rw [Int.odd_iff] at h; omega) _

theorem certificate {G : Type*} [Group G] (x y : G)
    (hx : Commute ⁅x,y⁆ x) (hy : Commute ⁅x,y⁆ y) (n : ℤ) :
    (x*y)^n = x^n * y^n * ⁅y,x⁆^(n*(n-1)/2) := by
  let d := ⁅y,x⁆
  have dx : Commute d x := by unfold d; rw [← inverse_rule]; exact hx.inv_left
  have dy : Commute d y := by unfold d; rw [← inverse_rule]; exact hy.inv_left
  have hp := powers_by_homomorphism y x dy dx
  have pass (k : ℤ) : y^k * x = x * y^k * d^k := by
    rw [exchange (y^k) x, ←(hp.2.1 k).1]
    exact ((dx.zpow_left k).mul_right (dy.zpow_zpow k k)).eq
  have pos (k : ℕ) : (x*y)^(k:ℤ) = x^(k:ℤ)*y^(k:ℤ)*d^(tri k) := by
    induction k with
    | zero => simp [tri]
    | succ k ih =>
      have t : tri (k+1) = (k:ℤ) + tri k := by
        linarith only [double (k+1),double k]
      rw [Nat.cast_succ,t,zpow_add,zpow_one,ih,mul_assoc _ (d^_), 
        ((dx.mul_right dy).zpow_left _).eq,←mul_assoc,←mul_assoc,
        mul_assoc (x^_) (y^_) x, pass, mul_assoc (x^_) _ y,
        mul_assoc _ (d^_) y,(dy.zpow_left _).eq]
      simp only [zpow_add,zpow_one,mul_assoc]
  change _ = _ * d^(tri n)
  obtain ⟨k,rfl|rfl⟩ := n.eq_nat_or_neg
  · exact pos k
  · have t : tri (-(k:ℤ)) = -(tri k) + (-(k:ℤ)) * (-(k:ℤ)) := by
      linarith only [double (-(k:ℤ)),double k]
    rw [zpow_neg,pos,mul_inv_rev,mul_inv_rev,←zpow_neg,←zpow_neg,←zpow_neg,
      exchange (y^_) (x^_),hp.1,←mul_assoc,←zpow_add,←t]
    exact ((dx.zpow_zpow _ _).mul_right (dy.zpow_zpow _ _)).eq

end
end Arche.Lessons.Astra.SolvableCommutators1.Product
