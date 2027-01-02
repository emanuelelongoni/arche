import Arche.Lessons.Astra.ClassificationOrder2.Shared
import Arche.Lessons.Astra.ClassificationOrder2.Roots

namespace Arche.Lessons.Astra.ClassificationOrder2.Models

open Shared DihedralGroup

theorem cyclic {m : ℕ} (hm : 3 ≤ m) : Twist (C (2*m)) m 1 := by
  let : NeZero (2*m) := ⟨by omega⟩
  let g : C (2*m) := Multiplicative.ofAdd 1
  have hg : orderOf g = 2*m := ZMod.addOrderOf_one _
  refine ⟨cardC _, by omega, g^2, g^m, ?_, ?_, ?_⟩
  · rw [orderOf_pow_of_dvd two_ne_zero (show 2 ∣ orderOf g by rw [hg]; exact dvd_mul_right 2 m), hg,
      Nat.mul_div_cancel_left m two_pos]
  · rw [orderOf_pow_of_dvd (by omega : m ≠ 0) (show m ∣ orderOf g by rw [hg]; exact dvd_mul_left m 2), hg,
      Nat.mul_div_cancel _ (by omega)]
  · rw [mul_comm (g^m) (g^2), mul_inv_cancel_right, pow_one]

private theorem flip {n t : ℕ} (h : n ∣ t+1) :
    (sr 0 : D n) * r 1 * (sr 0)⁻¹ = (r 1)^t := by
  have eq : ((r 1 : D n)^t) * r 1 = 1 := by
    rw [← pow_succ, ← orderOf_dvd_iff_pow_eq_one, orderOf_r_one]
    exact h
  rw [← inv_eq_of_mul_eq_one_left eq, inv_sr, sr_mul_r, sr_mul_sr, inv_r, zero_add, zero_sub]

theorem mix {m t : ℕ} (hm : 3 ≤ m) (ho : Odd m) (ht : t < m) (hs : t^2 ≡ 1 [MOD m])
    (hn : t ≠ 1) :
    3 ≤ Nat.gcd (t+1) m ∧ Twist (C (Nat.gcd (t-1) m) × D (Nat.gcd (t+1) m)) m t := by
  obtain ⟨cop, prod⟩ := Roots.split hm ho ht hs
  let d := Nat.gcd (t-1) m
  let e := Nat.gcd (t+1) m
  have hp : d*e = m := prod
  have hd : d ≠ 0 := by intro h; rw [h,zero_mul] at hp; omega
  have tp : 1 ≤ t := by
    by_contra! h
    simp [show t=0 by omega, Nat.ModEq, Nat.mod_eq_of_lt (show 1 < m by omega)] at hs
  have he : e ≠ 1 := by
    intro h
    rw [h,mul_one] at hp
    have dvd : m ∣ t-1 := hp ▸ (show d ∣ t-1 from Nat.gcd_dvd_left _ _)
    have le := Nat.le_of_dvd (show 0 < t-1 by omega) dvd
    omega
  have eo : Odd e := Odd.of_dvd_nat ho (Nat.gcd_dvd_right _ _)
  let : NeZero d := ⟨hd⟩
  let c : C d := Multiplicative.ofAdd 1
  have oc : orderOf c = d := ZMod.addOrderOf_one _
  have fix : c^t = c := by
    have h : c^(t-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [oc]; exact Nat.gcd_dvd_left _ _)
    rw [← Nat.sub_add_cancel tp, pow_succ, h, one_mul]
  refine ⟨show 3 ≤ e by obtain ⟨k,hk⟩ := eo; omega, ?_, ht,
    (c, (r 1 : D e)), ((1:C d), (sr 0 : D e)), ?_, ?_, ?_⟩
  · change Nat.card (C d × D e) = _
    rw [Nat.card_prod, cardC, nat_card, mul_left_comm, hp]
  · rw [Prod.orderOf_mk, oc, orderOf_r_one, cop.lcm_eq_mul, hp]
  · rw [Prod.orderOf_mk, orderOf_one, orderOf_sr, Nat.lcm_one_left]
  · apply Prod.ext
    · simp [fix]
    · exact flip (show e ∣ t+1 from Nat.gcd_dvd_left _ _)

theorem polygon {m t : ℕ} (hm : 3 ≤ m) (ho : Odd m) (ht : t < m) (hs : t^2 ≡ 1 [MOD m])
    (_hn : t ≠ 1) (h : Nat.gcd (t-1) m = 1) : Twist (D m) m t := by
  have prod := (Roots.split hm ho ht hs).2
  rw [h, one_mul] at prod
  exact ⟨nat_card,ht,r 1,sr 0,orderOf_r_one,orderOf_sr _,
    flip (prod ▸ Nat.gcd_dvd_left _ _)⟩

end Arche.Lessons.Astra.ClassificationOrder2.Models
