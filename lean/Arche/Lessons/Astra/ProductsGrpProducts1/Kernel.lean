import Mathlib

namespace Arche.Lessons.Astra.ProductsGrpProducts1.Kernel

open Subgroup

lemma bezout {G : Type*} [Group G] {a : G} {n : ℕ} (ha : orderOf a = n) (s : ℤ) :
    zpowers (a ^ Int.gcd n s) = zpowers (a ^ s) := by
  rw [← zpow_natCast, ← zpowers_zpow_sup, zpow_natCast, ← ha, pow_orderOf_eq_one,
    zpowers_one_eq_bot, bot_sup_eq]

theorem kernel {G : Type*} [Group G] (a b : G) (n m : ℕ) (t : ℤ) (hn : 0 < n) (_hm : 0 < m)
    (ha : orderOf a = n) (hb : orderOf b = m) (form : ∀ x : G, ∃ i j : ℤ, x = a ^ i * b ^ j) :
    let u := Int.gcd n (t-1)
    ∀ F : G →* Multiplicative (ZMod u) × Multiplicative (ZMod m),
      (∀ i j : ℤ, F (a ^ i * b ^ j) =
        (Multiplicative.ofAdd (i : ZMod u), Multiplicative.ofAdd (j : ZMod m))) →
      F.ker = zpowers (a ^ u) ∧ zpowers (a ^ u) = zpowers (a ^ (t-1)) ∧
      Nat.card (zpowers (a ^ (t-1))) = n / u := by
  intro u F hF
  have h := bezout ha (t-1)
  refine ⟨le_antisymm ?_ ?_, h, ?_⟩
  · intro x hx
    obtain ⟨i,j,rfl⟩ := form x
    rw [MonoidHom.mem_ker, hF] at hx
    have hi : (i : ZMod u) = 0 := congrArg (fun z => z.1.toAdd) hx
    have hj : (j : ZMod m) = 0 := congrArg (fun z => z.2.toAdd) hx
    have bj : b ^ j = 1 := orderOf_dvd_iff_zpow_eq_one.mp (by
      rw [hb]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj)
    obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    rw [bj, mul_one, zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem _ (mem_zpowers _) _
  · rw [zpowers_le, MonoidHom.mem_ker]
    change F (a ^ u) = (1,1)
    simpa using hF (u : ℤ) 0
  · have hu : 0 < u := Int.gcd_pos_of_ne_zero_left _ (by omega)
    have hd : u ∣ orderOf a := by
      rw [ha, ← Int.natCast_dvd_natCast]
      exact Int.gcd_dvd_left _ _
    rw [← h, Nat.card_zpowers, orderOf_pow_of_dvd hu.ne' hd, ha]

end Arche.Lessons.Astra.ProductsGrpProducts1.Kernel
