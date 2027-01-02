import Arche.Lessons.GroupProofs.FreeCentralisers1.Torsion

/-! Proper powers, and the root of an element of a free group. The uniqueness of the root is proved
from a common power, which each file on commuting elements supplies in its own way. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.Shared

open FreeGroup FreeWords1.PeelConjugator

/-- `g` is a proper power: `g = h ^ k` with `k ≥ 2`. The identity is one. -/
def IsProperPower {G : Type*} [Group G] (g : G) : Prop := ∃ (h : G) (k : ℕ), 2 ≤ k ∧ g = h ^ k

/-- `r` is a root of `g` with the exponent `k`: `g = r ^ k` with `k ≥ 1`, and `r` is not a proper
power. -/
structure IsRoot {G : Type*} [Group G] (g r : G) (k : ℕ) : Prop where
  pos : 1 ≤ k
  eq : g = r ^ k
  prim : ¬ IsProperPower r

theorem IsRoot.ne_zero {G : Type*} [Group G] {g r : G} {k : ℕ} (h : IsRoot g r k) : k ≠ 0 :=
  Nat.pos_iff_ne_zero.mp h.pos

section

variable {G : Type*} [Group G]

theorem ne_one {r : G} (h : ¬ IsProperPower r) : r ≠ 1 := by
  rintro rfl
  exact h ⟨1, 2, le_rfl, (one_pow 2).symm⟩

/-- If `s⁻¹ = x ^ l` then `s = (x⁻¹) ^ l`. -/
theorem prim_inv {s : G} (h : ¬ IsProperPower s) : ¬ IsProperPower s⁻¹ := by
  rintro ⟨x, l, hl, e⟩
  exact h ⟨x⁻¹, l, hl, by rw [inv_pow, ← e, inv_inv]⟩

/-- If `t ^ i` is not a proper power then `i = 1` or `i = -1`. -/
theorem unit_exponent {t : G} {i : ℤ} (h : ¬ IsProperPower (t ^ i)) : i = 1 ∨ i = -1 := by
  by_contra! c
  rcases eq_or_ne i 0 with rfl | h0
  · exact ne_one h (zpow_zero t)
  rcases le_or_gt 0 i with p | p
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le p
    exact h ⟨t, m, by omega, zpow_natCast t m⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -m := ⟨i.natAbs, by omega⟩
    exact h ⟨t⁻¹, m, by omega, by rw [zpow_neg, zpow_natCast, inv_pow]⟩

/-- Two roots of one element that are powers of one element are equal, with equal exponents. -/
theorem root_unique [IsMulTorsionFree G] {g r s : G} {k l : ℕ} (hr : IsRoot g r k)
    (hs : IsRoot g s l) (common : ∃ (t : G) (i j : ℤ), r = t ^ i ∧ s = t ^ j) : r = s ∧ k = l := by
  have hk := hr.pos
  have inj : Function.Injective fun n : ℤ => r ^ n :=
    IsMulTorsionFree.zpow_right_injective (ne_one hr.prim)
  have e : r ^ k = s ^ l := hr.eq.symm.trans hs.eq
  have cases : r = s ∨ s = r⁻¹ := by
    obtain ⟨t, i, j, rfl, rfl⟩ := common
    rcases unit_exponent hr.prim with rfl | rfl <;> rcases unit_exponent hs.prim with rfl | rfl <;>
      simp
  rcases cases with rfl | rfl
  · refine ⟨rfl, ?_⟩
    have := @inj k l (by simpa using e)
    omega
  · exfalso
    have := @inj k (-l) (by simpa using e)
    omega

end

/-- Every element other than `e` of a free group has a root: take roots as long as possible, the
length goes down. -/
theorem exists_root {X : Type*} (g : FreeGroup X) (ne : g ≠ 1) : ∃ r k, IsRoot g r k := by
  classical
  induction n : g.norm using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases h : IsProperPower g
    · obtain ⟨x, m, hm, rfl⟩ := h
      have hx : x ≠ 1 := by
        rintro rfl
        exact ne (one_pow m)
      obtain ⟨r, k, hr⟩ := ih x.norm (n ▸ Torsion.norm_lt hx hm) x hx rfl
      exact ⟨r, k * m, Nat.mul_pos hr.pos (by omega), by rw [pow_mul, ← hr.eq], hr.prim⟩
    · exact ⟨g, 1, le_rfl, (pow_one g).symm, h⟩

/-- Reduction to a cyclically reduced element: if whatever fixes a non-empty cyclically reduced word
`c` under conjugation is, together with `c`, a power of one element, then two elements commute iff
they are powers of one element. Write `u = a c a⁻¹` and pass from `v` to `a⁻¹ v a`. -/
theorem commuting_of_reduced {X : Type*}
    (key : ∀ c : List (X × Bool), c ≠ [] → FreeGroup.IsCyclicallyReduced c → ∀ v : FreeGroup X,
      v * FreeGroup.mk c * v⁻¹ = FreeGroup.mk c →
        ∃ (t : FreeGroup X) (i j : ℤ), FreeGroup.mk c = t ^ i ∧ v = t ^ j) (u v : FreeGroup X) :
    u * v = v * u ↔ ∃ (t : FreeGroup X) (i j : ℤ), u = t ^ i ∧ v = t ^ j := by
  classical
  constructor
  · intro h
    rcases eq_or_ne u 1 with rfl | hu
    · exact ⟨v, 0, 1, (zpow_zero v).symm, (zpow_one v).symm⟩
    -- `u = a c a⁻¹`, and `v' = a⁻¹ v a` commutes with `c`
    obtain ⟨w, hw⟩ := decomposition u
    have cyc := cyclicReduction_cyclic u
    generalize cyclicReduction u = c at hw cyc
    have eu : u = FreeGroup.mk w * FreeGroup.mk c * (FreeGroup.mk w)⁻¹ := by
      rw [inv_mk, mul_mk, mul_mk, ← hw, mk_toWord]
    generalize FreeGroup.mk w = a at eu
    have hc : c ≠ [] := by
      rintro rfl
      exact hu (by rw [eu, ← one_eq_mk, mul_one, mul_inv_cancel])
    have fix : a⁻¹ * v * a * FreeGroup.mk c * (a⁻¹ * v * a)⁻¹ = FreeGroup.mk c := by
      have ec : FreeGroup.mk c = a⁻¹ * u * a := by rw [eu]; group
      rw [ec]
      calc a⁻¹ * v * a * (a⁻¹ * u * a) * (a⁻¹ * v * a)⁻¹ = a⁻¹ * (v * u) * v⁻¹ * a := by group
        _ = a⁻¹ * (u * v) * v⁻¹ * a := by rw [h]
        _ = a⁻¹ * u * a := by group
    obtain ⟨t, i, j, hi, hj⟩ := key c hc cyc _ fix
    refine ⟨a * t * a⁻¹, i, j, ?_, ?_⟩
    · rw [conj_zpow, ← hi, eu]
    · rw [conj_zpow, ← hj]
      group
  · rintro ⟨t, i, j, rfl, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]

end Arche.Lessons.GroupProofs.FreeCentralisers1.Shared
