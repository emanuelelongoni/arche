import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace Arche.Lessons.Astra.ClaimsDevGeoProjectiveOrderOnePictureInCommon1.Tables

open Function

private lemma unit_criterion (n : ℕ) (m : ℤ) :
    IsUnit (m : ZMod n) ↔ Int.gcd m n = 1 := by
  have h : Int.gcd m n = Nat.gcd m.natAbs n := rfl
  rw [h, ← Nat.coprime_iff_gcd_eq_one, ← ZMod.isUnit_iff_coprime]
  cases m <;> simp
  rw [← neg_add_rev]
  exact ⟨fun u => by simpa only [neg_neg] using u.neg, fun u => u.neg⟩

/-- The first two bijections say that each symbol occurs once per row
and once per column. The last bijection concerns the superposed tables. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) (m k : ℤ) :
    (((∀ x : ZMod n, Bijective fun y : ZMod n => (m : ZMod n) * x + y) ∧
       (∀ y : ZMod n, Bijective fun x : ZMod n => (m : ZMod n) * x + y)) ↔
       Int.gcd m n = 1) ∧
    (Bijective (fun p : ZMod n × ZMod n =>
      ((m : ZMod n) * p.1 + p.2, (k : ZMod n) * p.1 + p.2)) ↔
       Int.gcd (m-k) n = 1) := by
  have : NeZero n := ⟨by omega⟩
  rw [← unit_criterion, ← unit_criterion, Int.cast_sub]
  constructor
  · constructor
    · intro h
      obtain ⟨x,hx⟩ := (h.2 0).2 1
      exact isUnit_iff_exists_inv.mpr ⟨x, by simpa using hx⟩
    · intro h
      exact ⟨fun _ => Finite.injective_iff_bijective.mp fun _ _ e => add_left_cancel e,
        fun _ => Finite.injective_iff_bijective.mp fun _ _ e =>
          h.mul_right_inj.mp (add_right_cancel e)⟩
  · constructor
    · intro h
      obtain ⟨⟨x,y⟩,he⟩ := h.2 (1,0)
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      refine isUnit_iff_exists_inv.mpr ⟨x, ?_⟩
      dsimp at h1 h2
      linear_combination h1 - h2
    · intro h
      apply Finite.injective_iff_bijective.mp
      rintro ⟨x,y⟩ ⟨u,v⟩ he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      dsimp at h1 h2
      have eq : x = u := h.mul_right_inj.mp (by linear_combination h1 - h2)
      subst u
      exact Prod.ext rfl (add_left_cancel h1)

end Arche.Lessons.Astra.ClaimsDevGeoProjectiveOrderOnePictureInCommon1.Tables
