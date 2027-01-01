import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Hours

abbrev Hour := Fin 12

def Pattern (r : Hour → Hour → Prop) (d : ℕ) :=
  ∀ a b, r a b ↔ a.val % d = b.val % d

theorem addition (r : Hour → Hour → Prop) (h : Equivalence r) :
    (∀ a b c e, r a b → r c e → r (a + c) (b + e)) ↔
      ∃ d : ℕ, d ∣ 12 ∧ Pattern r d := by
  constructor
  · intro add
    -- Pull the class of zero back along the map from the integers to the clock.
    let R : ZMod 12 → ZMod 12 → Prop := r
    have shift (x y z : ZMod 12) (xy : R x y) : R (x + z) (y + z) :=
      add x y z z xy (h.refl z)
    let H : AddSubgroup ℤ := {
      carrier := {x | R (x : ZMod 12) 0}
      zero_mem' := by simp only [Set.mem_ofPred_eq, Int.cast_zero]; exact h.refl _
      add_mem' := by
        intro x y hx hy
        change R ((↑(x + y : ℤ)) : ZMod 12) 0
        rw [Int.cast_add]
        simpa using (show R ((x : ZMod 12) + y) (0 + 0) from add _ _ _ _ hx hy)
      neg_mem' := by
        intro x hx
        change R ((↑(-x : ℤ)) : ZMod 12) 0
        rw [Int.cast_neg]
        have e := shift x 0 (-x) hx
        simp only [add_neg_cancel, zero_add] at e
        exact h.symm e }
    obtain ⟨k, hk⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
    rw [← Int.zmultiples_natAbs k] at hk
    have mem (x : ℤ) : R (x : ZMod 12) 0 ↔ (k.natAbs : ℤ) ∣ x := by
      change x ∈ H ↔ _
      rw [← hk, Int.mem_zmultiples_iff]
    refine ⟨k.natAbs, ?_, ?_⟩
    · have e := (mem 12).mp (by norm_num; exact h.refl _)
      exact_mod_cast e
    · intro a b
      rw [← Nat.ModEq, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← mem, Int.cast_sub,
        Int.cast_natCast, Int.cast_natCast]
      have cast (x : Hour) : @Eq (ZMod 12) (x.val : ZMod 12) x := ZMod.natCast_zmod_val (n := 12) x
      have diff (x y : ZMod 12) : R x y ↔ R (y - x) 0 := by
        constructor
        · intro xy
          simpa [sub_eq_add_neg] using shift y x (-x) (h.symm xy)
        · intro e
          have v := shift (y - x) 0 x e
          rw [sub_add_cancel, zero_add] at v
          exact h.symm v
      rw [cast, cast]
      exact diff a b
  · rintro ⟨d,hd,p⟩ a b c e ab ce
    rw [p, Fin.val_add, Fin.val_add, Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd]
    exact Nat.ModEq.add ((p _ _).mp ab) ((p _ _).mp ce)

def heap (d : ℕ) (a : Hour) : Finset Hour :=
  Finset.univ.filter fun b => a.val % d = b.val % d

set_option maxHeartbeats 1000000 in
theorem counts (d : ℕ) (hd : d ∣ 12) :
    (Finset.univ.image (heap d)).card = d ∧ ∀ a, (heap d a).card = 12 / d := by
  have bound := Nat.le_of_dvd (by decide : 0 < 12) hd
  interval_cases d <;> first | exact (by decide) | exact False.elim (by revert hd; decide)

end Arche.Lessons.Astra.ClaimsDevAlgStructuresQuotientWhatOneMayForget1.Hours
