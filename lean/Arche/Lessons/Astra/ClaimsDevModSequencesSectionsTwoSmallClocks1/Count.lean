import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModSequencesSectionsTwoSmallClocks1.Count

variable {m n : ℕ} [NeZero m] [NeZero n]

def Shows (r : ZMod m) (s : ZMod n) (x : ZMod (m*n)) : Prop :=
  ZMod.castHom (dvd_mul_right m n) (ZMod m) x = r ∧
  ZMod.castHom (dvd_mul_left n m) (ZMod n) x = s

private lemma readout (r : ZMod m) (s : ZMod n) (x : ZMod (m*n)) :
    Shows r s x ↔ x.val ≡ r.val [MOD m] ∧ x.val ≡ s.val [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold Shows
  have e (k : ℕ) (h : k ∣ m*n) :
      ZMod.castHom h (ZMod k) x = (x.val : ZMod k) := by
    rw [← map_natCast (ZMod.castHom h (ZMod k)), ZMod.natCast_zmod_val]
  rw [e, e]

private lemma count (r : ZMod m) (s : ZMod n)
    (h : r.val ≡ s.val [MOD m.gcd n]) :
    Nat.card {x : ZMod (m*n) // Shows r s x} = m.gcd n := by
  let c := (Nat.chineseRemainder' h).val
  let L := m.lcm n
  have hl : 0 < L := Nat.lcm_pos (NeZero.pos m) (NeZero.pos n)
  have hc : c < L := Nat.chineseRemainder'_lt_lcm h (NeZero.ne m) (NeZero.ne n)
  have pair : c ≡ r.val [MOD m] ∧ c ≡ s.val [MOD n] := (Nat.chineseRemainder' h).property
  have iff (x : ZMod (m*n)) : Shows r s x ↔ x.val % L = c := by
    rw [readout]
    constructor
    · intro hx
      have e : x.val % L = c % L :=
        Nat.mod_lcm (hx.1.trans pair.1.symm) (hx.2.trans pair.2.symm)
      exact e.trans (Nat.mod_eq_of_lt hc)
    · intro hx
      have e : x.val ≡ c [MOD m.lcm n] := hx.trans (Nat.mod_eq_of_lt hc).symm
      exact ⟨(e.of_dvd (Nat.dvd_lcm_left m n)).trans pair.1,
        (e.of_dvd (Nat.dvd_lcm_right m n)).trans pair.2⟩
  have bound (i : Fin (m.gcd n)) : c + L * i.val < m*n := by
    calc
      _ < L + L * i.val := Nat.add_lt_add_right hc _
      _ = (i.val+1)*L := by ring
      _ ≤ m.gcd n * L := Nat.mul_le_mul_right L i.isLt
      _ = _ := Nat.gcd_mul_lcm m n
  let e : Fin (m.gcd n) ≃ {x : ZMod (m*n) // Shows r s x} :=
    { toFun := fun i => ⟨↑(c + L*i.val), by
        rw [iff, ZMod.val_natCast_of_lt (bound i), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]⟩
      invFun := fun x => ⟨x.val.val / L, (Nat.div_lt_iff_lt_mul hl).mpr (by
        rw [show m.gcd n * L = m*n from Nat.gcd_mul_lcm m n]
        exact x.val.val_lt)⟩
      left_inv := fun i => Fin.ext (by
        dsimp
        rw [ZMod.val_natCast_of_lt (bound i), Nat.add_mul_div_left _ _ hl,
          Nat.div_eq_of_lt hc, zero_add])
      right_inv := fun x => Subtype.ext (by
        dsimp
        rw [← (iff x.val).mp x.property, Nat.mod_add_div, ZMod.natCast_zmod_val]) }
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)

theorem certificate (r : ZMod m) (s : ZMod n) :
    Nat.card {x : ZMod (m*n) // Shows r s x} =
      if (m.gcd n : ℤ) ∣ (r.val : ℤ) - s.val then m.gcd n else 0 := by
  split_ifs with h
  · exact count r s (Nat.modEq_iff_dvd.mpr h).symm
  · have : IsEmpty {x : ZMod (m*n) // Shows r s x} := by
      constructor
      intro x
      obtain ⟨hr,hs⟩ := (readout r s x.val).mp x.property
      exact h (Nat.modEq_iff_dvd.mp (((hs.of_dvd (Nat.gcd_dvd_right m n)).symm).trans
        (hr.of_dvd (Nat.gcd_dvd_left m n))))
    exact Nat.card_of_isEmpty

end Arche.Lessons.Astra.ClaimsDevModSequencesSectionsTwoSmallClocks1.Count
