import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresTwoFactorsThreeCorners1.Hours
open Finset

def cell (m n : ℕ) (a : Fin 12) := (a.val % m, a.val % n)

theorem counts (m n : ℕ) (hm : m ∣ 12) (hn : n ∣ 12) :
    (univ.image (cell m n)).card = m.lcm n ∧
    ∀ p ∈ univ.image (cell m n),
      (univ.filter fun a => cell m n a = p).card = 12 / m.lcm n := by
  let l := m.lcm n
  have hd : l ∣ 12 := Nat.lcm_dvd hm hn
  have hp : 0 < l := Nat.pos_of_dvd_of_pos hd (by decide)
  have hl : l ≤ 12 := Nat.le_of_dvd (by decide) hd
  have same (a b : Fin 12) : cell m n a = cell m n b ↔ a.val % l = b.val % l := by
    rw [cell,cell,Prod.mk.injEq]
    exact Nat.modEq_and_modEq_iff_modEq_lcm
  constructor
  · symm
    change l = _
    conv => lhs; rw [← card_range l]
    refine card_bij (fun i hi => cell m n ⟨i,(mem_range.mp hi).trans_le hl⟩)
      (fun _ _ => mem_image_of_mem _ (mem_univ _)) ?_ ?_
    · intro i hi j hj e
      simpa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] using
        (same _ _).mp e
    · intro p h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact ⟨a.val % l,mem_range.mpr (Nat.mod_lt _ hp),(same _ _).mpr (Nat.mod_mod _ _)⟩
  · intro p h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    change _ = 12/l
    conv => rhs; rw [← card_range (12/l)]
    have bound (i : ℕ) (hi : i ∈ range (12/l)) : a.val % l + l*i < 12 := by
      calc
        _ < l + l*i := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
        _ = l*(i+1) := by ring
        _ ≤ l*(12/l) := Nat.mul_le_mul_left _ (mem_range.mp hi)
        _ = _ := Nat.mul_div_cancel' hd
    refine card_bij' (fun b _ => b.val/l) (fun i hi => ⟨_,bound i hi⟩) ?_ ?_ ?_ ?_
    · intro b _
      rw [mem_range,Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hd]
      exact b.isLt
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(same _ _).mpr (by
        change (a.val % l + l*i) % l = _
        rw [Nat.add_mul_mod_self_left,Nat.mod_mod])⟩
    · intro b hb
      apply Fin.ext
      change a.val % l + l*(b.val/l) = b.val
      rw [← (same _ _).mp (mem_filter.mp hb).2,Nat.mod_add_div]
    · intro i hi
      change (a.val % l + l*i)/l = i
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt _ hp),zero_add]

theorem crossed (m n : ℕ) (hm : m ∣ 12) (hn : n ∣ 12) (a c : Fin 12) :
    ((∃ b : Fin 12, cell m n b = (a.val % m, c.val % n)) ↔
      a.val % Nat.gcd m n = c.val % Nat.gcd m n) ∧
    (∀ b : Fin 12, cell m n b = (a.val % m, c.val % n) →
      cell m n (a-b+c) = (c.val % m, a.val % n)) ∧
    ((∃ b : Fin 12, cell m n b = (a.val % m, c.val % n)) →
      ∃ b : Fin 12, cell m n b = (c.val % m, a.val % n)) := by
  have rev (b : Fin 12) (h : cell m n b = (a.val % m, c.val % n)) :
      cell m n (a-b+c) = (c.val % m, a.val % n) := by
    have ha : b.val ≡ a.val [MOD m] := congrArg Prod.fst h
    have hc : b.val ≡ c.val [MOD n] := congrArg Prod.snd h
    have eq : (a-b+c).val + b.val ≡ a.val + c.val [MOD 12] := by
      change ((a-b+c)+b).val = (a+c).val
      congr 1
      abel
    refine Prod.ext (ha.add_right_cancel ?_) (hc.add_right_cancel (eq.of_dvd hn))
    rw [Nat.add_comm c.val a.val]
    exact eq.of_dvd hm
  refine ⟨⟨?_, ?_⟩, rev, fun ⟨b,hb⟩ => ⟨a-b+c, rev b hb⟩⟩
  · rintro ⟨b,hb⟩
    have ha : b.val ≡ a.val [MOD m] := congrArg Prod.fst hb
    have hc : b.val ≡ c.val [MOD n] := congrArg Prod.snd hb
    exact (ha.symm.of_dvd (Nat.gcd_dvd_left m n)).trans (hc.of_dvd (Nat.gcd_dvd_right m n))
  · intro h
    obtain ⟨k, hk, hk'⟩ := Nat.chineseRemainder' (show a.val ≡ c.val [MOD Nat.gcd m n] from h)
    exact ⟨⟨k % 12, Nat.mod_lt k (by decide)⟩, Prod.ext
      (((Nat.mod_modEq k 12).of_dvd hm).trans hk)
      (((Nat.mod_modEq k 12).of_dvd hn).trans hk')⟩


theorem certificate (m n : ℕ) (hm : m ∣ 12) (hn : n ∣ 12) :
    ((univ.image (cell m n)).card = m.lcm n ∧
    ∀ p ∈ univ.image (cell m n),
      (univ.filter fun a => cell m n a = p).card = 12 / m.lcm n) ∧
    ∀ a c : Fin 12,
    ((∃ b : Fin 12, cell m n b = (a.val % m, c.val % n)) ↔
      a.val % Nat.gcd m n = c.val % Nat.gcd m n) ∧
    (∀ b : Fin 12, cell m n b = (a.val % m, c.val % n) →
      cell m n (a-b+c) = (c.val % m, a.val % n)) ∧
    ((∃ b : Fin 12, cell m n b = (a.val % m, c.val % n)) →
      ∃ b : Fin 12, cell m n b = (c.val % m, a.val % n)) := by
  exact ⟨counts m n hm hn, crossed m n hm hn⟩

example : (univ.image (cell 6 2)).card = 6 :=
  (counts 6 2 (by decide) (by decide)).1

end Arche.Lessons.Astra.ClaimsDevAlgStructuresTwoFactorsThreeCorners1.Hours
