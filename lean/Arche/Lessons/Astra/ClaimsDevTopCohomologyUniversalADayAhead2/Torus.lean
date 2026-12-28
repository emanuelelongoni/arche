import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Torus

abbrev V := ZMod 7
/-- Entries for steps of sizes 1, 2 and 3, respectively, with a minus sign for reversal. -/
abbrev Table := V → Fin 3 → ℚ

def Cocycle (h : Table) : Prop := ∀ i,
  h i 0 + h (i+1) 1 = h i 2 ∧ h i 1 + h (i+2) 0 = h i 2

def first (h : Table) : ℚ := h 0 0 + h 1 0 - h 0 1
def second (h : Table) : ℚ := h 0 1 + h 2 1 + h 4 2

def Coboundary (h : Table) : Prop := ∃ c : V → ℚ, ∀ i,
  h i 0 = c (i+1) - c i ∧ h i 1 = c (i+2) - c i ∧ h i 2 = c (i+3) - c i

private theorem exact_of_periods (h : Table) (hh : Cocycle h)
    (ha : first h = 0) (hb : second h = 0) : Coboundary h := by
  -- The two triangles at i make the first period independent of the starting town.
  let d (i : V) := h i 0 + h (i+1) 0 - h i 1
  have step (i : V) : d (i+1) = d i := by
    unfold d
    rw [show i+1+1 = i+2 by ring]
    linarith [(hh i).1, (hh i).2]
  have two (i : V) : h i 1 = h i 0 + h (i+1) 0 := by
    have hd : d i = 0 := by
      rw [← ZMod.natCast_zmod_val i]
      generalize i.val = n
      induction n with
      | zero => rw [Nat.cast_zero]; simpa [d,first] using ha
      | succ n ih => rw [Nat.cast_succ, step, ih]
    exact (sub_eq_zero.mp hd).symm
  -- The second period now unfolds into seven consecutive steps of size one.
  have full : h 0 0 + h 1 0 + h 2 0 + h 3 0 + h 4 0 + h 5 0 + h 6 0 = 0 := by
    unfold second at hb
    rw [← (hh 4).2, two 0, two 2, two 4, zero_add,
      show (2 : V)+1 = 3 by decide, show (4 : V)+1 = 5 by decide,
      show (4 : V)+2 = 6 by decide] at hb
    linarith
  let c (i : V) := ∑ j ∈ Finset.range i.val, h j 0
  have one (i : V) : h i 0 = c (i+1) - c i := by
    by_cases hi : i.val + 1 < 7
    · have he : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, show (1 : V).val = 1 by decide, Nat.mod_eq_of_lt hi]
      simp only [c, he, Finset.sum_range_succ, ZMod.natCast_zmod_val]
      ring
    · have hv : i.val = 6 := by have := i.val_lt; omega
      have he : i + 1 = 0 := by rw [← ZMod.natCast_zmod_val i,hv]; decide
      have he' : i = 6 := by rw [← ZMod.natCast_zmod_val i,hv]; decide
      simp only [c, he, hv, ZMod.val_zero]
      norm_num [Finset.sum_range_succ]
      rw [he']
      linarith
  refine ⟨c, fun i => ⟨one i, ?_, ?_⟩⟩
  · rw [two, one i, one (i+1), show i+1+1 = i+2 by ring]
    ring
  · rw [← (hh i).2, two, one i, one (i+1), one (i+2),
      show i+1+1 = i+2 by ring, show i+2+1 = i+3 by ring]
    ring

theorem certificate (f g : Table) (hf : Cocycle f) (hg : Cocycle g)
    (ha : first f = first g) (hb : second f = second g) : Coboundary (f - g) := by
  apply exact_of_periods
  · intro i
    simp only [Pi.sub_apply]
    constructor <;> linarith [(hf i).1, (hf i).2, (hg i).1, (hg i).2]
  · simp only [first, Pi.sub_apply] at ha ⊢
    linarith
  · simp only [second, Pi.sub_apply] at hb ⊢
    linarith

end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Torus
