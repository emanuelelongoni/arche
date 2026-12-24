import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace Arche.Developments.ProductsDirectNormalComplement.Check06

abbrev C (n : ℕ) := Multiplicative (ZMod n)

lemma cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card, ZMod.card]

lemma small {G H : Type} [Group G] [Group H]
    (h : Nat.Coprime (Nat.card G) (Nat.card H)) (f : G →* H) : f = 1 := by
  apply MonoidHom.ext
  intro x
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard (f x)))

-- A unit gives an automorphism by multiplication, with inverse multiplication by its inverse.
def twist (m n : ℕ) [NeZero m] [NeZero n] (a : (ZMod n)ˣ) :=
  (∀ i j : ZMod m, a ^ (i+j).val = a ^ i.val * a ^ j.val) ∧
  a ^ (0 : ZMod m).val = 1 ∧ a ^ (1 : ZMod m).val ≠ 1

lemma realize {m n : ℕ} [NeZero m] [NeZero n] (a : (ZMod n)ˣ) (ha : twist m n a) :
    ∃ f : C m →* MulAut (C n), f ≠ 1 := by
  let e : MulAut (C n) ≃* (ZMod n)ˣ :=
    (MulAutMultiplicative (ZMod n)).trans (ZMod.AddAutEquivUnits n).toMultiplicative
  let g : C m →* (ZMod n)ˣ :=
    { toFun := fun x => a ^ x.toAdd.val
      map_one' := ha.2.1
      map_mul' := fun x y => ha.1 x.toAdd y.toAdd }
  refine ⟨e.symm.toMonoidHom.comp g, fun h => ha.2.2 ?_⟩
  have eq := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  change e.symm (a ^ (1 : ZMod m).val) = 1 at eq
  exact e.symm.injective (eq.trans (map_one e.symm).symm)

theorem certificate :
    (∀ f : C 3 →* MulAut (C 5), f = 1) ∧
    (∃ f : C 3 →* MulAut (C 7), f ≠ 1) ∧
    (∃ f : C 4 →* MulAut (C 3), f ≠ 1) ∧
    (∀ f : Equiv.Perm (Fin 3) →* MulAut (C 2), f = 1) ∧
    (∀ f : alternatingGroup (Fin 5) →* MulAut (C 7), f = 1) ∧
    (∀ f : C 5 →* MulAut (C 3), f = 1) := by
  refine ⟨small ?_, ?_, ?_, small ?_, ?_, small ?_⟩
  · rw [IsCyclic.card_mulAut, cardC, cardC]; decide
  · apply realize ⟨2,4,by decide,by decide⟩; unfold twist; decide
  · apply realize (-1); unfold twist; decide
  · rw [IsCyclic.card_mulAut, cardC, show Nat.totient 2 = 1 by decide]
    exact Nat.coprime_one_right _
  · intro f
    have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h|h
    · have le := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp h)
      rw [IsCyclic.card_mulAut, cardC, nat_card_alternatingGroup] at le
      simp only [Nat.card_fin] at le
      exact False.elim ((by decide : ¬(Nat.factorial 5 / 2 ≤ Nat.totient 7)) le)
    · apply MonoidHom.ext
      intro x
      exact (show x ∈ f.ker by rw [h]; trivial)
  · rw [IsCyclic.card_mulAut, cardC, cardC]; decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check06
