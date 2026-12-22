import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check09
abbrev C := ZMod 12
-- Every nonempty orbit has a member containing zero: translate by minus
-- any element. Enumerate these members and deduplicate their full orbits.
def orbits (k : ℕ) :=
  ((Finset.univ.erase (0 : C)).powersetCard (k-1)).image fun S =>
    Finset.univ.image fun g : C => (insert 0 S).image (g + ·)


open Finset
def translates (S : Finset C) := univ.image fun g : C => S.image (g + ·)
def allOrbits (k : ℕ) := (univ.powersetCard k).image translates
lemma same (S : Finset C) (a : C) : translates (S.image (a + ·)) = translates S := by
  ext T
  simp only [translates,mem_image,mem_univ,true_and,image_image,Function.comp_def,← add_assoc]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g+a,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨g-a,by simp⟩

lemma exhaustive (k : ℕ) (hk : 0 < k) : allOrbits k = orbits k := by
  ext o
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    have sc := (mem_powersetCard.mp hS).2
    obtain ⟨a,ha⟩ := card_pos.mp (sc.symm ▸ hk : 0 < S.card)
    let T := S.image (-a + ·)
    have ht : 0 ∈ T := mem_image.mpr ⟨a,ha,neg_add_cancel a⟩
    have tc : T.card = k := (card_image_of_injective S (add_right_injective (-a))).trans sc
    refine mem_image.mpr ⟨T.erase 0,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
    · rw [card_erase_of_mem ht,tc]
    · change translates (insert 0 (T.erase 0)) = translates S
      rw [insert_erase ht]
      exact same S (-a)
  · intro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨sub,tc⟩ := mem_powersetCard.mp hT
    have no : 0 ∉ T := fun h => notMem_erase _ _ (sub h)
    refine mem_image.mpr ⟨insert 0 T,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,rfl⟩
    rw [card_insert_of_notMem no,tc]
    omega

def total (k d : ℕ) := ((allOrbits k).filter fun o => o.card = d).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate : total 2 6 = 1 ∧ total 2 12 = 5 ∧ 66 % 4 = 2 ∧
    total 3 4 = 1 ∧ total 3 12 = 18 ∧ 220 % 3 = 1 := by
  unfold total
  rw [exhaustive 2 (by decide), exhaustive 3 (by decide)]
  decide
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check09
