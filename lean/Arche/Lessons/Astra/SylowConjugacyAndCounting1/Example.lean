import Mathlib

noncomputable section
open Equiv Subgroup
namespace Arche.Lessons.Astra.SylowConjugacyAndCounting1.Example
set_option autoImplicit false

abbrev S := Perm (Fin 4)

-- Label the corners 0,1,2,3 in cyclic order.
def r : S := c[0,1,2,3]
def x : S := swap 0 2 * swap 1 3
def y : S := swap 0 1 * swap 2 3
def D := centralizer ({x} : Set S)

lemma memD (w : S) : w ∈ D ↔ x * w = w * x := by
  simp [D, mem_centralizer_iff]

lemma cardD : Nat.card D = 8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight memD), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

lemma sylowCard : Nat.card D = 2 ^ (Nat.card S).factorization 2 := by
  have card : Nat.card S = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have h : (24:ℕ).factorization 2 = 3 := by
    have a : 2^3 ∣ 24 := by decide
    have b : ¬ 2^4 ∣ 24 := by decide
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 24 ≠ 0)] at a b
    omega
  rw [cardD, card, h]
  decide

def P : Sylow 2 S := Sylow.ofCard D sylowCard

lemma self_normalizing : normalizer (D : Set S) = D := by
  refine le_antisymm ?_ D.le_normalizer
  have hr : r ∈ D := (memD _).mpr (by decide)
  have test : ∀ g : S, x * (g*r*g⁻¹) = (g*r*g⁻¹)*x → x*g = g*x := by decide +kernel
  intro g hg
  exact (memD g).mpr (test g ((memD _).mp ((mem_normalizer_iff.mp hg r).mp hr)))

theorem certificate :
    P.toSubgroup = D ∧ Nat.card D = 8 ∧
    (D : Set S) = {1,r,x,r⁻¹,swap 0 2,swap 1 3,y,swap 0 3 * swap 1 2} ∧
    normalizer (P : Set S) = D ∧
    x ∈ P ∧ y ∈ P ∧ r ∈ P ∧ x = r^2 ∧
    (∀ g ∈ P, x*g = g*x) ∧ y*r ≠ r*y ∧ ¬ IsMulCommutative D ∧
    x ≠ y ∧ x.cycleType = y.cycleType ∧ y = (swap 1 2 : S) * x * (swap 1 2 : S)⁻¹ ∧
    (∀ g ∈ normalizer (P : Set S), g*x*g⁻¹ = x) ∧
    ¬ ∃ g ∈ normalizer (P : Set S), y = g*x*g⁻¹ := by
  have hy : y ∈ D := (memD _).mpr (by decide)
  have hr : r ∈ D := (memD _).mpr (by decide)
  have bad : y*r ≠ r*y := by decide
  have fix (g : S) (hg : g ∈ normalizer (D : Set S)) : g*x*g⁻¹ = x := by
    rw [self_normalizing] at hg
    rw [← (memD _).mp hg, mul_inv_cancel_right]
  refine ⟨rfl, cardD, ?_, self_normalizing, (memD _).mpr rfl, hy, hr, by decide,
    fun g hg => (memD _).mp hg, bad, ?_, by decide, ?_, by decide, fix, ?_⟩
  · ext g
    simp only [SetLike.mem_coe, memD, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide +kernel
  · intro h
    exact bad (congrArg Subtype.val (mul_comm' (⟨y,hy⟩ : D) (⟨r,hr⟩ : D)))
  · exact Perm.isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨(swap 1 2 : S), by decide⟩)
  · rintro ⟨g,hg,e⟩
    exact (by decide : y ≠ x) (e.trans (fix g hg))

end Arche.Lessons.Astra.SylowConjugacyAndCounting1.Example
