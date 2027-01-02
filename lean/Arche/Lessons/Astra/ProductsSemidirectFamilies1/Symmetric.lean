import Arche.Lessons.Products.SemidirectFamilies
namespace Arche.Lessons.Astra.ProductsSemidirectFamilies1.Symmetric
open Equiv Subgroup
open Arche.Lessons.Products.SemidirectFamilies
open Arche.Lessons.Products.InternalSemidirectProducts

theorem split {n : ℕ} (h : 2 ≤ n) :
    ((alternatingGroup (Fin n)).Normal ∧
      ∀ t : Perm (Fin n), Perm.sign t = -1 → t^2 = 1 →
        (alternatingGroup (Fin n)).IsComplement' (zpowers t)) ∧
    (3 ≤ n → (∀ H : Subgroup (Perm (Fin n)), (alternatingGroup (Fin n)).IsComplement' H →
      ¬ H.Normal) ∧
      ¬ Nonempty (Perm (Fin n) ≃* (alternatingGroup (Fin n) × Multiplicative (ZMod 2)))) := by
  refine ⟨⟨inferInstance,fun t ht sq => familyOddInvolutionGivesComplement h t
    (by rw [ht];decide) sq⟩, fun hn => ⟨familyNoNormalAlternatingComplement hn,?_⟩⟩
  rintro ⟨e⟩
  exact familySymmetricNotAbstractDirectWithC2 hn ⟨e.symm⟩

theorem large {n : ℕ} (h : 5 ≤ n) (x : Fin n) (K : Subgroup (Perm (Fin n))) [K.Normal] :
    ¬ K.IsComplement' (MulAction.stabilizer (Perm (Fin n)) x) := by
  intro comp
  have c := familyPointComplementCardByOrders x K
    ((internalFactorisesIffFullProduct _ _).mpr comp.mul_eq) (disjoint_iff.mp comp.disjoint)
  have a := familyAlternatingOrderLarger h
  rcases exercise14LargeSymmetricNormalList n h K with rfl|rfl|rfl
  · rw [card_bot] at c
    omega
  · exact a.ne c.symm
  · have b := Nat.card_le_card_of_injective (Subgroup.inclusion
      (show alternatingGroup (Fin n) ≤ (⊤ : Subgroup (Perm (Fin n))) from le_top))
      (Subgroup.inclusion_injective _)
    omega

theorem indecomposable {n : ℕ} (h : 1 ≤ n) (A B : Type*) [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : ¬ Nonempty (Perm (Fin n) ≃* A × B) := by
  rintro ⟨e⟩
  let p := (MonoidHom.fst A B).comp e.toMonoidHom
  let q := (MonoidHom.snd A B).comp e.toMonoidHom
  have hp : p.ker ≠ ⊥ := by
    obtain ⟨b,hb⟩ := exists_ne (1 : B)
    intro bot
    have mem : e.symm (1,b) ∈ p.ker := by
      change (e (e.symm (1,b))).1 = 1
      rw [e.apply_symm_apply]
    rw [bot,mem_bot] at mem
    exact hb (congrArg Prod.snd (e.symm.injective (mem.trans e.symm.map_one.symm)))
  have hq : q.ker ≠ ⊥ := by
    obtain ⟨a,ha⟩ := exists_ne (1 : A)
    intro bot
    have mem : e.symm (a,1) ∈ q.ker := by
      change (e (e.symm (a,1))).2 = 1
      rw [e.apply_symm_apply]
    rw [bot,mem_bot] at mem
    exact ha (congrArg Prod.fst (e.symm.injective (mem.trans e.symm.map_one.symm)))
  have meet : p.ker ⊓ q.ker = ⊥ := by
    apply bot_unique
    intro x hx
    exact mem_bot.mpr (e.injective ((show e x = 1 from Prod.ext hx.1 hx.2).trans e.map_one.symm))
  by_cases hn : 2 ≤ n
  · rcases exercise14SymmetricNormalsComparable n hn p.ker q.ker with l|l
    · exact hp ((inf_eq_left.mpr l).symm.trans meet)
    · exact hq ((inf_eq_right.mpr l).symm.trans meet)
  · have : n = 1 := by omega
    subst n
    exact hp (Subsingleton.elim _ _)

abbrev S (n : ℕ) := Perm (Fin n)
abbrev P (n : ℕ) := MulAction.stabilizer (S (n+1)) (Fin.last n)

def UniqueAt (n : ℕ) (V : Subgroup (S (n+1))) : Prop :=
  V.Normal ∧ V.IsComplement' (P n) ∧ Nat.card V = n+1 ∧
    ∀ K : Subgroup (S (n+1)), K.Normal → K.IsComplement' (P n) → K = V

lemma checkOrder {n : ℕ} (V : Subgroup (S (n+1))) [V.Normal]
    (comp : V.IsComplement' (P n))
    (unique : ∀ K : Subgroup (S (n+1)), K.Normal → Nat.card K = n+1 → K = V) :
    UniqueAt n V := by
  have size (K : Subgroup (S (n+1))) (c : K.IsComplement' (P n)) :=
    familyPointComplementCardByOrders (Fin.last n) K
      ((internalFactorisesIffFullProduct _ _).mpr c.mul_eq) (disjoint_iff.mp c.disjoint)
  exact ⟨inferInstance,comp,size V comp,fun K h c => unique K h (size K c)⟩

theorem small : UniqueAt 0 ⊥ ∧ UniqueAt 1 ⊤ ∧ UniqueAt 2 (alternatingGroup (Fin 3)) ∧
    UniqueAt 3 InternalSemiS4Klein := by
  let : Subsingleton (Subgroup (S (0+1))) := inferInstanceAs (Subsingleton (Subgroup (Perm (Fin 1))))
  refine ⟨checkOrder _ ?_ ?_,checkOrder _ ?_ ?_,checkOrder _ ?_ ?_,
    @checkOrder 3 InternalSemiS4Klein internalSemiS4KleinNormal internalSemiS4KleinComplement familyS4PointComplementOnlyKlein⟩
  · apply isComplement'_of_card_mul_and_disjoint _ disjoint_bot_left
    have : P 0 = ⊤ := Subsingleton.elim _ _
    simp [this]
  · intros
    exact Subsingleton.elim _ _
  · have e : P 1 = ⊥ := by
      apply bot_unique
      intro g hg
      exact mem_bot.mpr ((by decide : ∀ g : Perm (Fin 2), g 1 = 1 → g = 1) g hg)
    rw [e]
    exact isComplement'_of_card_mul_and_disjoint (by simp) disjoint_bot_right
  · intro K _ c
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [card_top,Nat.card_perm,Nat.card_fin,c]; decide)
  · let t := swap (0 : Fin 3) 1
    have e : P 2 = zpowers t := by
      refine le_antisymm ?_ (zpowers_le.mpr (show t 2 = 2 by decide))
      intro g hg
      have h : g = 1 ∨ g = t :=
        (by decide : ∀ p : Perm (Fin 3), p 2 = 2 → p = 1 ∨ p = swap 0 1) g hg
      rcases h with rfl|rfl
      · exact one_mem _
      · exact mem_zpowers _
    rw [e]
    exact (split (n := 3) (by decide)).1.2 t (by decide) (by decide)
  · exact fun K _ c => familyS3PointComplementOnlyEven K c
end Arche.Lessons.Astra.ProductsSemidirectFamilies1.Symmetric
