import Mathlib

namespace Arche.Lessons.Astra.PermutationsConjugacy1.Cycle
open Equiv Equiv.Perm Subgroup
open scoped Nat
variable {n : ℕ}

def answer (f : Perm (Fin n)) (k : ℕ) :=
  centralizer {f} = zpowers f ∧ Nat.card (centralizer {f}) = k

/-- Singletons are allowed as cycles in the reading. Mathlib's IsCycle
requires that something move, so the singleton case is explicit. -/
def long_cycles : Prop :=
  (∀ (n : ℕ), 1 ≤ n → ∀ f : Perm (Fin n),
    (n = 1 ∨ (f.IsCycle ∧ f.supportFinset.card = n)) → answer f n) ∧
  (∀ (n : ℕ), 3 ≤ n → ∀ f : Perm (Fin n),
    f.IsCycle → f.supportFinset.card = n-1 → answer f (n-1)) ∧
  (centralizer {(1 : Perm (Fin 2))} = ⊤ ∧
    Nat.card (centralizer {(1 : Perm (Fin 2))}) = 2 ∧
    Nat.card (zpowers (1 : Perm (Fin 2))) = 1)

lemma powers (f : Perm (Fin n)) : zpowers f ≤ centralizer {f} :=
  zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (Commute.refl _))

lemma cases_of_long (proof : ∀ {n : ℕ} (f : Perm (Fin n)), f.IsCycle →
    n - f.supportFinset.card ≤ 1 → answer f f.supportFinset.card) : long_cycles := by
  refine ⟨?_,?_,?_⟩
  · intro n hn f h
    rcases h with rfl|⟨hc,hs⟩
    · have eq : centralizer {f} = zpowers f := by
        ext g
        rw [show g = 1 by ext i : 1; exact Subsingleton.elim _ _]
        exact iff_of_true (one_mem _) (one_mem _)
      refine ⟨eq,?_⟩
      rw [eq,Nat.card_zpowers,show f = 1 by ext i : 1; exact Subsingleton.elim _ _,orderOf_one]
    · simpa [hs] using proof f hc (by omega)
  · intro n hn f hc hs
    simpa [hs] using proof f hc (by omega)
  · have eq : centralizer {(1 : Perm (Fin 2))} = ⊤ := by
      ext g; simp [mem_centralizer_singleton_iff]
    refine ⟨eq,?_,by rw [Nat.card_zpowers,orderOf_one]⟩
    rw [eq,Subgroup.card_top,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    rfl

theorem follow_one_point : long_cycles := by
  apply cases_of_long
  intro n f hc h
  have few : (f.supportFinsetᶜ).card ≤ 1 := by simpa [Finset.card_compl] using h
  have eq : centralizer {f} = zpowers f := by
    refine le_antisymm ?_ (powers f)
    intro g hg
    have com := mem_centralizer_singleton_iff.mp hg
    have move (x) : g (f x) = f (g x) := DFunLike.congr_fun com.eq x
    obtain ⟨x,hx,_⟩ := id hc
    have hfx : f (g x) ≠ g x := by rw [← move]; exact g.injective.ne hx
    obtain ⟨j,hj⟩ := hc.exists_pow_eq hx hfx
    refine mem_zpowers_iff.mpr ⟨j,?_⟩
    rw [zpow_natCast]
    ext y : 1
    by_cases fy : f y = y
    · have fixed : f (g y) = g y := by rw [← move,fy]
      rw [pow_apply_eq_self_of_apply_eq_self fy]
      exact Finset.card_le_one.mp few y (by simp [fy]) (g y) (by simp [fixed])
    · obtain ⟨t,ht⟩ := hc.exists_pow_eq hx fy
      rw [← ht]
      calc
        (f^j) ((f^t) x) = (f^t) ((f^j) x) :=
          DFunLike.congr_fun (((Commute.refl f).pow_left j).pow_right t).eq x
        _ = (f^t) (g x) := by rw [hj]
        _ = g ((f^t) x) := DFunLike.congr_fun (com.pow_right t).eq.symm x
  exact ⟨eq,by rw [eq,Nat.card_zpowers,hc.orderOf]⟩

theorem count_conjugates : long_cycles := by
  apply cases_of_long
  intro n f hc h
  let k := f.supportFinset.card
  have lo : 2 ≤ k := hc.two_le_card_supportFinset
  have hi : k ≤ n := by simpa [k] using Finset.card_le_univ f.supportFinset
  have classEq : conjugatesOf f =
      (↑(Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = {k}) : Set _) := by
    ext g
    change IsConj f g ↔ _
    rw [isConj_iff_cycleType_eq,hc.cycleType]
    simp [k,eq_comm]
  have count : (conjugatesOf f).ncard * k = n ! := by
    rw [classEq,Set.ncard_coe_finset]
    have fac : (n-k)! = 1 := by
      rcases (show n-k = 0 ∨ n-k = 1 by unfold k; omega) with e|e <;> simp [e]
    simpa [fac,hi,lo] using card_of_cycleType_mul_eq (Fin n) {k}
  have lag := (centralizer {f}).index_mul_card
  rw [index_centralizer_eq_ncard,Nat.card_eq_fintype_card (α := Perm (Fin n)),
    Fintype.card_perm,Fintype.card_fin] at lag
  have size : Nat.card (centralizer {f}) = k :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (fun e => by
      rw [e,zero_mul] at count
      exact Nat.factorial_ne_zero _ count.symm)) (lag.trans count.symm)
  exact ⟨(Subgroup.eq_of_le_of_card_ge (powers f) (by rw [size,Nat.card_zpowers,hc.orderOf])).symm,
    size⟩

end Arche.Lessons.Astra.PermutationsConjugacy1.Cycle
