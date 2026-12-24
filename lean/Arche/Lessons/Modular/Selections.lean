import Mathlib
import Arche.Lessons.Modular.SelectionsPrime

namespace Arche.Lessons.Modular.Selections
open Finset SelectionsPrime
open scoped Classical

def Good (m : ℕ) := ∀ a : Pos m → ℤ,
  ∃ I : Finset (Pos m), I.card = m ∧ (m : ℤ) ∣ ∑ i ∈ I, a i

variable {m k : ℕ}

lemma chooseFrom (hm : Good m) {α : Type} (s : Finset α) (hs : 2*m-1 ≤ s.card)
    (a : α → ℤ) : ∃ I ⊆ s, I.card = m ∧ (m : ℤ) ∣ ∑ i ∈ I, a i := by
  obtain ⟨t,ht,he⟩ := exists_subset_card_eq hs
  let e := (Finset.equivFinOfCardEq he).symm
  let u (i : Pos m) : α := (e i).val
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  obtain ⟨I,hI,hd⟩ := hm (a ∘ u)
  refine ⟨I.image u, ?_, (card_image_of_injective _ hu).trans hI, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ht (e i).property
  · rw [sum_image hu.injOn]; exact hd

lemma blocks (hm : Good m) (hm0 : 0 < m) (hk0 : 0 < k)
    (a : Pos (k*m) → ℤ) (j : ℕ) (hj : j ≤ 2*k-1) :
    ∃ B : Finset (Finset (Pos (k*m))), B.card = j ∧
      (B : Set (Finset (Pos (k*m)))).PairwiseDisjoint id ∧
      ∀ I ∈ B, I.card = m ∧ (m : ℤ) ∣ ∑ i ∈ I, a i := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨B,hB,hdis,hgood⟩ := ih (by omega)
    have used : (B.biUnion id).card = j*m := by
      rw [card_biUnion hdis]
      simp only [id_eq]
      rw [sum_congr rfl (fun I hi => (hgood I hi).1)]
      simp [hB]
    have left : 2*m-1 ≤ (univ \ B.biUnion id).card := by
      rw [card_sdiff_of_subset (subset_univ _), used, card_univ, Fintype.card_fin]
      have h := Nat.mul_le_mul_right m (show j+2 ≤ 2*k by omega)
      rw [add_mul, mul_assoc] at h
      omega
    obtain ⟨I,hI,hc,hd⟩ := chooseFrom hm _ left a
    have sep : Disjoint I (B.biUnion id) := Disjoint.mono_left hI sdiff_disjoint
    have fresh : I ∉ B := by
      intro hi
      obtain ⟨x,hx⟩ := card_pos.mp (hc.symm ▸ hm0 : 0 < I.card)
      exact disjoint_left.mp sep hx (mem_biUnion.mpr ⟨I,hi,hx⟩)
    refine ⟨insert I B, by rw [card_insert_of_notMem fresh, hB], ?_, ?_⟩
    · rw [coe_insert]
      exact hdis.insert fun J hJ _ => (disjoint_biUnion_right _ _ _).mp sep J hJ
    · intro J hJ
      rcases mem_insert.mp hJ with rfl|hJ
      · exact ⟨hc,hd⟩
      · exact hgood J hJ

lemma multiply (hk : Good k) (hm : Good m) (hk0 : 0 < k) (hm0 : 0 < m) :
    Good (k*m) := by
  intro a
  obtain ⟨B,hB,hdis,hgood⟩ := blocks hm hm0 hk0 a (2*k-1) le_rfl
  let s (I : Finset (Pos (k*m))) := (∑ i ∈ I, a i) / (m : ℤ)
  obtain ⟨T,ht,hc,hs⟩ := chooseFrom hk B hB.ge s
  have dis : (T : Set (Finset (Pos (k*m)))).PairwiseDisjoint id :=
    fun _ hi _ hj hne => hdis (ht hi) (ht hj) hne
  refine ⟨T.biUnion id, ?_, ?_⟩
  · rw [card_biUnion dis]
    simp only [id_eq]
    rw [sum_congr rfl (fun I hi => (hgood I (ht hi)).1)]
    simp [hc]
  · have eq (I) (hi : I ∈ T) : ∑ i ∈ id I, a i = m * s I :=
      (Int.mul_ediv_cancel' (hgood I (ht hi)).2).symm
    rw [sum_biUnion dis, sum_congr rfl eq, ← mul_sum, Nat.cast_mul, mul_comm (k : ℤ)]
    exact mul_dvd_mul_left _ hs

/-- nt.modular.egz.proof -/
theorem egz (n : ℕ) (hn : 0 < n) (a : Pos n → ℤ) :
    ∃ I : Finset (Pos n), I.card = n ∧ (n : ℤ) ∣ ∑ i ∈ I, a i := by
  have all : ∀ l, 0 < l → Good l := by
    apply induction_on_primes
    · omega
    · exact fun _ a => ⟨univ, by simp [Pos], by simp⟩
    · intro p m hp ih h
      let _ : Fact p.Prime := ⟨hp⟩
      have hm := Nat.pos_of_mul_pos_left h
      exact multiply equations (ih hm) hp.pos hm
  exact all n hn a

/-- nt.modular.false-egz-shorter-list.witness -/
theorem shortList (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Bool × Fin (n-1)) = 2*n-2 ∧
    (∀ I : Finset (Bool × Fin (n-1)), I.card = n →
      ¬ (n : ℤ) ∣ ∑ i ∈ I, if i.1 = true then (1 : ℤ) else 0) ∧
    ∀ b : Bool, ∃ J : Finset (Option (Bool × Fin (n-1))), J.card = n ∧
      ∀ j ∈ J, Option.elim j b Prod.fst = b := by
  refine ⟨by simp; omega, ?_, ?_⟩
  case refine_2 =>
    intro b
    let e (i : Fin (n-1)) := some (b,i)
    have he : Function.Injective e := by intro i j h; simpa [e] using h
    refine ⟨insert none (univ.image e), ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [e]), card_image_of_injective _ he, card_univ,
        Fintype.card_fin]; omega
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rfl
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      rfl
  intro I hI
  have limit (S : Finset (Bool × Fin (n-1))) (b : Bool) (hb : ∀ i ∈ S, i.1 = b) :
      S.card ≤ n-1 := by
    have hi : Set.InjOn Prod.snd (S : Set _) :=
      fun x hx y hy he => Prod.ext ((hb x hx).trans (hb y hy).symm) he
    rw [← card_image_of_injOn hi]
    simpa using card_le_univ (S.image Prod.snd)
  let P (i : Bool × Fin (n-1)) := i.1 = true
  have ones := limit (I.filter P) true (fun i hi => (mem_filter.mp hi).2)
  have zeros := limit (I.filter fun i => ¬ P i) false (by
    intro i hi; simpa [P] using (mem_filter.mp hi).2)
  have total := card_filter_add_card_filter_not (s := I) P
  have pos : 0 < (I.filter P).card := by omega
  rw [← sum_filter, sum_const, nsmul_one]
  intro hd
  have h : n ∣ (I.filter P).card := by exact_mod_cast hd
  have := Nat.le_of_dvd pos h
  omega

end Arche.Lessons.Modular.Selections
