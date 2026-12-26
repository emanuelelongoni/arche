import Mathlib
import Arche.Lessons.Solvable.SimpleSolvable

namespace Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

abbrev S (n : ℕ) := Perm (Fin n)
abbrev A (n : ℕ) := alternatingGroup (Fin n)

variable {n : ℕ}

def tri (a b c : Fin n) : S n := swap a b * swap b c

lemma triple {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (tri a b c).IsThreeCycle := by
  rw [tri,swap_comm a]
  exact isThreeCycle_swap_mul_swap_same ab.symm bc ac

lemma decompose {x : S n} (h : x.IsThreeCycle) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x = tri a b c := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < x.supportFinset.card by rw [card_supportFinset_eq_three_iff.mpr h]; decide)
  have e := h.nodup_iff_mem_supportFinset.mpr ha
  simp only [List.nodup_cons,List.mem_cons] at e
  exact ⟨a,x a,x (x a),by grind,by grind,by grind,h.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha⟩

lemma throughSwaps (n : ℕ) : _root_.commutator (S n) = A n := by
  apply le_antisymm alternatingGroup.commutator_perm_le
  rw [← closure_three_cycles_eq_alternating,closure_le]
  intro x hx
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := decompose hx
  have e : tri a b c = ⁅swap b c,swap a b⁆ := by
    ext y
    simp only [tri,commutatorElement_def,mul_apply,swap_inv,swap_apply_def]
    grind
  rw [e]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma asCommutator (hn : 5 ≤ n) {x : S n} (hx : x.IsThreeCycle) :
    ∃ a b : S n, a.IsThreeCycle ∧ b.IsThreeCycle ∧ x = ⁅a,b⁆ := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := decompose hx
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Finset (Fin n)).card < Finset.univ.card by simp [ab,ac,bc]; omega)
  simp at hd
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({d,a,b,c} : Finset (Fin n)).card < Finset.univ.card by simp [ab,ac,bc,hd]; omega)
  simp at he
  refine ⟨tri a b d,tri a c e,triple ab (by grind) (by grind),triple ac (by grind) (by grind),?_⟩
  ext y
  simp only [tri,commutatorElement_def,mul_inv_rev,swap_inv,mul_apply,swap_apply_def]
  grind

lemma witness (hn : 5 ≤ n) : ∃ x : S n, x.IsThreeCycle ∧ x ≠ 1 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have t := triple (show a ≠ b by simp [a,b]) (show a ≠ c by simp [a,c]) (show b ≠ c by simp [b,c])
  exact ⟨_,t,t.ne_one⟩

def Keeps (H : Subgroup (S n)) := ∀ x : S n, x.IsThreeCycle → x ∈ H

lemma step (hn : 5 ≤ n) {H K : Subgroup (S n)} (h : Keeps H)
    (le : ⁅H,H⁆ ≤ K) : Keeps K := by
  intro x hx
  obtain ⟨a,b,ha,hb,rfl⟩ := asCommutator hn hx
  exact le (commutator_mem_commutator (h _ ha) (h _ hb))

lemma chain (hn : 5 ≤ n) (s : ℕ → Subgroup (S n)) (k : ℕ) (h : Keeps (s 0))
    (steps : ∀ i < k, ⁅s i,s i⁆ ≤ s (i+1)) : Keeps (s k) ∧ s k ≠ ⊥ := by
  have keep : Keeps (s k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact step hn (ih fun i hi => steps i (by omega)) (steps k (Nat.lt_succ_self k))
  refine ⟨keep,fun e => ?_⟩
  obtain ⟨x,hx,ne⟩ := witness hn
  exact ne (mem_bot.mp (e ▸ keep x hx))

lemma survives (hn : 5 ≤ n) (s : ℕ → Subgroup (S n)) (k : ℕ) (h : Keeps (s 0))
    (steps : ∀ i < k, s (i+1) ≤ s i ∧ ∃ _ : ((s (i+1)).subgroupOf (s i)).Normal,
      IsMulCommutative (s i ⧸ (s (i+1)).subgroupOf (s i))) :
    Keeps (s k) ∧ s k ≠ ⊥ := by
  apply chain hn s k h
  intro i hi
  obtain ⟨_,normal,comm⟩ := steps i hi
  have le := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp comm
  rw [← map_subtype_commutator]
  rintro _ ⟨x,hx,rfl⟩
  exact le hx

lemma obstruction (hn : 5 ≤ n) (H : Subgroup (S n)) (h : Keeps H) :
    ¬ Group.IsSolvable H := by
  rintro ⟨k,hk⟩
  let s (i : ℕ) := (Subgroup.derivedSeries H i).map H.subtype
  have h0 : Keeps (s 0) := by simpa only [s,Subgroup.derivedSeries_zero,Subgroup.map_top,range_subtype] using h
  have steps (i : ℕ) (_ : i < k) : ⁅s i,s i⁆ ≤ s (i+1) := by
    simp only [s,Subgroup.derivedSeries_succ,Subgroup.map_commutator,le_refl]
  exact (chain hn s k h0 steps).2 (by simp only [s,hk,Subgroup.map_bot])

theorem threeCycles (hn : 5 ≤ n) :
    (type_of% (survives hn)) ∧
    (∀ H : Subgroup (S n), Keeps H → ¬ Group.IsSolvable H) ∧
    ¬ Group.IsSolvable (S n) ∧ ¬ Group.IsSolvable (A n) := by
  refine ⟨survives hn,obstruction hn,?_,obstruction hn _ (fun x hx => hx.mem_alternatingGroup)⟩
  rintro ⟨k,hk⟩
  exact (chain hn (Subgroup.derivedSeries (S n)) k (fun x _ => mem_top _)
    (fun i _ => (Subgroup.derivedSeries_succ _ _).symm.le)).2 hk

theorem simple (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (S n) ∧ ¬ Group.IsSolvable (A n) := by
  have h : IsSimpleGroup (A n) := alternatingGroup.isSimpleGroup (by simpa using hn)
  have noncomm : ¬ IsMulCommutative (A n) := by
    intro ab
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    let c : Fin n := ⟨2,by omega⟩
    let d : Fin n := ⟨3,by omega⟩
    let x : A n := ⟨tri a b c,(triple (by simp [a,b]) (by simp [a,c])
      (by simp [b,c])).mem_alternatingGroup⟩
    let y : A n := ⟨tri a b d,(triple (by simp [a,b]) (by simp [a,d])
      (by simp [b,d])).mem_alternatingGroup⟩
    have e := congrArg (fun z : A n => z.val a) (mul_comm x y)
    change (tri a b c * tri a b d) a = (tri a b d * tri a b c) a at e
    simp [tri,mul_apply,swap_apply_def,a,b,c,d] at e
  have bad : ¬ Group.IsSolvable (A n) := by
    intro hs
    have := ((Arche.Lessons.Solvable.SimpleSolvable.simple_solvable_by_series _ h).mp hs).1
    exact noncomm IsCyclic.isMulCommutative
  exact ⟨fun hS => bad inferInstance,bad⟩

lemma stalls (hn : 5 ≤ n) :
    (∀ i, Subgroup.derivedSeries (S n) (i+1) = A n) ∧
    (∀ i, Subgroup.derivedSeries (A n) i = ⊤) ∧
    ¬ Group.IsSolvable (S n) ∧ ¬ Group.IsSolvable (A n) := by
  have large : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have hs (i : ℕ) : Subgroup.derivedSeries (S n) (i+1) = A n := by
    induction i with
    | zero => exact alternatingGroup.commutator_perm_eq large
    | succ i ih =>
      rw [Subgroup.derivedSeries_succ,ih]
      exact commutator_alternatingGroup_eq_self large
  have ha := Arche.Lessons.Solvable.SimpleSolvable.derivedSeries_eq_top
    (commutator_alternatingGroup_eq_top large)
  have nt : Nontrivial (A n) := alternatingGroup.nontrivial_of_three_le_card (by omega)
  refine ⟨hs,ha,?_,?_⟩
  · rintro ⟨k,hk⟩
    have le := (Subgroup.derivedSeries_antitone (S n)) (Nat.le_succ k)
    rw [hs,hk] at le
    obtain ⟨x,hx,ne⟩ := witness hn
    exact ne (mem_bot.mp (le hx.mem_alternatingGroup))
  · rintro ⟨k,hk⟩
    exact top_ne_bot ((ha k).symm.trans hk)

def Length (n d : ℕ) :=
  IsLeast {k | Subgroup.derivedSeries (S n) k = ⊥} d

lemma next {k : ℕ} (h : Subgroup.derivedSeries (S n) (k+1) = ⊥)
    (ne : Subgroup.derivedSeries (S n) k ≠ ⊥) : Length n (k+1) := by
  refine ⟨h,fun j hj => ?_⟩
  by_contra! hle
  exact ne (le_bot_iff.mp (((Subgroup.derivedSeries_antitone (S n))
    (show j ≤ k by omega)).trans_eq hj))

lemma small (hn : n ≤ 4) : Length n (n-1) := by
  interval_cases n
  · exact ⟨Subsingleton.elim _ _,fun _ _ => Nat.zero_le _⟩
  · exact ⟨Subsingleton.elim _ _,fun _ _ => Nat.zero_le _⟩
  · refine next (k := 0) ?_ ?_
    · rw [Subgroup.derivedSeries_one,throughSwaps]
      exact alternatingGroup.eq_bot_of_card_le_two (by simp)
    · rw [Subgroup.derivedSeries_zero,ne_eq,← Subgroup.card_eq_one,Subgroup.card_top,Nat.card_perm,
        Nat.card_fin]
      decide
  · have one : Subgroup.derivedSeries (S 3) 1 = A 3 := throughSwaps 3
    refine next (k := 1) ?_ ?_
    · rw [Subgroup.derivedSeries_succ,one,← map_subtype_commutator,
        (commutator_eq_bot_iff _).mpr (alternatingGroup.isMulCommutative_of_card_le_three
          (by simp)),Subgroup.map_bot]
    · rw [one,ne_eq,← Subgroup.card_eq_one,nat_card_alternatingGroup,Nat.card_fin]
      decide
  · have four : Nat.card (Fin 4) = 4 := Nat.card_fin 4
    have two : Subgroup.derivedSeries (S 4) 2 =
        (alternatingGroup.kleinFour (Fin 4)).map (A 4).subtype := by
      rw [show (2 : ℕ) = 1+1 from rfl,Subgroup.derivedSeries_succ,Subgroup.derivedSeries_one,
        throughSwaps,← map_subtype_commutator,alternatingGroup.kleinFour_eq_commutator four]
    have := alternatingGroup.kleinFour_isKleinFour four
    refine next (k := 2) ?_ ?_
    · rw [Subgroup.derivedSeries_succ,two,← Subgroup.map_commutator,← map_subtype_commutator,
        (commutator_eq_bot_iff _).mpr IsKleinFour.isMulCommutative,Subgroup.map_bot,Subgroup.map_bot]
    · rw [two,ne_eq,← Subgroup.card_eq_one,Subgroup.card_map_of_injective (A 4).subtype_injective,
        alternatingGroup.kleinFour_card_of_card_eq_four four]
      decide

theorem derived :
    (∀ n, 5 ≤ n → ¬ Group.IsSolvable (S n) ∧ ¬ Group.IsSolvable (A n)) ∧
    ∀ n, n ≤ 4 → Length n (n-1) ∧ Group.IsSolvable (S n) ∧
      ∀ H : Subgroup (S n), Group.IsSolvable H := by
  refine ⟨fun _ h => (stalls h).2.2,fun n h => ?_⟩
  have hs : Group.IsSolvable (S n) := ⟨n-1,(small h).1⟩
  exact ⟨small h,hs,fun H => inferInstance⟩

end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric
