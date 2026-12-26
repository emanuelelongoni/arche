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
    | succ k ih => exact step hn (ih fun i hi => steps i (by omega)) (steps k le_rfl)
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
  let s (i : ℕ) := (derivedSeries H i).map H.subtype
  have h0 : Keeps (s 0) := by simpa [s,derivedSeries_zero] using h
  have steps (i : ℕ) (_ : i < k) : ⁅s i,s i⁆ ≤ s (i+1) := by
    simp only [s,derivedSeries_succ,Subgroup.map_commutator,le_refl]
  exact (chain hn s k h0 steps).2 (by rw [s,hk,map_bot])

theorem threeCycles (hn : 5 ≤ n) :
    (∀ H : Subgroup (S n), Keeps H → ¬ Group.IsSolvable H) ∧
    ¬ Group.IsSolvable (S n) ∧ ¬ Group.IsSolvable (A n) := by
  refine ⟨obstruction hn,?_,obstruction hn _ (fun x hx => hx.mem_alternatingGroup)⟩
  rintro ⟨k,hk⟩
  exact (chain hn (derivedSeries (S n)) k (fun x _ => mem_top _)
    (fun i _ => (derivedSeries_succ _ _).symm.le)).2 hk

theorem simple (hn : 5 ≤ n) :
    ¬ Group.IsSolvable (S n) ∧ ¬ Group.IsSolvable (A n) := by
  have h : IsSimpleGroup (A n) := alternatingGroup.isSimpleGroup (by simpa using hn)
  have noncomm : ¬ IsMulCommutative (A n) := by
    intro ab
    have := alternatingGroup.isMulCommutative_iff_card_le_three.mp ab
    rw [Nat.card_fin] at this
    omega
  have bad : ¬ Group.IsSolvable (A n) := by
    intro hs
    have := ((Arche.Lessons.Solvable.SimpleSolvable.simple_solvable_by_series _ h).mp hs).1
    exact noncomm IsCyclic.isMulCommutative
  exact ⟨fun hS => bad inferInstance,bad⟩

#check derivedSeries_antitone
#check alternatingGroup.eq_bot_of_card_le_two
#check Subgroup.card_top
#check Subgroup.map_bot
#check Subgroup.card_map_of_injective
end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric
