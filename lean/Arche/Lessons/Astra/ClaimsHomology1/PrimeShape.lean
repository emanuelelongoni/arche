import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsHomology1.PrimeShape

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius symmDiff

def faces (n : ℕ) : Finset (Finset ℕ) :=
  ((Icc 2 n).filter Squarefree).image Nat.primeFactors

lemma membership (n : ℕ) (s : Finset ℕ) :
    s ∈ faces n ↔ s.Nonempty ∧ (∀ p ∈ s, Nat.Prime p) ∧ (∏ p ∈ s, p) ≤ n := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,sq⟩ := mem_filter.mp hm
    rw [mem_Icc] at hm
    refine ⟨?_, fun _ hp => Nat.prime_of_mem_primeFactors hp,
      (Nat.prod_primeFactors_of_squarefree sq).trans_le hm.2⟩
    by_contra! h
    have := Nat.prod_primeFactors_of_squarefree sq
    rw [h,prod_empty] at this
    omega
  · rintro ⟨hne,hp,hn⟩
    let m := ∏ p ∈ s, p
    have he : m.primeFactors = s := Nat.primeFactors_prod hp
    have sq := Nat.squarefree_prod_primeFactors m
    rw [he] at sq
    refine mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hn⟩,sq⟩,he⟩
    obtain ⟨p,h⟩ := hne
    rw [← he] at h
    have := Nat.mem_primeFactors.mp h
    exact this.1.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2.2) this.2.1)

theorem alternating (n : ℕ) (hn : 1 ≤ n) :
    (∑ s ∈ faces n, -((-1:ℤ)^s.card)) = 1 - ∑ m ∈ Icc 1 n, μ m := by
  have inj : Set.InjOn Nat.primeFactors (↑((Icc 2 n).filter Squarefree) : Set ℕ) := by
    intro a ha b hb e
    simpa [Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2] using
      congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) e
  have first : Icc 1 n = insert 1 (Icc 2 n) := by ext; simp; omega
  rw [faces, sum_image inj, sum_neg_distrib, first, sum_insert (by simp), moebius_apply_one,
    show ∀ x : ℤ, 1 - (1+x) = -x by intro x; omega]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  split
  · next h =>
    rw [moebius_apply_of_squarefree h, cardFactors_apply, Nat.primeFactors,
      List.toFinset_card_of_nodup h.nodup_primeFactorsList]
  · next h => exact (moebius_eq_zero_of_not_squarefree h).symm

def V : Finset ℕ := {2,3,5,7,11,13,17,19,23,29}
def E : Finset (Finset ℕ) := {{2,3},{2,5},{2,7},{2,11},{2,13},{3,5},{3,7}}
def T : Finset (Finset ℕ) := {{2,3,5}}

set_option maxHeartbeats 1000000 in
lemma enumeration : faces 30 = V.image (fun p => {p}) ∪ E ∪ T := by
  decide +kernel

/-- Representatives of the components. Each small prime is 2 or adjacent to it. -/
def label (p : ℕ) := if p ≤ 13 then 2 else p

def connected (x y : ℕ) := Relation.ReflTransGen (fun a b : ℕ => ({a,b} : Finset ℕ) ∈ E) x y

lemma components (x y : ℕ) (hx : x ∈ V) (hy : y ∈ V) :
    connected x y ↔ label x = label y := by
  have invariant (a b : ℕ) (h : ({a,b} : Finset ℕ) ∈ E) : label a = label b := by
    have le : ∀ e ∈ E, ∀ v ∈ e, v ≤ 13 := by decide
    simp [label, le _ h a (by simp), le _ h b (by simp)]
  have step : ∀ p ∈ V, p = label p ∨ ({p,label p} : Finset ℕ) ∈ E := by decide
  constructor
  · intro h
    clear hx hy
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (invariant _ _ e)
  · intro h
    have left : connected x (label x) := by
      rcases step x hx with e|e
      · rw [← e]; exact .refl
      · exact .single e
    have right : connected (label y) y := by
      rcases step y hy with e|e
      · rw [← e]; exact .refl
      · exact .single (by simpa only [Finset.pair_comm (label y) y] using e)
    rw [h] at left
    exact Relation.ReflTransGen.trans left right

/-- At every corner a round has even degree. -/
def rounds := E.powerset.filter fun r => ∀ p ∈ V, (r.filter (p ∈ ·)).card % 2 = 0

/-- An edge is on the rim if it occurs an odd number of times in the patch. -/
def rim (patch : Finset (Finset ℕ)) :=
  E.filter fun e => (patch.filter (e ⊆ ·)).card % 2 = 1

def rims := T.powerset.image rim
def skins := T.powerset.filter fun p => rim p = ∅

/-- The homologous rounds form the class of r. Count distinct classes
by taking the image of the class map. -/
def classes := rounds.image fun r => rounds.filter fun s => r ∆ s ∈ rims

def loop (p : ℕ) : Finset (Finset ℕ) := {{2,3},{2,p},{3,p}}

set_option maxHeartbeats 2000000 in
lemma cycles : rounds = {∅, loop 5, loop 7, loop 5 ∆ loop 7} := by
  decide +kernel

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → (∑ s ∈ faces n, -((-1:ℤ)^s.card)) = 1 - ∑ m ∈ Icc 1 n, μ m) ∧
    (∀ n s, s ∈ faces n ↔ s.Nonempty ∧ (∀ p ∈ s, Nat.Prime p) ∧ (∏ p ∈ s, p) ≤ n) ∧
    faces 30 = V.image (fun p => {p}) ∪ E ∪ T ∧
    V.card = 10 ∧ E.card = 7 ∧ T.card = 1 ∧
    (∀ x ∈ V, ∀ y ∈ V, connected x y ↔ label x = label y) ∧
    (V.image label).card = 5 ∧
    rounds = {∅, loop 5, loop 7, loop 5 ∆ loop 7} ∧
    rims = {∅, loop 5} ∧ classes.card = 2^1 ∧ skins.card = 2^0 := by
  refine ⟨alternating, membership, enumeration, by decide, by decide, by decide,
    fun x hx y hy => components x y hx hy, by decide, cycles, by decide, ?_, by decide⟩
  unfold classes
  rw [cycles]
  decide

end Arche.Lessons.Astra.ClaimsHomology1.PrimeShape
