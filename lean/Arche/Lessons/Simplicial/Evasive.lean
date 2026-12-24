import Mathlib
import Arche.Lessons.Simplicial.Chains

import Arche.Lessons.Simplicial.Collapse
import Arche.Lessons.Simplicial.Euler
noncomputable section
namespace Arche.Lessons.Simplicial.Evasive
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} [Finite V] [LinearOrder V] {R : Type} [CommRing R]
open Arche.Lessons.Simplicial.Boundary

open Arche.Lessons.Simplicial.Collapse
variable {K L : Complex V} {s : Finset V} {v a w : V}

def del (K : Complex V) (v : V) : Complex V where
  faces := {t | t ∈ K.faces ∧ v ∉ t}
  empty := ⟨K.empty,Finset.notMem_empty _⟩
  down := fun h u => ⟨K.down h.1 u,fun g => h.2 (u g)⟩

def link (K : Complex V) (v : V) (hv : {v} ∈ K.faces) : Complex V where
  faces := {t | v ∉ t ∧ insert v t ∈ K.faces}
  empty := ⟨Finset.notMem_empty _,hv⟩
  down := fun h u => ⟨fun g => h.1 (u g),K.down h.2 (Finset.insert_subset_insert v u)⟩

inductive Nonevasive : Complex V → Prop
  | point (v : V) : Nonevasive (simplex {v})
  | split {K : Complex V} (v : V) (hv : {v} ∈ K.faces) :
      Nonevasive (del K v) → Nonevasive (link K v hv) → Nonevasive K

omit [LinearOrder V] in
lemma equal {A D : Complex V} (h : ∀ t, t ∈ A.faces ↔ t ∈ D.faces) : A = D := by
  cases A; cases D
  congr
  exact Set.ext h

lemma liftPair (hv : {v} ∈ K.faces) (g : Free (link K v hv) s a) :
    Free K (insert v s) a := by
  have large := g.large
  have ne : v ≠ a := fun e => large.1 (by simp [e])
  refine ⟨Finset.insert_nonempty _ _,by simp [Ne.symm ne,g.out],?_,?_⟩
  · rw [Finset.insert_comm]; exact large.2
  · intro t ht sub
    obtain ⟨hvt,hs⟩ := Finset.insert_subset_iff.mp sub
    have mem : t.erase v ∈ (link K v hv).faces :=
      ⟨Finset.notMem_erase _ _,by rwa [Finset.insert_erase hvt]⟩
    have vs : v ∉ s := fun h => large.1 (Finset.mem_insert_of_mem h)
    have hst : s ⊆ t.erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => vs (e ▸ hx),hs hx⟩
    rcases g.only _ mem hst with e|e
    · left; rw [← e,Finset.insert_erase hvt]
    · right; rw [Finset.insert_comm,← e,Finset.insert_erase hvt]

lemma lastPair (hv : {v} ∈ K.faces) (e : link K v hv = simplex {w}) :
    Step K (del K v) := by
  have hw : ({w} : Finset V) ∈ (link K v hv).faces := by rw [e]; exact Finset.Subset.refl _
  have ne : v ≠ w := fun h => hw.1 (by simp [h])
  have g : Free K {v} w := by
    refine ⟨Finset.singleton_nonempty _,by simp [ne.symm],?_,?_⟩
    · rw [Finset.pair_comm]; exact hw.2
    · intro t ht u
      have hvt := Finset.singleton_subset_iff.mp u
      have mem : t.erase v ∈ (link K v hv).faces :=
        ⟨Finset.notMem_erase _ _,by rwa [Finset.insert_erase hvt]⟩
      rw [e] at mem
      have sub : t.erase v ⊆ {w} := mem
      by_cases h : w ∈ t.erase v
      · right
        have eq := Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr h)
        rw [Finset.pair_comm,← eq,Finset.insert_erase hvt]
      · left
        have eq : t.erase v = ∅ := by
          ext x
          simp only [Finset.notMem_empty,iff_false]
          exact fun hx => h ((Finset.mem_singleton.mp (sub hx)) ▸ hx)
        simpa [eq] using (Finset.insert_erase hvt).symm
  exact ⟨_,_,g,equal fun t => by
    change (_ ∧ v ∉ t) ↔ (_ ∧ ¬ ({v} : Finset V) ⊆ t)
    rw [Finset.singleton_subset_iff]⟩

lemma liftSteps (p : Steps L (simplex {w})) (hv : {v} ∈ K.faces)
    (e : link K v hv = L) : Steps K (del K v) := by
  induction p using Relation.ReflTransGen.head_induction_on generalizing K with
  | refl => exact Relation.ReflTransGen.single (lastPair hv e)
  | head step _ ih =>
    obtain ⟨s,a,g,rfl⟩ := step
    subst_vars
    let h := liftPair hv g
    have vs : v ∉ s := fun z => g.large.1 (Finset.mem_insert_of_mem z)
    have hv' : {v} ∈ (remove h).faces := by
      refine ⟨hv,fun sub => ?_⟩
      obtain ⟨x,hx⟩ := g.ne
      exact vs (Finset.mem_singleton.mp (sub (Finset.mem_insert_of_mem hx)) ▸ hx)
    have lk : link (remove h) v hv' = remove g := by
      apply equal
      intro t
      change (v ∉ t ∧ insert v t ∈ K.faces ∧ ¬ insert v s ⊆ insert v t) ↔
        (v ∉ t ∧ insert v t ∈ K.faces) ∧ ¬ s ⊆ t
      have sub : insert v s ⊆ insert v t ↔ s ⊆ t :=
        ⟨fun u x hx => (Finset.mem_insert.mp (u (Finset.mem_insert_of_mem hx))).resolve_left
          (fun eq => vs (eq ▸ hx)),Finset.insert_subset_insert v⟩
      rw [sub,and_assoc]
    have de : del (remove h) v = del K v := by
      apply equal
      intro t
      exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z =>
        ⟨⟨z.1,fun u => z.2 (u (Finset.mem_insert_self _ _))⟩,z.2⟩⟩
    have rest := ih hv' lk
    rw [de] at rest
    exact .head ⟨_,_,h,rfl⟩ rest

/-- top.simplicial.evasive.proof, induction on the recursive choices. -/
theorem collapsible (h : Nonevasive K) : Collapsible K := by
  induction h with
  | point v => exact ⟨v,.refl⟩
  | split v hv _ _ hd hl =>
    obtain ⟨w,hw⟩ := hl
    obtain ⟨u,hu⟩ := hd
    exact ⟨u,(liftSteps hw hv rfl).trans hu⟩

open Arche.Lessons.Simplicial.Euler Module

lemma transport (p : Steps K L) (n : ℕ) :
    finrank ℚ (H ℚ K false n) = finrank ℚ (H ℚ L false n) := by
  induction p with
  | refl => rfl
  | tail _ g ih =>
    obtain ⟨s,a,h,rfl⟩ := g
    exact ih.trans (LinearEquiv.ofBijective _ (isomorphism h ℚ false n)).finrank_eq.symm

/-- top.simplicial.evasive.proof, acyclicity and Euler characteristic. -/
theorem consequences (h : Nonevasive K) (R : Type) [CommRing R] :
    (∀ k, Subsingleton (H R K true k)) ∧
    alt (Nat.card V) (fun n => (Nat.card (Face K (n+1)) : ℤ)) = 1 := by
  have hc := collapsible h
  refine ⟨acyclic R hc,?_⟩
  obtain ⟨w,p⟩ := hc
  have hw : Cone.Apex (simplex {w}) w :=
    fun _ ht => Finset.insert_subset (Finset.mem_singleton_self _) ht
  rw [dimensions ℚ K]
  unfold alt
  dsimp only
  rw [Finset.sum_eq_single 0]
  · rw [transport p,← (Cone.ordinary ℚ hw).finrank_eq]
    simp
  · intro n _ hn
    cases n with
    | zero => contradiction
    | succ i =>
      have := (Cone.contraction ℚ hw i).2
      rw [transport p,finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero]
  · intro hn
    have : Nonempty V := ⟨w⟩
    exact False.elim (hn (Finset.mem_range.mpr Nat.card_pos))

end Arche.Lessons.Simplicial.Evasive

namespace Arche.Lessons.Simplicial.Evasive
open Arche.Lessons.Simplicial.Chains
open Arche.Lessons.Simplicial.Collapse Arche.Lessons.Simplicial.Euler
/-- top.simplicial.evasive.proof. All three conclusions for a nonevasive complex. -/
theorem certificate {V : Type} [Finite V] [LinearOrder V] (R : Type) [CommRing R]
    {K : Complex V} (h : Nonevasive K) :
    Collapsible K ∧ (∀ k, Subsingleton (H R K true k)) ∧
      alt (Nat.card V) (fun n => (Nat.card (Face K (n+1)) : ℤ)) = 1 :=
  ⟨collapsible h,consequences h R⟩
end Arche.Lessons.Simplicial.Evasive
