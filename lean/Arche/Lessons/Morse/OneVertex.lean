import Arche.Lessons.Morse.Paths
import Arche.Lessons.Simplicial.Cone

/-! The matching that adds and removes a fixed vertex (x.top.morse.one-vertex). -/
noncomputable section
namespace Arche.Lessons.Morse.OneVertex
open Relation Matching Finset Paths
open Arche.Lessons.Simplicial.Chains (Complex simplex)
open Arche.Lessons.Simplicial.Cone (shell)
open Arche.Lessons.Simplicial.Components (Parts Vertex edge)
open Arche.Lessons.Morse.OneSimplex (betti)
open Arche.Lessons.Morse.Inequalities (critical inequalities)

section
variable {V : Type} [Finite V] [DecidableEq V]

/-- Match `σ` with `σ ∪ {v}` whenever `v ∉ σ ≠ ∅` and `σ ∪ {v} ∈ K`. -/
def adding (K : Complex V) (v : V) : SimplexMatching K where
  pairs := {p | v ∉ p.1 ∧ p.1.Nonempty ∧ p.2 = insert v p.1 ∧ insert v p.1 ∈ K.faces}
  lower := fun _ h => ⟨K.down h.2.2.2 (subset_insert _ _),h.2.1⟩
  upper := fun p h => by rw [h.2.2.1]; exact ⟨h.2.2.2,insert_nonempty _ _⟩
  under := fun p h => by rw [h.2.2.1]; exact ⟨subset_insert _ _,card_insert_of_notMem h.1⟩
  disjoint := by
    rintro ⟨s,t⟩ ⟨a,_,e,_⟩ ⟨u,w⟩ ⟨b,_,g,_⟩ ne
    simp only at a b e g
    subst e g
    have h : s ≠ u := by rintro rfl; exact ne rfl
    refine ⟨h,?_,?_,fun e => h ?_⟩
    · rintro rfl; exact a (mem_insert_self _ _)
    · intro e; exact b (show v ∈ u from (show insert v s = u from e) ▸ mem_insert_self _ _)
    · rw [← erase_insert a,← erase_insert b]
      exact congrArg (·.erase v) e

variable (K : Complex V) (v : V)

/-- Step 1. The arrow after the arrow of a pair removes a vertex different from `v`, so the next
simplex contains `v`, and no arrow of a pair goes up from it. -/
lemma onlyOne {s t u : Finset V} (p : (s,t) ∈ (adding K v).pairs) (a : (adding K v).Arrow t u) :
    v ∈ u ∧ ∀ w, (u,w) ∉ (adding K v).pairs := by
  suffices h : v ∈ u from ⟨h,fun w q => q.1 h⟩
  rcases a with ⟨_,_,⟨sub,c⟩,no⟩ | q
  · by_contra hv
    have e : u = s := by
      have sub' : u ⊆ s := by
        intro x hx
        have := sub hx
        rw [show t = insert v s from p.2.2.1] at this
        exact (mem_insert.mp this).resolve_left (by rintro rfl; exact hv hx)
      have := ((adding K v).under _ p).2
      exact eq_of_subset_of_card_le sub' (by simp only at this; omega)
    exact no (e ▸ p)
  · exact ((adding K v).notBoth p q).elim

/-- Step 1. The matching is acyclic: a closed path would contain a second arrow that goes up. -/
theorem acyclic : (adding K v).Acyclic := by
  refine acyclicOf (f := fun _ => 0) fun p hp q hq ne c sub => (ne ?_).elim
  have e : q.1 = p.1 := by
    by_contra no
    have a : (adding K v).Arrow p.2 q.1 := .inl ⟨(adding K v).upper _ hp,(adding K v).lower _ hq,
      ⟨sub,by have := ((adding K v).under _ hp).2; omega⟩,
      fun h => no ((adding K v).sameLower (t := p.2) h hp)⟩
    exact (onlyOne K v hp a).2 q.2 hq
  exact Prod.ext e.symm (by rw [hp.2.2.1,hq.2.2.1,e])

variable {K v}

/-- Step 1. The critical simplices. -/
theorem criticalIff (hv : {v} ∈ K.faces) (s : Finset V) : (adding K v).Critical s ↔
    s = {v} ∨ (Simplex K s ∧ v ∉ s ∧ insert v s ∉ K.faces) := by
  constructor
  · rintro ⟨hs,no⟩
    by_cases h : v ∈ s
    · left
      by_contra ne
      have pos : (s.erase v).Nonempty := by
        refine ne_empty_iff_nonempty.mp fun e => ?_
        exact ne (by rw [← insert_erase h,e]; rfl)
      refine (no (s.erase v,s) ⟨notMem_erase _ _,pos,(insert_erase h).symm,?_⟩).2 rfl
      rw [insert_erase h]
      exact hs.1
    · exact .inr ⟨hs,h,fun g => (no (s,insert v s) ⟨h,hs.2,rfl,g⟩).1 rfl⟩
  · rintro (rfl | ⟨hs,h,g⟩)
    · refine ⟨⟨hv,singleton_nonempty _⟩,?_⟩
      rintro ⟨s,t⟩ ⟨a,b,e,_⟩
      simp only at a b e
      refine ⟨fun h => a (show v ∈ s from (show {v} = s from h) ▸ mem_singleton_self _),fun h => ?_⟩
      rw [e] at h
      obtain ⟨x,hx⟩ := b
      have : x ∈ ({v} : Finset V) := h ▸ mem_insert_of_mem hx
      exact a (mem_singleton.mp this ▸ hx)
    · refine ⟨hs,?_⟩
      rintro ⟨a,b⟩ ⟨_,_,e,i⟩
      simp only at e i
      refine ⟨by rintro rfl; exact g i,?_⟩
      rintro rfl
      exact h (e ▸ mem_insert_self _ _)
end

section
variable (n : ℕ)

/-- The complex of all nonempty subsets of `{0,…,n}`. -/
def full : Complex (Fin (n+1)) := simplex univ
/-- The complex of all nonempty proper subsets of `{0,…,n}`. -/
def border : Complex (Fin (n+1)) := shell univ univ_nonempty

variable {n} (v : Fin (n+1))

/-- Step 2. In the full simplex only `{v}` is critical. -/
theorem fullCritical (s : Finset (Fin (n+1))) : (adding (full n) v).Critical s ↔ s = {v} := by
  rw [criticalIff (K := full n) (subset_univ ({v} : Finset (Fin (n+1))))]
  exact or_iff_left fun h => h.2.2 (subset_univ _)

lemma inBorder (hn : 1 ≤ n) : {v} ∈ (border n).faces := by
  refine (ssubset_univ_iff).mpr fun e => ?_
  have := congrArg card e
  simp at this
  omega

/-- Step 2. In the border only `{v}` and the set of all other vertices are critical. -/
theorem borderCritical (hn : 1 ≤ n) (s : Finset (Fin (n+1))) :
    (adding (border n) v).Critical s ↔ s = {v} ∨ s = univ.erase v := by
  rw [criticalIff (inBorder v hn)]
  refine or_congr_right ⟨fun ⟨_,a,b⟩ => ?_,?_⟩
  · have e : insert v s = univ := not_not.mp fun h => b (ssubset_univ_iff.mpr h)
    rw [← e,erase_insert a]
  · rintro rfl
    refine ⟨⟨erase_ssubset (mem_univ _),?_⟩,notMem_erase _ _,?_⟩
    · rw [← card_pos,card_erase_of_mem (mem_univ _)]
      simp; omega
    · rw [insert_erase (mem_univ _)]
      exact fun h => (show univ ⊂ univ from h).ne rfl

/-- The numbers of the critical simplices of the border. -/
lemma numbers (hn : 1 ≤ n) (i : ℕ) : critical (adding (border n) v) i =
    (if i = 0 then 1 else 0) + if i = n - 1 then 1 else 0 := by
  have card : (univ.erase v).card = n := by rw [card_erase_of_mem (mem_univ _)]; simp
  have ne : ({v} : Finset (Fin (n+1))) ≠ univ.erase v := fun e =>
    notMem_erase v univ (e ▸ mem_singleton_self v)
  have e : {s | (adding (border n) v).Critical s ∧ s.card = i + 1} =
      (({{v},univ.erase v} : Finset (Finset (Fin (n+1)))).filter fun s => s.card = i + 1 :
        Finset (Finset (Fin (n+1)))) := by
    ext s
    simp [borderCritical v hn]
  rw [critical,e,Set.ncard_coe_finset,filter_insert,filter_singleton,card,card_singleton]
  by_cases a : i = 0 <;> by_cases b : i = n - 1
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),card_pair ne,ite_eq_left a,ite_eq_left b]
  · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left a,ite_eq_right b]; simp
  · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right a,ite_eq_left b]; simp
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right a,ite_eq_right b]; simp

/-- Step 2. For `n ≥ 2` the border is connected. -/
lemma connected (hn : 2 ≤ n) : Connected (border n) := by
  refine connectedIff.mpr (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩,
    ⟨Quotient.mk _ ⟨0,inBorder 0 (by omega)⟩⟩⟩)
  induction x using Quotient.inductionOn with | _ a =>
  induction y using Quotient.inductionOn with | _ b =>
  by_cases e : a = b
  · rw [e]
  refine Quotient.sound (.rel _ _ ⟨e,ssubset_univ_iff.mpr fun h => ?_⟩)
  have := congrArg card h
  rw [card_pair (Subtype.coe_injective.ne e)] at this
  simp at this
  omega

/-- Step 2. The homology of the border over a field. -/
theorem homology (R : Type) [Field R] (hn : 1 ≤ n) (i : ℕ) : betti R (border n) i =
    (if i = 0 then 1 else 0) + if i = n - 1 then 1 else 0 := by
  obtain ⟨_,le,_,sum,_⟩ := inequalities R (border n) (adding (border n) 0) (acyclic _ _)
  have other (j : ℕ) (hj : j ≠ n - 1) :
      critical (adding (border n) 0) j = betti R (border n) j := by
    have := le j
    by_cases h : j = 0
    · subst h
      rw [(connectedBetti R).mp (connected (by omega)),numbers 0 hn]
      simp [hj]
    · rw [numbers 0 hn,ite_eq_right h,ite_eq_right hj] at *
      omega
  rw [← numbers 0 hn]
  by_cases h : i = n - 1
  · rw [← sub_eq_zero,← sum_sub_distrib,sum_eq_single (n-1)] at sum
    · rw [← mul_sub,mul_eq_zero] at sum
      have := sum.resolve_left (pow_ne_zero _ (by norm_num))
      rw [h]
      omega
    · intro j _ hj
      rw [other j hj,sub_self]
    · intro h
      simp at h
  · exact (other i h).symm

/-- x.top.morse.one-vertex.solution. The matching that adds and removes the vertex `v` consists of the
pairs of the problem, it is acyclic, and its critical simplices are `{v}` and the `σ` with `v ∉ σ` and
`σ ∪ {v} ∉ K`. The full simplex has the only critical simplex `{v}`. The border has exactly two, of the
dimensions `0` and `n - 1`. Over each field the border has `b_0 = b_{n-1} = 1` for `n ≥ 2` and `b_0 = 2`
for `n = 1`, and all other `b_i` are `0`. -/
theorem oneVertex :
    (∀ (V : Type) [Finite V] [DecidableEq V] (K : Complex V) (v : V), {v} ∈ K.faces →
      (∀ s t, (s,t) ∈ (adding K v).pairs ↔
        v ∉ s ∧ s.Nonempty ∧ t = insert v s ∧ insert v s ∈ K.faces) ∧
      (adding K v).Acyclic ∧
      ∀ s, (adding K v).Critical s ↔
        s = {v} ∨ (Simplex K s ∧ v ∉ s ∧ insert v s ∉ K.faces)) ∧
    ∀ n, 1 ≤ n → ∀ v : Fin (n+1),
      (∀ s, (adding (full n) v).Critical s ↔ s = {v}) ∧
      (∀ s, (adding (border n) v).Critical s ↔ s = {v} ∨ s = univ.erase v) ∧
      ({v} ≠ univ.erase v ∧ ({v} : Finset (Fin (n+1))).card = 0 + 1 ∧
        (univ.erase v).card = (n - 1) + 1) ∧
      ∀ (R : Type) [Field R],
        (2 ≤ n → betti R (border n) 0 = 1 ∧ betti R (border n) (n-1) = 1) ∧
        (n = 1 → betti R (border n) 0 = 2) ∧
        ∀ i, i ≠ 0 → i ≠ n - 1 → betti R (border n) i = 0 := by
  refine ⟨fun V _ _ K v hv => ⟨fun s t => Iff.rfl,acyclic K v,criticalIff hv⟩,fun n hn v =>
    ⟨fullCritical v,borderCritical v hn,⟨fun e => ?_,rfl,?_⟩,fun R _ => ⟨fun h => ?_,fun h => ?_,
      fun i a b => ?_⟩⟩⟩
  · exact notMem_erase v univ (e ▸ mem_singleton_self v)
  · rw [card_erase_of_mem (mem_univ _)]
    simp
    omega
  · rw [homology R hn,homology R hn]
    constructor
    · rw [ite_eq_left rfl,ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega),ite_eq_left rfl]
  · subst h
    rw [homology R hn]
    simp
  · rw [homology R hn,ite_eq_right a,ite_eq_right b]
end

end Arche.Lessons.Morse.OneVertex
