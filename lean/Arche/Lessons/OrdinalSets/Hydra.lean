import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
namespace Arche.Lessons.OrdinalSets.Hydra
abbrev O := Ordinal.{0}

def weight (s : Multiset O) : O :=
  ((s.sort (· ≥ ·)).map fun e => (ω : O) ^ e).sum

lemma join (s t : Multiset O) (h : ∀ a ∈ s, ∀ b ∈ t, b ≤ a) :
    weight (s + t) = weight s + weight t := by
  have eq : (s + t).sort (· ≥ ·) = s.sort (· ≥ ·) ++ t.sort (· ≥ ·) := by
    have perm : ((s + t).sort (· ≥ ·)).Perm (s.sort (· ≥ ·) ++ t.sort (· ≥ ·)) := by
      apply Quotient.exact (s := List.isSetoid O)
      change (↑((s + t).sort (· ≥ ·)) : Multiset O) = ↑(s.sort (· ≥ ·) ++ t.sort (· ≥ ·))
      rw [← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq, Multiset.sort_eq]
    apply perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort ..)
    rw [List.pairwise_append]
    exact ⟨Multiset.pairwise_sort ..,Multiset.pairwise_sort ..,
      fun a ha b hb => h a (by simpa using ha) b (by simpa using hb)⟩
  simp [weight, eq]

lemma small (s : Multiset O) (e : O) (h : ∀ a ∈ s, a < e) :
    weight s < ω ^ e := by
  have aux (l : List O) (hl : ∀ a ∈ l, a < e) :
      (l.map fun a => (ω : O) ^ a).sum < ω ^ e := by
    induction l with
    | nil => exact opow_pos _ omega0_pos
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons]
      exact isPrincipal_add_omega0_opow e
        ((opow_lt_opow_iff_right one_lt_omega0).mpr (hl a List.mem_cons_self))
        (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact aux _ fun a ha => h a (by simpa using ha)

lemma replaceOne (s t : Multiset O) (e : O) (h : ∀ a ∈ t, a < e) :
    weight (s + t) < weight (s + {e}) := by
  let hi := s.filter (fun a => e ≤ a)
  let lo := s.filter (fun a => ¬ e ≤ a)
  have eq : hi + lo = s := Multiset.filter_add_not _ _
  have low : ∀ a ∈ lo, a < e := fun _ ha => lt_of_not_ge (Multiset.mem_filter.mp ha).2
  have high : ∀ a ∈ hi, e ≤ a := fun _ ha => (Multiset.mem_filter.mp ha).2
  have allLow : ∀ a ∈ lo + t, a < e := fun a ha =>
    (Multiset.mem_add.mp ha).elim (low a) (h a)
  rw [← eq, add_assoc, add_assoc hi lo, add_comm lo ({e} : Multiset O),
    join hi (lo + t) (fun a ha b hb => (allLow b hb).le.trans (high a ha)),
    join hi ({e} + lo) (by
      intro a ha b hb
      rcases Multiset.mem_add.mp hb with hb|hb
      · simpa [Multiset.mem_singleton.mp hb] using high a ha
      · exact (low b hb).le.trans (high a ha)),
    add_lt_add_iff_left, join {e} lo (by
      intro a ha b hb
      rw [Multiset.mem_singleton.mp ha]
      exact (low b hb).le)]
  have single : weight {e} = ω ^ e := by simp [weight]
  rw [single]
  exact (small _ e allLow).trans_le le_self_add

inductive Tree
  | node (children : List Tree)

open Arche.Lessons.OrdinalSets.Hydra.Tree

def rank : Tree → O
  | node l => weight (↑(l.map rank) : Multiset O)

inductive Cut : Tree → Tree → Prop
  | head (l r : List Tree) : Cut (node (l ++ node [] :: r)) (node (l ++ r))

inductive Below : Tree → Tree → Prop
  | grow {p q} (l r : List Tree) (n : ℕ) : Cut p q →
      Below (node (l ++ p :: r)) (node (l ++ List.replicate (n+1) q ++ r))
  | lift {p q} (l r : List Tree) : Below p q →
      Below (node (l ++ p :: r)) (node (l ++ q :: r))

def Move (a b : Tree) := Cut a b ∨ Below a b

lemma context (l r : List Tree) (p : Tree) :
    rank (node (l ++ p :: r)) =
      weight ((↑((l ++ r).map rank) : Multiset O) + {rank p}) := by
  rw [rank, List.map_append, List.map_append, List.map_cons, ← Multiset.coe_add,
    ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc,
    add_comm ({rank p} : Multiset O)]

lemma cutLess {p q} (h : Cut p q) : rank q < rank p := by
  cases h with
  | head l r =>
    have h := replaceOne (↑((l ++ r).map rank)) 0 (rank (node [])) (by simp)
    rw [context, rank]
    rwa [add_zero] at h

lemma belowLess {p q} (h : Below p q) : rank q < rank p := by
  induction h with
  | @grow p q l r n cut =>
    have dec := cutLess cut
    rw [context, rank, List.map_append, List.map_append, ← Multiset.coe_add,
      ← Multiset.coe_add, add_right_comm, List.map_replicate, List.map_append, ← Multiset.coe_add]
    apply replaceOne
    intro a ha
    have eq : a = rank q := by simpa using ha
    exact eq ▸ dec
  | lift l r _ ih =>
    rw [context, context]
    apply replaceOne
    simpa using ih

lemma progress (p : Tree) : p = node [] ∨ ∃ q, Move p q := by
  match p with
  | node [] => exact Or.inl rfl
  | node (a::l) =>
    right
    rcases progress a with rfl|⟨b,h|h⟩
    · exact ⟨_,Or.inl (.head [] l)⟩
    · exact ⟨_,Or.inr (.grow [] l 0 h)⟩
    · exact ⟨_,Or.inr (.lift [] l h)⟩
termination_by sizeOf p
decreasing_by simp; omega

/-- logic.sets.hydra.proof. Every play continuing at nonterminal trees reaches the root. -/
theorem wins (play : ℕ → Tree)
    (legal : ∀ i, play i ≠ node [] → Move (play i) (play (i+1))) :
    (∃ i, play i = node []) ∧ (∀ p : Tree, p ≠ node [] → ∃ q, Move p q) := by
  refine ⟨?_,fun p hp => (progress p).resolve_left hp⟩
  by_contra! h
  have dec (i : ℕ) : rank (play (i+1)) < rank (play i) :=
    (legal i (h i)).elim cutLess belowLess
  let s := Set.range fun i => rank (play i)
  have ne : s.Nonempty := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := wellFounded_lt.min_mem s ne
  exact wellFounded_lt.not_lt_min s (x := rank (play (i+1))) ⟨i+1,rfl⟩
    ((dec i).trans_eq hi)

