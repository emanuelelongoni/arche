import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! Auxiliary lemmas on walks that stay inside a set of vertices. -/

namespace Arche.Lessons.GraphMinors.SharedB
open Relation SimpleGraph

variable {V : Type*} {r : V → V → Prop} {S T : Set V} {a b c : V}

/-- One can go from `a` to `b` along `r` with all vertices in `S`. -/
def Joined (r : V → V → Prop) (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ ReflTransGen (fun x y => r x y ∧ y ∈ S) a b

namespace Joined

lemma refl (h : a ∈ S) : Joined r S a a := ⟨h, .refl⟩

lemma right (h : Joined r S a b) : b ∈ S := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact ha
  | tail _ h _ => exact h.2

lemma trans (h : Joined r S a b) (k : Joined r S b c) : Joined r S a c := ⟨h.1, h.2.trans k.2⟩

lemma step (h : Joined r S a b) (k : r b c) (hc : c ∈ S) : Joined r S a c := ⟨h.1, h.2.tail ⟨k, hc⟩⟩

lemma single (ha : a ∈ S) (k : r a b) (hb : b ∈ S) : Joined r S a b := (refl ha).step k hb

lemma mono {r' : V → V → Prop} (h : Joined r S a b) (hr : ∀ x y, r x y → r' x y) (hS : S ⊆ T) :
    Joined r' T a b :=
  ⟨hS h.1, ReflTransGen.mono (fun _ _ k => ⟨hr _ _ k.1, hS k.2⟩) _ _ h.2⟩

lemma symm (hr : ∀ x y, r x y → r y x) (h : Joined r S a b) : Joined r S b a := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact refl ha
  | tail h k ih => exact (single k.2 (hr _ _ k.1) (Joined.right ⟨ha, h⟩)).trans ih

/-- A property that is inherited along steps inside `S`. -/
lemma induct (h : Joined r S a b) {P : V → Prop} (h0 : P a)
    (hs : ∀ x y, P x → x ∈ S → r x y → y ∈ S → P y) : P b := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact h0
  | tail h k ih => exact hs _ _ ih (Joined.right ⟨ha, h⟩) k.1 k.2

end Joined

variable {G : SimpleGraph V}

lemma joined_of_walk (p : G.Walk a b) (h : ∀ x ∈ p.support, x ∈ S) : Joined G.Adj S a b := by
  induction p with
  | nil => exact .refl (h _ (by simp))
  | cons k p ih =>
    exact (Joined.single (h _ (by simp)) k (h _ (by simp))).trans
      (ih fun x hx => h x (by simp [hx]))

lemma Joined.walk (h : Joined G.Adj S a b) : ∃ p : G.Walk a b, ∀ x ∈ p.support, x ∈ S := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact ⟨.nil, by simpa⟩
  | tail h k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat k.1, fun x hx => ?_⟩
    rw [Walk.support_concat] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp x hx
    · rw [List.mem_singleton.mp hx]; exact k.2

lemma Joined.path (h : Joined G.Adj S a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ x ∈ p.support, x ∈ S := by
  classical
  obtain ⟨p, hp⟩ := h.walk
  exact ⟨p.bypass, p.bypass_isPath, fun x hx => hp x (p.support_bypass_subset_support hx)⟩

/-- A set of vertices is connected exactly if it is not empty and any two of its vertices are
joined inside it. -/
lemma connected_iff : (G.induce S).Connected ↔
    S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, Joined G.Adj S a b := by
  constructor
  · intro h
    refine ⟨Set.nonempty_coe_sort.mp h.nonempty, fun a ha b hb => ?_⟩
    obtain ⟨p⟩ := h.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    refine joined_of_walk (p.map (Embedding.induce S).toHom) fun x hx => ?_
    erw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  · rintro ⟨⟨c, hc⟩, h⟩
    have : Nonempty S := ⟨⟨c, hc⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p, hp⟩ := (h a a.2 b b.2).walk
    exact ⟨p.induce S hp⟩

lemma connected_univ_iff : G.Connected ↔ Nonempty V ∧ ∀ a b, Joined G.Adj Set.univ a b := by
  constructor
  · intro h
    refine ⟨h.nonempty, fun a b => ?_⟩
    obtain ⟨p⟩ := h.preconnected a b
    exact joined_of_walk p (by simp)
  · rintro ⟨_, h⟩
    exact ⟨fun a b => ⟨(h a b).walk.choose⟩⟩

/-- Follow a path until it meets `S` for the first time. -/
lemma first_meet (p : G.Walk a b) (hp : p.IsPath) (hb : b ∈ S) :
    ∃ u ∈ S, ∃ q : G.Walk a u, q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges ∧
      ∀ x ∈ q.support, x ∈ S → x = u := by
  induction p with
  | nil => exact ⟨_, hb, .nil, by simp⟩
  | @cons a w b k p ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, .nil, by simp⟩
    obtain ⟨hp', hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨u, hu, q, h1, h2, h3, h4⟩ := ih hp' hb
    refine ⟨u, hu, .cons k q, (Walk.cons_isPath_iff _ _).mpr ⟨h1, fun h => hn (h2 h)⟩, ?_, ?_, ?_⟩
    · rw [Walk.support_cons, Walk.support_cons]; exact List.cons_subset_cons _ h2
    · rw [Walk.edges_cons, Walk.edges_cons]; exact List.cons_subset_cons _ h3
    · intro x hx hS
      rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
      · exact absurd hS ha
      · exact h4 x hx hS

/-- A largest object exists if the size is bounded. -/
lemma exists_max {α : Type*} (P : α → Prop) (f : α → ℕ) (N : ℕ) (hN : ∀ a, P a → f a ≤ N)
    (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → f b ≤ f a := by
  have hb : BddAbove (f '' {a | P a}) := ⟨N, by rintro _ ⟨a, ha, rfl⟩; exact hN a ha⟩
  obtain ⟨a, ha, he⟩ := Nat.sSup_mem (Set.Nonempty.image f h) hb
  exact ⟨a, ha, fun b hb' => he ▸ le_csSup hb ⟨b, hb', rfl⟩⟩

end Arche.Lessons.GraphMinors.SharedB
