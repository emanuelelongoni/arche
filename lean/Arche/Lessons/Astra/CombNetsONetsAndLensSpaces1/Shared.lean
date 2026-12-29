import Arche.Lessons.GraphMinors.Ears
import Arche.Lessons.PermutationGroups.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Sliding a tile moves it to the previous hole. We keep the hole in the ambient
permutation until we restrict a closed walk to the tile places. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Shared

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


/-- The order on the support of the walk is the order of the swaps of the hole. -/
def motion (p : G.Walk u v) : Perm V := p.support.formPerm⁻¹

@[simp] theorem motion_nil : motion (G := G) (.nil : G.Walk u u) = 1 := rfl

theorem motion_cons (e : G.Adj u v) (p : G.Walk v w) :
    motion (Walk.cons e p) = motion p * swap u v := by
  cases p <;> simp [motion]

theorem motion_append (p : G.Walk u v) (q : G.Walk v w) :
    motion (p.append q) = motion q * motion p := by
  induction p with
  | nil => simp
  | cons h p ih => rw [Walk.cons_append, motion_cons, ih, motion_cons, mul_assoc]

theorem motion_reverse (p : G.Walk u v) : motion p.reverse = (motion p)⁻¹ := by
  simp [motion, List.formPerm_reverse]

theorem hole (p : G.Walk u v) : motion p u = v := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [motion_cons, ih]

theorem fixed {x : V} (p : G.Walk u v) (h : x ∉ p.support) : motion p x = x := by
  rw [motion, Perm.inv_eq_iff_eq, List.formPerm_apply_of_notMem h]

/-- Ambient group of permutations from sliding along closed walks. -/
def loops (G : SimpleGraph V) (u : V) : Subgroup (Perm V) where
  carrier := {f | ∃ p : G.Walk u u, motion p = f}
  one_mem' := ⟨.nil, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨q.append p, motion_append q p⟩
  inv_mem' := by
    rintro _ ⟨p,rfl⟩
    exact ⟨p.reverse, motion_reverse p⟩

abbrev Places (v : V) := {x : V // x ≠ v}

/-- The puzzle group on the places other than the hole. -/
def W (G : SimpleGraph V) (v : V) : Subgroup (Perm (Places v)) :=
  (loops G v).comap ofSubtype

/-- A position with hole at v assigns each distinct tile its place. -/
def Reaches {T : Type*} (G : SimpleGraph V) (a b : T ≃ Places v) : Prop :=
  ∃ p : G.Walk v v, ∀ t, motion p (a t) = (b t).val

/-- Three-cycles in the ambient group. They generate the alternating group on S,
extended by the identity off S. -/
def Threes (L : Subgroup (Perm V)) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → cyc x y z ∈ L

def Rich (H : G.Subgraph) : Prop :=
  Two H ∧ 4 ≤ H.verts.ncard ∧ ∀ v ∈ H.verts, Threes (loops G v) (H.verts \ {v})

/-- The list of inner vertices of a way between u and v. -/
def Way (G : SimpleGraph V) (u v : V) (a : List V) : Prop :=
  ∃ p : G.Walk u v, p.support = u :: (a ++ [v])

/-- At most one of three paths may be just an edge. -/
def Lengths (a b c : ℕ) : Prop := 0 < a+b ∧ 0 < a+c ∧ 0 < b+c

def Bad (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 2 ∧ c = 2) ∨ (b = 1 ∧ a = 2 ∧ c = 2) ∨ (c = 1 ∧ a = 2 ∧ b = 2)

structure Routes (G : SimpleGraph V) (u v : V) (a b c : List V) : Prop where
  first : Way G u v a
  second : Way G u v b
  third : Way G u v c
  distinct : (u :: v :: (a ++ b ++ c)).Nodup
  lengths : Lengths a.length b.length c.length

def GoodTheta (G : SimpleGraph V) : Prop :=
  ∃ u v a b c, Routes G u v a b c ∧ ¬Bad a.length b.length c.length

/-- Equality of subgraphs requires both the vertices and the edges. -/
def CycleGraph (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toSubgraph = ⊤

/-- The entire graph consists of the three named paths with one, two, two
inner vertices, in any labelling. -/
def Exceptional (G : SimpleGraph V) : Prop :=
  ∃ (x y a b₁ b₂ c₁ c₂ : V) (p q r : G.Walk x y),
    [x,y,a,b₁,b₂,c₁,c₂].Nodup ∧ p.support = [x,a,y] ∧
    q.support = [x,b₁,b₂,y] ∧ r.support = [x,c₁,c₂,y] ∧
    p.toSubgraph ⊔ q.toSubgraph ⊔ r.toSubgraph = ⊤

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Shared
