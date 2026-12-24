import Mathlib
import Arche.Lessons.Graphs.KFive

/-! Definitions of the atoms comb.minors.minor, comb.minors.planar, comb.minors.three-connected
and comb.minors.faces, as they are used by the certificates of this folder. -/

open Equiv Equiv.Perm SimpleGraph
namespace Arche.Lessons.GraphMinors
universe u v
variable {V : Type u} {W : Type v}

/-- The contraction `G/xy`. The vertex `y` disappears and `x` plays the part of the new vertex:
its neighbours are all vertices different from `x, y` that are neighbours of `x` or of `y`. -/
def contract (G : SimpleGraph V) (x y : V) : SimpleGraph {v // v ≠ y} where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ (a.1 = x ∧ G.Adj y b) ∨ (b.1 = x ∧ G.Adj a y))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h | ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h, k.symm⟩)
    · exact Or.inr (Or.inl ⟨h, k.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `H` is a minor of `G`: there are disjoint connected (so nonempty) branch sets, one for each
vertex of `H`, and an edge of `G` between two of them for each edge of `H`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ h, (G.induce (B h)).Connected) ∧
    (∀ h k, h ≠ k → Disjoint (B h) (B k)) ∧
    ∀ h k, H.Adj h k → ∃ a ∈ B h, ∃ b ∈ B k, G.Adj a b

/-- The vertices of the path from `b h` to `b k` whose inner vertices are `L h k`. -/
def full (b : W → V) (L : W → W → List V) (h k : W) : List V := b h :: (L h k ++ [b k])

/-- A subdivision of `H` in `G` with branch vertices `b h`. For each edge `hk` of `H` the list
`L h k` contains the inner vertices of the path from `b h` to `b k`, and `L k h` is the same path
backwards. Inner vertices are different from each other and from all branch vertices, and the paths
of two different edges have no common inner vertex. -/
structure IsSubdiv (H : SimpleGraph W) (G : SimpleGraph V) (b : W → V) (L : W → W → List V) :
    Prop where
  inj : Function.Injective b
  symm : ∀ h k, H.Adj h k → L k h = (L h k).reverse
  chain : ∀ h k, H.Adj h k → (full b L h k).IsChain G.Adj
  nodup : ∀ h k, H.Adj h k → (L h k).Nodup
  inner : ∀ h k, H.Adj h k → ∀ j, b j ∉ L h k
  disj : ∀ h k h' k', H.Adj h k → H.Adj h' k' → s(h, k) ≠ s(h', k') → (L h k).Disjoint (L h' k')

/-- `G` contains a subdivision of `H`. -/
def HasSubdiv (H : SimpleGraph W) (G : SimpleGraph V) : Prop := ∃ b L, IsSubdiv H G b L

/-- The complete graph with five vertices. -/
abbrev K5 : SimpleGraph (Fin 5) := ⊤
/-- The complete bipartite graph with two groups of three vertices. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

/-- `X` separates `G`: the graph without `X` has at least two components, that is, two of its
vertices are not joined by a path. -/
def Separates (G : SimpleGraph V) (X : Set V) : Prop := ¬ (G.induce Xᶜ).Preconnected

/-- At least four vertices, and no set with at most two vertices separates. -/
def ThreeConnected (G : SimpleGraph V) : Prop :=
  4 ≤ Nat.card V ∧ ∀ X : Finset V, X.card ≤ 2 → ¬ Separates G (X : Set V)

/-- At least three vertices, connected, and connected after one vertex is removed. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ G.Connected ∧ ∀ v, (G.induce {v}ᶜ).Connected

section maps
variable {D : Type*}

/-- The number of cycles of a permutation; a fixed point is a cycle. -/
noncomputable def cyc (p : Perm D) : ℕ := Nat.card (Quotient (SameCycle.setoid p))

/-- Two darts are in the same component if one is reached from the other by `σ` and `α`. -/
def SameComp (σ α : Perm D) : D → D → Prop := Relation.EqvGen fun a b => σ a = b ∨ α a = b

/-- The number of components. -/
noncomputable def comps (σ α : Perm D) : ℕ := Nat.card (Quot fun a b => σ a = b ∨ α a = b)

/-- A flat pair of the atom comb.minors.planar: `V - E + F = 2k`. -/
def FlatPair (σ α : Perm D) : Prop :=
  α * α = 1 ∧ (∀ d, α d ≠ d) ∧ (cyc σ : ℤ) - cyc α + cyc (σ * α) = 2 * comps σ α
end maps

/-- Planar in the sense of the atom comb.minors.planar: the graph has a flat rotation. That this is
equivalent to a drawing in the plane without crossings is not formalised here. -/
def Planar (G : SimpleGraph V) : Prop :=
  ∃ σ : Perm G.Dart, Graphs.KFive.Rotation G σ ∧ FlatPair σ (Graphs.KFive.reversal G)

end Arche.Lessons.GraphMinors
