import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

namespace Arche.Lessons.First.W9Graphs.Connected
open SimpleGraph
universe u v
variable {V : Type u}

/-- Statement (b): if the vertices are divided into two nonempty disjoint sets, some edge has one
end in each of them. -/
def NoCut (G : SimpleGraph V) : Prop :=
  ∀ A B : Set V, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = Set.univ →
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- Statement (c): a map to any set with the same value at neighbours is constant. -/
def OnlyConstant (G : SimpleGraph V) : Prop :=
  ∀ (W : Type v) (f : V → W), (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y

/-- Along a walk the value never changes. -/
lemma along {G : SimpleGraph V} {W : Type v} (f : V → W) (h : ∀ x y, G.Adj x y → f x = f y)
    {x y : V} (w : G.Walk x y) : f x = f y := by
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

/-- Step 1: (a) implies (c). -/
lemma constant {G : SimpleGraph V} (con : G.Connected) : OnlyConstant.{u, v} G := by
  intro W f h x y
  obtain ⟨w⟩ := con.preconnected x y
  exact along f h w

/-- Step 2: (c) implies (b), by the function that is `0` on `A` and `1` on `B`. -/
lemma noCut {G : SimpleGraph V} (con : OnlyConstant.{u, v} G) : NoCut G := by
  classical
  rintro A B ⟨a, ha⟩ ⟨b, hb⟩ dis all
  by_contra none
  push Not at none
  have inB (x : V) (hx : x ∉ A) : x ∈ B :=
    (show x ∈ A ∪ B from all ▸ Set.mem_univ x).resolve_left hx
  let f (x : V) : ULift.{v} ℕ := ⟨if x ∈ A then 0 else 1⟩
  have same (x y : V) (e : G.Adj x y) : f x = f y := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp [f, hx, hy]
    · exact (none x hx y (inB y hy) e).elim
    · exact (none y hy x (inB x hx) e.symm).elim
    · simp [f, hx, hy]
  have eq := con _ f same a b
  have hb' : b ∉ A := fun h => Set.disjoint_left.mp dis h hb
  simp [f, ha, hb'] at eq

/-- Step 3: (b) implies (a), with the set of all vertices that a walk from `x` reaches. -/
lemma connected [Nonempty V] {G : SimpleGraph V} (cut : NoCut G) : G.Connected := by
  refine ⟨fun x y => ?_⟩
  let A : Set V := {z | Nonempty (G.Walk x z)}
  have closed (y z : V) (hy : y ∈ A) (e : G.Adj y z) : z ∈ A := by
    obtain ⟨w⟩ := hy
    exact ⟨w.concat e⟩
  have start : x ∈ A := ⟨Walk.nil⟩
  by_contra hy
  obtain ⟨a, ha, b, hb, e⟩ := cut A Aᶜ ⟨x, start⟩ ⟨y, hy⟩ disjoint_compl_right (Set.union_compl_self A)
  exact hb (closed a b ha e)

/-- `comb.walks.connected.proof`. The sets in (c) may lie in any universe. -/
theorem equivalent [Nonempty V] (G : SimpleGraph V) :
    (G.Connected → OnlyConstant.{u, v} G) ∧ (OnlyConstant.{u, v} G → NoCut G) ∧
      (NoCut G → G.Connected) :=
  ⟨constant, noCut, connected⟩

/-- `comb.walks.connected.proof`, as an equivalence of the three statements (a), (b), (c). -/
theorem three [Nonempty V] (G : SimpleGraph V) :
    [∀ x y : V, Nonempty (G.Walk x y), NoCut G, OnlyConstant.{u, v} G].TFAE := by
  have ab : NoCut G → ∀ x y : V, Nonempty (G.Walk x y) := fun h => (connected h).preconnected
  have ac : (∀ x y : V, Nonempty (G.Walk x y)) → OnlyConstant.{u, v} G :=
    fun h => constant ⟨fun x y => h x y⟩
  tfae_have 1 → 3 := ac
  tfae_have 3 → 2 := noCut
  tfae_have 2 → 1 := ab
  tfae_finish

end Arche.Lessons.First.W9Graphs.Connected
