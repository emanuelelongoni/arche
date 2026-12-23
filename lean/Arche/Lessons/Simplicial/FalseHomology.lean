import Arche.Lessons.Simplicial.GraphHomology
import Arche.Lessons.Simplicial.TriangleSpace
import TauCeti.Topology.Homotopy.HomotopyEquiv.PathComponent

/-! top.simplicial.false-homology.witness: two disjoint triangles without interior, and two such triangles
with one common vertex next to a further vertex, have the same homology, but their spaces are not
homotopy equivalent. -/
noncomputable section
namespace Arche.Lessons.Simplicial.FalseHomology
open Chains Components GraphHomology TriangleSpace
open Morse.Space (space)
open CircleClass (S1)

/-- The edges and vertices of the two disjoint triangles `{0,1,2}` and `{3,4,5}` (and the empty set, which
`Complex` contains by convention). -/
def K : Complex (Fin 6) where
  faces := {s | s.card ≤ 2 ∧ (s ⊆ {0,1,2} ∨ s ⊆ {3,4,5})}
  empty := by simp
  down := fun h g => ⟨(Finset.card_le_card g).trans h.1,h.2.imp g.trans g.trans⟩

/-- The edges and vertices of the two triangles `{0,1,2}` and `{0,3,4}`, which have only the vertex `0` in
common, and the further vertex `5`. -/
def L : Complex (Fin 6) where
  faces := {s | s.card ≤ 2 ∧ (s ⊆ {0,1,2} ∨ s ⊆ {0,3,4} ∨ s ⊆ {5})}
  empty := by simp
  down := fun h g => ⟨(Finset.card_le_card g).trans h.1,h.2.imp g.trans fun h => h.imp g.trans g.trans⟩

instance (s : Finset (Fin 6)) : Decidable (s ∈ K.faces) :=
  inferInstanceAs (Decidable (s.card ≤ 2 ∧ (s ⊆ {0,1,2} ∨ s ⊆ {3,4,5})))
instance (s : Finset (Fin 6)) : Decidable (s ∈ L.faces) :=
  inferInstanceAs (Decidable (s.card ≤ 2 ∧ (s ⊆ {0,1,2} ∨ s ⊆ {0,3,4} ∨ s ⊆ {5})))

lemma graphK : Graph K ![0,1,0,3,4,3] ![1,2,2,4,5,5] where
  small := fun _ h => h.1
  ne := by decide
  inj := by decide
  edges := by decide +kernel
  cycles := fun x => by
    constructor
    · intro h
      have h1 := h 1
      have h2 := h 2
      have h4 := h 4
      have h5 := h 5
      simp [Fin.sum_univ_succ] at h1 h2 h4 h5
      omega
    · rintro ⟨h1,h2,h4,h5⟩ v
      fin_cases v <;> simp [Fin.sum_univ_succ] <;> omega

lemma graphL : Graph L ![0,1,0,0,3,0] ![1,2,2,3,4,4] where
  small := fun _ h => h.1
  ne := by decide
  inj := by decide
  edges := by decide +kernel
  cycles := fun x => by
    constructor
    · intro h
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      simp [Fin.sum_univ_succ] at h1 h2 h3 h4
      omega
    · rintro ⟨h1,h2,h4,h5⟩ v
      fin_cases v <;> simp [Fin.sum_univ_succ] <;> omega

/-- `K` has two components. -/
lemma zeroK : Nat.card (Parts (edge K)) = 2 ∧ Nonempty (H ℤ K false 1 ≃ₗ[ℤ] (Fin 2 → ℤ)) :=
  zeroth ![0,0,0,1,1,1] ![0,3] (by decide) (by decide) (by decide) (by decide)

/-- `L` has two components. -/
lemma zeroL : Nat.card (Parts (edge L)) = 2 ∧ Nonempty (H ℤ L false 1 ≃ₗ[ℤ] (Fin 2 → ℤ)) :=
  zeroth ![0,0,0,0,0,1] ![0,5] (by decide) (by decide) (by decide) (by decide)

lemma triangleOne : Triangle K 0 1 2 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
lemma triangleTwo : Triangle K 3 4 5 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩

/-- Each path component of `|K|` is a circle. -/
theorem circles (x : space K) : Nonempty (pathComponent x ≃ₜ S1) := by
  rcases alternative triangleOne x with h | h
  · exact componentCircle triangleOne h
  · refine componentCircle triangleTwo ?_
    have total := x.prop.2.1
    simp only [Fin.sum_univ_six] at total
    change x.val 3 + x.val 4 + x.val 5 = 1
    linarith

/-- The vertex `5` as a point of `|L|`. -/
def lonely : space L := ⟨Pi.single 5 1,Morse.Space.memSpace.mpr ⟨fun v => by
  by_cases h : v = 5 <;> simp [h],by simp,{5},by decide,fun v hv => by
    simp [Finset.mem_singleton.not.mp hv]⟩⟩

/-- One path component of `|L|` is a point. -/
theorem point (y : space L) (hy : y ∈ pathComponent lonely) : y = lonely := by
  have : PathConnectedSpace (pathComponent lonely) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  -- the coordinate of the vertex `5` is 0 or 1
  have only : ∀ s ∈ L.faces, (5 : Fin 6) ∈ s → s = {5} := by decide +kernel
  have key (y : space L) : y.val 5 = 0 ∨ y = lonely := by
    obtain ⟨_,total,s,hs,h⟩ := Morse.Space.memSpace.mp y.prop
    by_cases m : (5 : Fin 6) ∈ s
    · right
      rw [only s hs m] at h
      have z (v : Fin 6) (hv : v ≠ 5) : y.val v = 0 := h v (by simpa using hv)
      rw [Finset.sum_eq_single 5 (fun v _ hv => z v hv) (by simp)] at total
      refine Subtype.ext (funext fun v => ?_)
      by_cases e : v = 5
      · rw [e,total]; simp [lonely]
      · rw [z v e]; simp [lonely,e]
    · exact .inl (h 5 m)
  have one : (lonely).val 5 = 1 := by simp [lonely]
  have c := Morse.TreeSpace.integral (X := pathComponent lonely) (ψ := fun y => y.val.val 5)
    ((continuous_apply (5 : Fin 6)).comp (continuous_subtypeVal.comp continuous_subtypeVal))
    (fun y => (key y.val).elim (fun h => ⟨0,by rw [Int.cast_zero]; exact h⟩)
      fun h => ⟨1,by rw [Int.cast_one,h,one]⟩) ⟨y,hy⟩ ⟨lonely,mem_pathComponent_self _⟩
  have c : y.val 5 = 1 := c.trans one
  exact (key y).resolve_left fun h => one_ne_zero (c.symm.trans h)

/-- A homotopy equivalence would restrict to one between the component of `|L|` that is a point and a
component of `|K|`, which is a circle. But `H₁` of the circle is not 0. -/
theorem notEquivalent : IsEmpty (ContinuousMap.HomotopyEquiv (space K) (space L)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨c⟩ := circles (e.symm lonely)
  have : Unique (pathComponent lonely) :=
    ⟨⟨⟨lonely,mem_pathComponent_self _⟩⟩,fun y => Subtype.ext (point y.val y.prop)⟩
  exact (CircleClass.notPoint c).false (e.symm.pathComponent rfl).symm

/-- top.simplicial.false-homology.witness. `K` consists of the edges and vertices of two disjoint
triangles, `L` of the edges and vertices of two triangles with exactly one common vertex and of one more
vertex. Both have two components, `H₀ ≅ ℤ²`, `H₁ ≅ ℤ²`, and `H_n = 0` for `n ≥ 2`, so all homology groups
are isomorphic. But `|K|` and `|L|` are not homotopy equivalent. The index of `H` is the number of the
vertices of a simplex, so `H_n` has the index `n + 1`. The last part is the negation of the claim. -/
theorem falseHomology :
    ((∀ v : Fin 6, {v} ∈ K.faces) ∧ Nat.card (Parts (edge K)) = 2 ∧
      Nonempty (H ℤ K false 1 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧ Nonempty (H ℤ K false 2 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
      ∀ n, 2 ≤ n → Subsingleton (H ℤ K false (n+1))) ∧
    ((∀ v : Fin 6, {v} ∈ L.faces) ∧ Nat.card (Parts (edge L)) = 2 ∧
      Nonempty (H ℤ L false 1 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧ Nonempty (H ℤ L false 2 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
      ∀ n, 2 ≤ n → Subsingleton (H ℤ L false (n+1))) ∧
    (∀ n, Nonempty (H ℤ K false (n+1) ≃ₗ[ℤ] H ℤ L false (n+1))) ∧
    IsEmpty (ContinuousMap.HomotopyEquiv (space K) (space L)) ∧
    ¬ ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : Complex V)
      (L : Complex W), (∀ v, {v} ∈ K.faces) → (∀ w, {w} ∈ L.faces) →
        (∀ n, Nonempty (H ℤ K false (n+1) ≃ₗ[ℤ] H ℤ L false (n+1))) →
          Nonempty (ContinuousMap.HomotopyEquiv (space K) (space L)) := by
  have vK : ∀ v : Fin 6, {v} ∈ K.faces := by decide
  have vL : ∀ v : Fin 6, {v} ∈ L.faces := by decide
  have same : ∀ n, Nonempty (H ℤ K false (n+1) ≃ₗ[ℤ] H ℤ L false (n+1)) := by
    intro n
    match n with
    | 0 => obtain ⟨a⟩ := zeroK.2; obtain ⟨b⟩ := zeroL.2; exact ⟨a.trans b.symm⟩
    | 1 => obtain ⟨a⟩ := first graphK; obtain ⟨b⟩ := first graphL; exact ⟨a.trans b.symm⟩
    | n+2 =>
      have := high graphK (n := n+2) (by omega)
      have := high graphL (n := n+2) (by omega)
      exact ⟨0,0,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
  refine ⟨⟨vK,zeroK.1,zeroK.2,first graphK,fun n hn => high graphK hn⟩,
    ⟨vL,zeroL.1,zeroL.2,first graphL,fun n hn => high graphL hn⟩,same,notEquivalent,fun h => ?_⟩
  obtain ⟨e⟩ := h _ _ K L vK vL same
  exact notEquivalent.false e

end Arche.Lessons.Simplicial.FalseHomology
