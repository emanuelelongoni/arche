import Mathlib.Topology.Separation.Hausdorff
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic

/-!
# The space of orbits

Certifies `top.built.orbit-space.proof`. The action is an arbitrary action of a group on a
topological space such that each group element acts continuously. No topology on the group is used.
-/

namespace Arche.Lessons.First.W4Topology.OrbitSpaces

open Set

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The set of orbits. Lean gives a set of classes the quotient topology. -/
abbrev Orbits (G X : Type*) [Group G] [MulAction G X] : Type _ :=
  Quotient (MulAction.orbitRel G X)

/-- The map that sends each point to its orbit. -/
def q (x : X) : Orbits G X := Quotient.mk _ x

/-- The set `E` of the pairs `(x, gx)`. -/
def E (G X : Type*) [Group G] [MulAction G X] : Set (X × X) := {p | ∃ g : G, p.2 = g • p.1}

/-- The topology on the set of orbits is the one of the definition. -/
lemma isOpen_iff (V : Set (Orbits G X)) : IsOpen V ↔ IsOpen (q G ⁻¹' V) := Iff.rfl

omit [TopologicalSpace X] in
/-- Two points have the same orbit exactly if the pair lies in `E`. -/
lemma q_eq_iff (x y : X) : q G x = q G y ↔ (x, y) ∈ E G X := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ : x ∈ MulAction.orbit G y := Quotient.exact h
    exact ⟨g⁻¹, by rw [← hg]; exact (inv_smul_smul g y).symm⟩
  · rintro ⟨g, hg : y = g • x⟩
    exact Quotient.sound (s := MulAction.orbitRel G X) ⟨g⁻¹, by rw [hg]; exact inv_smul_smul g x⟩

omit [TopologicalSpace X] in
/-- Step 1: the points whose orbit meets `U` are the points of the translates of `U`. -/
lemma preimage_image (U : Set X) : q G ⁻¹' (q G '' U) = ⋃ g : G, (fun x => g • x) '' U := by
  ext y
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨g, hg⟩ := (q_eq_iff G x y).1 h
    exact ⟨g, x, hx, hg.symm⟩
  · rintro ⟨g, x, hx, rfl⟩
    exact ⟨x, hx, (q_eq_iff G x _).2 ⟨g, rfl⟩⟩

variable (hc : ∀ g : G, Continuous fun x : X => g • x)

include hc in
/-- Step 1: `gU` is the inverse image of `U` under `x ↦ g⁻¹x`, so it is open. -/
lemma isOpen_translate (g : G) {U : Set X} (hU : IsOpen U) :
    IsOpen ((fun x : X => g • x) '' U) := by
  have : (fun x : X => g • x) '' U = (fun x => g⁻¹ • x) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨g⁻¹ • y, hy, smul_inv_smul g y⟩
  rw [this]
  exact hU.preimage (hc g⁻¹)

include hc in
/-- Step 1. -/
lemma isOpen_image {U : Set X} (hU : IsOpen U) : IsOpen (q G '' U) := by
  rw [isOpen_iff, preimage_image]
  exact isOpen_iUnion fun g => isOpen_translate G hc g hU

/-- Step 2. -/
lemma isClosed_of_hausdorff [T2Space (Orbits G X)] : IsClosed (E G X) := by
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  intro x y hxy
  have hne : q G x ≠ q G y := fun h => hxy ((q_eq_iff G x y).1 h)
  obtain ⟨V, V', hV, hV', hx, hy, hd⟩ := t2_separation hne
  refine ⟨q G ⁻¹' V, q G ⁻¹' V', (isOpen_iff G V).1 hV, (isOpen_iff G V').1 hV', hx, hy, ?_⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩ hE
  have e : q G z = q G w := (q_eq_iff G z w).2 hE
  exact disjoint_left.1 hd (show q G z ∈ V from hz) (e ▸ hw)

include hc in
/-- Step 3. -/
lemma hausdorff_of_isClosed (hE : IsClosed (E G X)) : T2Space (Orbits G X) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ x => ?_
  induction b using Quotient.inductionOn with | _ y => ?_
  intro hne
  have hxy : (x, y) ∈ (E G X)ᶜ := fun h => hne ((q_eq_iff G x y).2 h)
  obtain ⟨U, U', hU, hU', hx, hy, hsub⟩ := isOpen_prod_iff.1 hE.isOpen_compl x y hxy
  refine ⟨q G '' U, q G '' U', isOpen_image G hc hU, isOpen_image G hc hU',
    ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
  exact hsub (mk_mem_prod hu hu') ((q_eq_iff G u u').1 h.symm)

include hc in
/-- Step 4: the set `E_g` of the pairs `(x, gx)` for one `g` is closed. -/
lemma isClosed_graph [T2Space X] (g : G) : IsClosed {p : X × X | p.2 = g • p.1} := by
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  intro x y hxy
  have hne : g • x ≠ y := fun h => hxy h.symm
  obtain ⟨U, U', hU, hU', hx, hy, hd⟩ := t2_separation hne
  refine ⟨(fun z => g • z) ⁻¹' U, U', hU.preimage (hc g), hU', hx, hy, ?_⟩
  rintro ⟨z, z'⟩ ⟨hz, hz'⟩ (h : z' = g • z)
  exact disjoint_left.1 hd hz (h ▸ hz')

include hc in
/-- Step 4: for a finite group `E` is a finite union of closed sets. -/
lemma isClosed_of_finite [Finite G] [T2Space X] : IsClosed (E G X) := by
  have : E G X = ⋃ g : G, {p : X × X | p.2 = g • p.1} := by
    ext p
    simp [E]
  rw [this]
  exact isClosed_iUnion_of_finite fun g => isClosed_graph G hc g

include hc in
/-- Certifies `top.built.orbit-space.proof`: parts (a), (b), (c). -/
theorem orbit_space :
    (∀ U : Set X, IsOpen U → IsOpen (q G '' U)) ∧
    (T2Space (Orbits G X) ↔ IsClosed (E G X)) ∧
    (Finite G → T2Space X → T2Space (Orbits G X)) :=
  ⟨fun _ hU => isOpen_image G hc hU,
    ⟨fun _ => isClosed_of_hausdorff G, hausdorff_of_isClosed G hc⟩,
    fun _ _ => hausdorff_of_isClosed G hc (isClosed_of_finite G hc)⟩

end Arche.Lessons.First.W4Topology.OrbitSpaces
