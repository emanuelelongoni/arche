import Mathlib

namespace Arche.Lessons.Coverings.NielsenSchreier
open Set Topology QuotientGroup
open scoped unitInterval
noncomputable section
variable {G B : Type*} [Group G] (H : Subgroup G)

abbrev Vertex := Quotient (rightRel H)
def vertex (g : G) : Vertex H := Quotient.mk _ g

-- An edge is determined by the right coset of its origin and the letter.
def target (b : B → G) (i : B) : Vertex H → Vertex H :=
  Quotient.map (· * b i) (by
    intro g k h
    apply rightRel_apply.mpr
    simpa [mul_assoc] using (rightRel_apply (s := H) (x := g) (y := k)).mp h)

/-- grp.free.nielsen-schreier.proof-coverings-of-graphs step 2.
The edge above Hg labelled i ends at Hg bᵢ, independently of the representative. -/
theorem incidence (b : B → G) (i : B) (g k : G) :
    (vertex H g = vertex H k ↔ ∃ h : H, h.val * k = g) ∧
    target H b i (vertex H g) = vertex H (g * b i) := by
  exact ⟨Quotient.eq, rfl⟩

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
abbrev Delta (X : Type*) [MulAction G X] := Quotient (MulAction.orbitRel H X)
abbrev q (x : X) : Delta H X := Quotient.mk _ x

/-- grp.free.nielsen-schreier.proof-coverings-of-graphs step 2.
Restrict the separated neighbourhoods of the unfolded tree to the subgroup. -/
theorem restrictAction
    (sep : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1) :
    IsQuotientCoveringMap (q H : X → Delta H X) H := by
  refine { toIsQuotientMap := isQuotientMap_quotient_mk'
           toContinuousConstSMul := ⟨fun g => continuous_const_smul g.val⟩
           apply_eq_iff_mem_orbit := Quotient.eq
           disjoint := ?_ }
  intro x
  obtain ⟨U,hu,h⟩ := sep x
  exact ⟨U,hu,fun g hg => Subtype.ext (h g.val hg)⟩

-- Characteristic maps descend to the cosets without choosing representatives.
variable (edge : G → B → I → X)
    (equiv : ∀ h g i t, edge (h*g) i t = h • edge g i t)
omit [TopologicalSpace X] [ContinuousConstSMul G X] in
include equiv in
lemma descend (i : B) : ∃ f : Vertex H → I → Delta H X,
    ∀ g t, f (vertex H g) t = q H (edge g i t) := by
  refine ⟨Quotient.lift (fun g t => q H (edge g i t)) ?_,fun _ _ => rfl⟩
  intro g k h
  obtain ⟨u,hu⟩ := (incidence H (fun _ : B => (1 : G)) i g k).1.mp (Quotient.sound h)
  subst g
  funext t
  exact Quotient.sound (show ∃ a : H, a • edge k i t = edge (u.val*k) i t from
    ⟨u,(equiv u.val k i t).symm⟩)

omit [ContinuousConstSMul G X] in
/-- grp.free.nielsen-schreier.proof-coverings-of-graphs step 2.
The quotient topology is precisely the interval test on the coset edges. -/
theorem quotientTopology
    (weak : ∀ U : Set X, IsOpen U ↔ ∀ g i, IsOpen (edge g i ⁻¹' U))
    (f : Vertex H → B → I → Delta H X)
    (fac : ∀ g i t, f (vertex H g) i t = q H (edge g i t)) (U : Set (Delta H X)) :
    IsOpen U ↔ ∀ v i, IsOpen (f v i ⁻¹' U) := by
  have mq : IsQuotientMap (q H : X → Delta H X) := isQuotientMap_quotient_mk'
  rw [← mq.isOpen_preimage,weak]
  have eq (g i) : f (vertex H g) i = q H ∘ edge g i := funext (fac g i)
  constructor
  · intro h v i
    induction v using Quotient.inductionOn with
    | _ g => rw [show Quotient.mk _ g = vertex H g from rfl,eq]; exact h g i
  · intro h g i
    specialize h (vertex H g) i
    rw [eq] at h
    exact h

/-- grp.free.nielsen-schreier.proof-coverings-of-graphs step 2, conditional on
the unfolded tree and the graph basis for its quotient. -/
theorem free [SimplyConnectedSpace X] (x : X)
    (sep : ∀ y : X, ∃ U ∈ 𝓝 y, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1)
    {S : Type*} (basis : (FundamentalGroup (Delta H X) (q H x))ᵐᵒᵖ ≃* FreeGroup S) :
    Nonempty (FreeGroupBasis S H) ∧ IsFreeGroup H := by
  let c := restrictAction H sep
  let iso := c.fundamentalGroupEquiv (x := q H x) ⟨x,rfl⟩
  let repr := ((MulEquiv.opOp H).trans (MulEquiv.op iso).symm).trans basis
  let b := FreeGroupBasis.ofRepr repr
  exact ⟨⟨b⟩,b.isFreeGroup⟩

/-- grp.free.nielsen-schreier.proof-coverings-of-graphs step 3.
Use integers so the empty alphabet also gives the correct formula. -/
theorem counts [H.FiniteIndex] [Finite B] (r : ℕ)
    (rank : (r : ℤ) = Nat.card (Vertex H × B) - (Nat.card (Vertex H) : ℤ) + 1) :
    Nat.card (Vertex H) = H.index ∧ Nat.card (Vertex H × B) = H.index * Nat.card B ∧
      (r : ℤ) = H.index * ((Nat.card B : ℤ) - 1) + 1 := by
  have k : Nat.card (Vertex H) = H.index :=
    Nat.card_congr (quotientRightRelEquivQuotientLeftRel H)
  rw [Nat.card_prod,k,Nat.cast_mul] at rank
  exact ⟨k,by rw [Nat.card_prod,k],by rw [rank]; ring⟩
end
end Arche.Lessons.Coverings.NielsenSchreier
