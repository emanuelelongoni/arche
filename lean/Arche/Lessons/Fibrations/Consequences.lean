import Arche.Lessons.Fibrations.CoveringGroups

/-! Consequences of the exact sequence that the atoms use several times: where a neighbour in the
sequence is trivial, a map is injective or surjective. Also homotopy groups of homeomorphic
spaces and of the circle. -/

namespace Arche.Lessons.Fibrations.Consequences
open Set Topology Shared Boundary Sequence
open scoped unitInterval Topology.Homotopy
noncomputable section

section Exact
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {e : E}

/-- The map `i_*` as a homomorphism. -/
def inclHom (p : E → B) (e : E) (n : ℕ) :
    π_ (n + 1) (Fibre p e) (pt p e) →* π_ (n + 1) E e :=
  HomotopyGroup.mapHom ⟨Subtype.val, continuous_subtypeVal⟩ rfl

/-- The map `p_*` as a homomorphism. -/
def projHom (hp : Continuous p) (e : E) (n : ℕ) : π_ (n + 1) E e →* π_ (n + 1) B (p e) :=
  HomotopyGroup.mapHom ⟨p, hp⟩ rfl

/-- The map `∂` as a homomorphism, from dimension two on. -/
def boundaryHom (hp : LiftsCubes p) (e : E) (n : ℕ) :
    π_ (n + 2) B (p e) →* π_ (n + 1) (Fibre p e) (pt p e) :=
  MonoidHom.mk' (boundary hp e (n + 1)) (boundary_mul hp)

theorem incl_surjective (hp : LiftsCubes p) (n : ℕ) [Subsingleton (π_ n B (p e))] :
    Function.Surjective (incl p e n) := fun x => (exact_total hp x).1 (Subsingleton.elim _ _)

theorem incl_injective (hp : LiftsCubes p) (n : ℕ) [Subsingleton (π_ (n + 2) B (p e))] :
    Function.Injective (incl p e (n + 1)) := by
  refine (injective_iff_map_eq_one (inclHom p e n)).2 fun z hz => ?_
  obtain ⟨y, rfl⟩ := (exact_fibre hp z).1 hz
  exact (congrArg _ (Subsingleton.elim y 1)).trans (map_one (boundaryHom hp e n))

theorem proj_injective (hp : LiftsCubes p) (n : ℕ)
    [Subsingleton (π_ (n + 1) (Fibre p e) (pt p e))] :
    Function.Injective (proj hp.continuous e (n + 1)) := by
  refine (injective_iff_map_eq_one (projHom hp.continuous e n)).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (exact_total hp x).1 hx
  exact (congrArg _ (Subsingleton.elim y 1)).trans (map_one (inclHom p e n))

theorem proj_surjective (hp : LiftsCubes p) (n : ℕ) [Subsingleton (π_ n (Fibre p e) (pt p e))] :
    Function.Surjective (proj hp.continuous e (n + 1)) :=
  fun y => (exact_base hp y).1 (Subsingleton.elim _ _)

theorem boundary_injective (hp : LiftsCubes p) (n : ℕ) [Subsingleton (π_ (n + 2) E e)] :
    Function.Injective (boundary hp e (n + 1)) := by
  refine (injective_iff_map_eq_one (boundaryHom hp e n)).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := (exact_base hp y).1 hy
  exact (congrArg _ (Subsingleton.elim x 1)).trans (map_one (projHom hp.continuous e (n + 1)))

theorem boundary_surjective (hp : LiftsCubes p) (n : ℕ) [Subsingleton (π_ n E e)] :
    Function.Surjective (boundary hp e n) :=
  fun z => (exact_fibre hp z).1 (Subsingleton.elim _ _)

end Exact

section Homeo
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism gives a bijection of the homotopy groups, also in dimension zero. -/
def homeoEquiv (h : X ≃ₜ Y) (n : ℕ) {x : X} {y : Y} (hx : h x = y) : π_ n X x ≃ π_ n Y y where
  toFun := HomotopyGroup.map ⟨h, h.continuous⟩ hx
  invFun := HomotopyGroup.map ⟨h.symm, h.symm.continuous⟩
    (show h.symm y = x by rw [← hx, h.symm_apply_apply])
  left_inv := HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ (ContinuousMap.ext h.symm_apply_apply)
  right_inv := HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ (ContinuousMap.ext h.apply_symm_apply)

/-- A homeomorphism gives an isomorphism of the homotopy groups. -/
def homeo (h : X ≃ₜ Y) (n : ℕ) {x : X} {y : Y} (hx : h x = y) :
    π_ (n + 1) X x ≃* π_ (n + 1) Y y :=
  { homeoEquiv h (n + 1) hx with map_mul' := HomotopyGroup.map_mul _ _ }

lemma homeo_cl (h : X ≃ₜ Y) (n : ℕ) {x : X} {y : Y} (hx : h x = y) (f : Ω^ (Fin (n + 1)) X x) :
    homeo h n hx (cl f) = cl (GenLoop.map ⟨h, h.continuous⟩ hx f) := rfl

theorem homeo_subsingleton (h : X ≃ₜ Y) (n : ℕ) (x : X) [Subsingleton (π_ n Y (h x))] :
    Subsingleton (π_ n X x) := (homeoEquiv h n rfl).subsingleton

/-- `π₀` of a path connected space has one element. -/
theorem zero_subsingleton [PathConnectedSpace X] (x : X) : Subsingleton (π_ 0 X x) :=
  HomotopyGroup.pi0EquivZerothHomotopy.subsingleton

/-- `π₁` of a simply connected space is trivial. -/
theorem one_subsingleton [SimplyConnectedSpace X] (x : X) : Subsingleton (π_ 1 X x) :=
  HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

theorem point_subsingleton [Subsingleton X] (n : ℕ) (x : X) : Subsingleton (π_ n X x) := by
  refine ⟨fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with
  | h f g => exact congrArg cl (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

end Homeo

/-- `π₁(S¹) ≅ ℤ` (top.coverings.examples). -/
def circleOne (z : Circle) : π_ 1 Circle z ≃* Multiplicative ℤ :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  ((homeo h.symm 0 rfl).trans HomotopyGroup.pi1MulEquivFundamentalGroup).trans
    (AddCircle.windingNumberIso (p := 1) (h.symm z))

/-- The higher groups of the circle are trivial (top.fibrations.coverings). -/
theorem circleHigher (z : Circle) (n : ℕ) : Subsingleton (π_ (n + 2) Circle z) :=
  have := CoveringGroups.torusCircle 1 ((Homeomorph.funUnique (Fin 1) Circle).symm z) n
  homeo_subsingleton (Homeomorph.funUnique (Fin 1) Circle).symm (n + 2) z

end
end Arche.Lessons.Fibrations.Consequences
