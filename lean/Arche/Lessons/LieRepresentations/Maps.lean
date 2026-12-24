import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Complex.Basic

/-! Small tools for maps between representations: bijective maps, quotients, and the
lemma of Schur for a map that is not zero. -/
set_option linter.unusedSectionVars false
namespace Arche.Lessons.LieRepresentations.Maps
variable {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

variable (L) in
/-- The action zero of L on ℂ. -/
abbrev zeroRing : LieRingModule L ℂ where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero _).symm
  lie_add _ _ _ := (add_zero _).symm
  leibniz_lie _ _ _ := (add_zero _).symm
variable (L) in
lemma zeroModule : letI := zeroRing L; LieModule ℂ L ℂ :=
  letI := zeroRing L
  { smul_lie := fun _ _ _ => (smul_zero _).symm
    lie_smul := fun _ _ _ => (smul_zero _).symm }

/-- A bijective map of representations is an isomorphism. -/
noncomputable def equivOf (T : V →ₗ⁅ℂ,L⁆ W) (b : Function.Bijective T) : V ≃ₗ⁅ℂ,L⁆ W :=
  { T, LinearEquiv.ofBijective (T : V →ₗ[ℂ] W) b with
    map_lie' := T.map_lie' }

lemma equivOf_apply (T : V →ₗ⁅ℂ,L⁆ W) (b) (x : V) : equivOf T b x = T x := rfl

/-- A surjective map with the kernel N gives an isomorphism from the quotient by N. -/
lemma quotient (T : V →ₗ⁅ℂ,L⁆ W) (N : LieSubmodule ℂ L V) (s : Function.Surjective T)
    (k : ∀ x, T x = 0 ↔ x ∈ N) : Nonempty ((V ⧸ N) ≃ₗ⁅ℂ,L⁆ W) := by
  let q : (V ⧸ N) →ₗ[ℂ] W := N.toSubmodule.liftQ (T : V →ₗ[ℂ] W) (fun x hx => (k x).mpr hx)
  have qm (x : V) : q (LieSubmodule.Quotient.mk' N x) = T x := rfl
  let Q : (V ⧸ N) →ₗ⁅ℂ,L⁆ W :=
    { q with
      map_lie' := by
        intro x y
        obtain ⟨y,rfl⟩ := LieSubmodule.Quotient.surjective_mk' N y
        change q ⁅x,LieSubmodule.Quotient.mk' N y⁆ = ⁅x,q (LieSubmodule.Quotient.mk' N y)⁆
        rw [← LieModuleHom.map_lie,qm,qm,LieModuleHom.map_lie] }
  refine ⟨equivOf Q ⟨?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨y,rfl⟩ := LieSubmodule.Quotient.surjective_mk' N y
    exact (LieSubmodule.Quotient.mk_eq_zero N).mpr ((k y).mp hy)
  · intro w
    obtain ⟨x,hx⟩ := s w
    exact ⟨LieSubmodule.Quotient.mk' N x,hx⟩

/-- An injective map is an isomorphism with a subspace N that is its image. -/
lemma image (T : V →ₗ⁅ℂ,L⁆ W) (N : LieSubmodule ℂ L W) (i : Function.Injective T)
    (r : ∀ y, y ∈ N ↔ ∃ x, T x = y) : Nonempty (V ≃ₗ⁅ℂ,L⁆ N) := by
  let Q : V →ₗ⁅ℂ,L⁆ N :=
    { (T : V →ₗ[ℂ] W).codRestrict N.toSubmodule (fun x => (r _).mpr ⟨x,rfl⟩) with
      map_lie' := by
        intro x y
        exact Subtype.ext (T.map_lie x y) }
  refine ⟨equivOf Q ⟨fun x y h => i (congrArg Subtype.val h),fun y => ?_⟩⟩
  obtain ⟨x,hx⟩ := (r y).mp y.property
  exact ⟨x,Subtype.ext hx⟩

/-- A map from an irreducible representation is 0 or injective. -/
lemma injective_of_ne [LieModule.IsIrreducible ℂ L V] (T : V →ₗ⁅ℂ,L⁆ W) {x : V} (h : T x ≠ 0) :
    Function.Injective T := by
  rw [← LieModuleHom.ker_eq_bot]
  rcases eq_bot_or_eq_top T.ker with c | t
  · exact c
  have m : x ∈ T.ker := by rw [t]; trivial
  exact (h (LieModuleHom.mem_ker.mp m)).elim

/-- A map into an irreducible representation is 0 or surjective. -/
lemma surjective_of_ne [LieModule.IsIrreducible ℂ L W] (T : V →ₗ⁅ℂ,L⁆ W) {x : V} (h : T x ≠ 0) :
    Function.Surjective T := by
  rw [← LieModuleHom.range_eq_top]
  rcases eq_bot_or_eq_top T.range with c | t
  swap
  · exact t
  have m : T x ∈ T.range := ⟨x,rfl⟩
  rw [c] at m
  exact (h ((LieSubmodule.mem_bot _).mp m)).elim

/-- An algebra that is spanned by brackets and has no ideals except 0 and itself
has no solvable ideal except 0. -/
lemma no_solvable (perfect : ⁅(⊤ : LieIdeal ℂ L),(⊤ : LieIdeal ℂ L)⁆ = ⊤)
    (simple : ∀ I : LieIdeal ℂ L, I ≠ ⊥ → I = ⊤) (I : LieIdeal ℂ L)
    (hI : LieAlgebra.IsSolvable I) : I = ⊥ := by
  by_contra ne
  obtain rfl := simple I ne
  have all (k : ℕ) : LieAlgebra.derivedSeriesOfIdeal ℂ L k ⊤ = ⊤ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [LieAlgebra.derivedSeriesOfIdeal_succ,ih,perfect]
  obtain ⟨k,hk⟩ := LieAlgebra.IsSolvable.solvable ℂ (⊤ : LieIdeal ℂ L)
  rw [LieIdeal.derivedSeries_eq_bot_iff,all] at hk
  exact ne hk

/-- Irreducibility passes along an isomorphism. -/
lemma irreducible_of_equiv [LieModule.IsIrreducible ℂ L V] (T : V ≃ₗ⁅ℂ,L⁆ W) :
    LieModule.IsIrreducible ℂ L W :=
  (LieSubmodule.orderIsoMapComap T).symm.isSimpleOrder

/-- An invariant subspace N ≠ 0 of an irreducible subspace W is W. -/
lemma eq_of_le {N W : LieSubmodule ℂ L V} [LieModule.IsIrreducible ℂ L W] (le : N ≤ W)
    (ne : N ≠ ⊥) : N = W := by
  apply le_antisymm le
  rcases eq_bot_or_eq_top (N.comap W.incl) with q | q
  · exact (ne ((LieSubmodule.eq_bot_iff N).mpr fun x hx => by
      have m : (⟨x,le hx⟩ : W) ∈ N.comap W.incl := hx
      rw [q] at m
      exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp m))).elim
  · intro x hx
    have m : (⟨x,hx⟩ : W) ∈ N.comap W.incl := by rw [q]; trivial
    exact m

end Arche.Lessons.LieRepresentations.Maps
