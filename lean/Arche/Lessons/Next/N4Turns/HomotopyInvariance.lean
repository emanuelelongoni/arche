import Arche.Lessons.Loops.BasePoint
import Arche.Lessons.First.W4Topology.Retracts

set_option autoImplicit false

/-!
`top.turns.homotopy-invariance`: a deformation of the space does not change the loops. Homotopies,
homotopy equivalences and deformation retracts are those of `top.homotopy.equivalence` and
`top.homotopy.deformation-retract`, already written out in `Cylinder` and `Retracts`; the map
`T_γ` is `BasePoint.transport γ`.
-/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.HomotopyInvariance

open scoped unitInterval
open Path.Homotopic.Quotient FundamentalGroup
open Arche.Lessons.Topology.Cylinder Arche.Lessons.First.W4Topology.Retracts
open Arche.Lessons.Loops.BasePoint

universe u v

/-- Simply connected in the sense of `top.loops.group`: any two points are joined by a path, and
each fundamental group has only one element. -/
def Simply (X : Type u) [TopologicalSpace X] : Prop :=
  (∀ x y : X, Joined x y) ∧ ∀ b : X, Subsingleton (FundamentalGroup X b)

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a loop. -/
def cls {a : X} (α : Path a a) : FundamentalGroup X a := fromPath (mk α)

theorem cls_surjective {a : X} (x : FundamentalGroup X a) : ∃ α : Path a a, cls α = x := by
  obtain ⟨p, hp⟩ := mk_surjective x.toPath
  exact ⟨p, congrArg fromPath hp⟩

theorem cls_eq {a : X} {α β : Path a a} : cls α = cls β ↔ α.Homotopic β :=
  ⟨fun h => Path.Homotopic.Quotient.eq.1 (congrArg toPath h),
    fun h => congrArg fromPath (Path.Homotopic.Quotient.eq.2 h)⟩

theorem map_cls (f : C(X, Y)) {a : X} (α : Path a a) :
    FundamentalGroup.map f a (cls α) = cls (α.map f.continuous) := rfl

/-- The path `γ(t) = H(a,t)` of the base point. -/
def track {f g : C(X, Y)} (H : Deformation f g) (a : X) : Path (f a) (g a) where
  toFun t := H.map (a, t)
  source' := H.start a
  target' := H.finish a

/-! ### Step 1 -/

/-- The way along the lower side of the square, and then up. -/
def lowerUp : Path ((0, 0) : I × I) (1, 1) :=
  (Path.prod Path.id (Path.refl 0)).trans (Path.prod (Path.refl 1) Path.id)

/-- The way up, and then along the upper side. -/
def upUpper : Path ((0, 0) : I × I) (1, 1) :=
  (Path.prod (Path.refl 0) Path.id).trans (Path.prod Path.id (Path.refl 1))

/-- The point that divides the segment from `x` to `y` in the unit interval. -/
def between (t x y : I) : I :=
  ⟨(1 - (t : ℝ)) * x + t * y, convex_Icc (0 : ℝ) 1 x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩

/-- Because the square is convex, two paths in it with the same ends are homotopic. -/
theorem convexSquare {x y : I × I} (p q : Path x y) : p.Homotopic q := by
  refine ⟨{ toFun := fun z => (between z.1 (p z.2).1 (q z.2).1, between z.1 (p z.2).2 (q z.2).2)
            continuous_toFun := by unfold between; fun_prop
            map_zero_left := fun s => by ext <;> simp [between]
            map_one_left := fun s => by ext <;> simp [between]
            prop' := ?_ }⟩
  rintro t s (rfl | rfl) <;> ext <;> simp [between] <;> ring

/-- Step 1: the images of the two ways under `F(s,t) = H(α(s),t)`. -/
theorem border {f g : C(X, Y)} (H : Deformation f g) {a : X} (α : Path a a) :
    ((α.map f.continuous).trans (track H a)).Homotopic
      ((track H a).trans (α.map g.continuous)) := by
  let F : C(I × I, Y) := ⟨fun z => H.map (α z.1, z.2), by fun_prop⟩
  obtain ⟨K⟩ := convexSquare lowerUp upUpper
  refine ⟨{ toFun := fun z => F (K z)
            continuous_toFun := by fun_prop
            map_zero_left := fun s => ?_
            map_one_left := fun s => ?_
            prop' := ?_ }⟩
  · have h : K (0, s) = lowerUp s := K.apply_zero s
    change F (K (0, s)) = ((α.map f.continuous).trans (track H a)) s
    rw [h, lowerUp, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact H.start _
    · exact congrArg (fun y => H.map (y, (⟨_, _⟩ : I))) α.target
  · have h : K (1, s) = upUpper s := K.apply_one s
    change F (K (1, s)) = ((track H a).trans (α.map g.continuous)) s
    rw [h, upUpper, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact congrArg (fun y => H.map (y, (⟨_, _⟩ : I))) α.source
    · exact H.finish _
  · rintro t s (rfl | rfl)
    · have h : K (t, 0) = (0, 0) := K.source t
      change F (K (t, 0)) = ((α.map f.continuous).trans (track H a)) 0
      rw [h, Path.source]
      exact (congrArg (fun y => H.map (y, 0)) α.source).trans (H.start a)
    · have h : K (t, 1) = (1, 1) := K.target t
      change F (K (t, 1)) = ((α.map f.continuous).trans (track H a)) 1
      rw [h, Path.target]
      exact (congrArg (fun y => H.map (y, 1)) α.target).trans (H.finish a)

/-- Step 1: `g_* = T_γ ∘ f_*`. -/
theorem moves {f g : C(X, Y)} (H : Deformation f g) (a : X) (x : FundamentalGroup X a) :
    FundamentalGroup.map g a x = transport (track H a) (FundamentalGroup.map f a x) := by
  obtain ⟨α, rfl⟩ := cls_surjective x
  have h := congrArg (fun z => (mk (track H a)).symm.trans z)
    (Path.Homotopic.Quotient.eq.2 (border H α))
  have h' : (mk (track H a)).symm.trans ((mk (α.map f.continuous)).trans (mk (track H a))) =
      mk (α.map g.continuous) := by
    rw [mk_trans, mk_trans] at h
    exact h.trans (cancel' _ _)
  exact congrArg fromPath h'.symm

/-! ### Step 2 -/

/-- If `h` is homotopic to the identity, then `h_*` is some `T_γ`, and so it is bijective. -/
theorem near_identity {h : C(X, X)} (H : Homotopic (ContinuousMap.id X) h) (a : X) :
    Function.Bijective (FundamentalGroup.map h a) := by
  obtain ⟨H⟩ := H
  have e : ⇑(FundamentalGroup.map h a) = transport (track H a) := by
    funext x
    obtain ⟨α, rfl⟩ := cls_surjective x
    exact moves H a _
  rw [e]
  exact (transport _).bijective

theorem homotopic_symm {f g : C(X, Y)} (h : Homotopic f g) : Homotopic g f :=
  (homotopic_iff _ _).2 ((homotopic_iff _ _).1 h).symm

/-- Step 2: `f_*` is bijective for a homotopy equivalence `f`. -/
theorem equivalence_bijective {f : C(X, Y)} (hf : IsHomotopyEquivalence f) (a : X) :
    Function.Bijective (FundamentalGroup.map f a) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  -- the product of the first two maps, and the product of the last two
  have first : Function.Bijective
      (FundamentalGroup.map g (f a) ∘ FundamentalGroup.map f a) := by
    have h := near_identity (homotopic_symm hgf) a
    have e : ⇑(FundamentalGroup.map (g.comp f) a) =
        FundamentalGroup.map g (f a) ∘ FundamentalGroup.map f a := by
      funext x
      obtain ⟨α, rfl⟩ := cls_surjective x
      rfl
    rwa [e] at h
  have last : Function.Bijective
      (FundamentalGroup.map f (g (f a)) ∘ FundamentalGroup.map g (f a)) := by
    have h := near_identity (homotopic_symm hfg) (f a)
    have e : ⇑(FundamentalGroup.map (f.comp g) (f a)) =
        FundamentalGroup.map f (g (f a)) ∘ FundamentalGroup.map g (f a) := by
      funext x
      obtain ⟨α, rfl⟩ := cls_surjective x
      rfl
    rwa [e] at h
  have mid : Function.Bijective (FundamentalGroup.map g (f a)) :=
    ⟨last.1.of_comp, first.2.of_comp⟩
  exact (Function.Bijective.of_comp_iff' mid _).1 first

/-! ### Step 3 -/

/-- Step 3: a space that is homotopy equivalent to a simply connected one is simply connected. -/
theorem simply_of_equivalence {f : C(X, Y)} (hf : IsHomotopyEquivalence f) (hX : Simply X) :
    Simply Y := by
  obtain ⟨g, hgf, hfg⟩ := id hf
  obtain ⟨K⟩ := homotopic_symm hfg
  have back (y : Y) : Joined y (f (g y)) := ⟨track K y⟩
  have conn (x y : Y) : Joined x y :=
    (back x).trans (((hX.1 (g x) (g y)).map f.continuous).trans (back y).symm)
  refine ⟨conn, fun y => ?_⟩
  -- the group at `f(a)` has one element, and so it has one at every point
  let a := g y
  have := hX.2 a
  have one : Subsingleton (FundamentalGroup Y (f a)) :=
    (equivalence_bijective hf a).2.subsingleton
  obtain ⟨p⟩ := conn (f a) y
  exact (transport p).surjective.subsingleton

/-- Certifies `top.turns.homotopy-invariance.proof`, parts (a), (b) and (c). -/
theorem homotopyInvariance :
    -- (a) `T_γ[β] = [γ̄ · β · γ]`, and `g_* = T_γ ∘ f_*`
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))
      (H : Deformation f g) (a : X),
      ∃ γ : Path (f a) (g a), (∀ t, γ t = H.map (a, t)) ∧
        ∃ T : FundamentalGroup Y (f a) ≃* FundamentalGroup Y (g a),
          (∀ β : Path (f a) (f a), T (cls β) = cls ((γ.symm.trans β).trans γ)) ∧
          ⇑(FundamentalGroup.map g a) = T ∘ FundamentalGroup.map f a) ∧
    -- (b) homotopy equivalences, and inclusions of deformation retracts
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
      IsHomotopyEquivalence f → ∀ a, Function.Bijective (FundamentalGroup.map f a)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X), IsDeformationRetract A →
      ∀ a : A, Function.Bijective (FundamentalGroup.map (inclusion A) a)) ∧
    -- (c)
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y],
      (∃ f : C(X, Y), IsHomotopyEquivalence f) → Simply X → Simply Y) := by
  refine ⟨fun X Y _ _ f g H a => ⟨track H a, fun _ => rfl, transport (track H a), fun β => ?_,
      funext fun x => moves H a x⟩,
    fun X Y _ _ f hf a => equivalence_bijective hf a,
    fun X _ A hA a => equivalence_bijective (deformation.1 X A hA) a,
    fun X Y _ _ ⟨f, hf⟩ hX => simply_of_equivalence hf hX⟩
  change fromPath ((mk _).symm.trans ((mk β).trans (mk _))) =
    fromPath (((mk _).symm.trans (mk β)).trans (mk _))
  rw [trans_assoc]

end Arche.Lessons.Next.N4Turns.HomotopyInvariance
