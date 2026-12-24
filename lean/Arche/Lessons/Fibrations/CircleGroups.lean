import Arche.Lessons.Fibrations.Spheres

/-! Spaces whose fundamental group is infinite cyclic with a given loop as a generator: the
deformation onto a circle, and the change of the base point along a movement of the loop.
Used in top.fibrations.linked.proof. -/

namespace Arche.Lessons.Fibrations.CircleGroups
open Set Topology Spheres
open scoped unitInterval CategoryTheory
noncomputable section

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The class of a loop. -/
abbrev cls (γ : Path x x) : FundamentalGroup X x := .of (.mk γ)

lemma cls_eq {γ δ : Path x x} : cls γ = cls δ ↔ γ.Homotopic δ :=
  ⟨fun h => Quotient.exact (congrArg FundamentalGroup.toPath h),
    fun h => congrArg FundamentalGroup.fromPath (Quotient.sound h)⟩

lemma cls_surj (g : FundamentalGroup X x) : ∃ γ, g = cls γ := by
  obtain ⟨γ, h⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  exact ⟨γ, congrArg FundamentalGroup.fromPath h.symm⟩

lemma cls_one : (1 : FundamentalGroup X x) = cls (.refl x) := rfl

/-- The class of `γ` generates the fundamental group, and all its powers are different. -/
def Generates (γ : Path x x) : Prop :=
  (∀ g : FundamentalGroup X x, ∃ k : ℤ, g = cls γ ^ k) ∧ ∀ k : ℤ, cls γ ^ k = 1 → k = 0

theorem Generates.iso {γ : Path x x} (h : Generates γ) :
    Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ) := by
  refine ⟨(MulEquiv.ofBijective (zpowersHom _ (cls γ)) ⟨?_, fun g => ?_⟩).symm⟩
  · rw [injective_iff_map_eq_one]
    intro k hk
    rw [zpowersHom_apply] at hk
    exact Multiplicative.toAdd.injective (h.2 _ hk)
  · obtain ⟨k, rfl⟩ := h.1 g
    exact ⟨Multiplicative.ofAdd k, by rw [zpowersHom_apply]; rfl⟩

theorem Generates.cast {γ : Path x x} (h : Generates γ) {y : X} (e : y = x) :
    Generates (γ.cast e e) := by
  subst e
  exact h

/-- If a space can be pushed onto a circle in it, with the points of the circle held fixed, one
passage through the circle generates its fundamental group. -/
theorem core (i : C(A, X)) (r : C(X, A)) (hr : ∀ a, r (i a) = a) (R : C(I × X, X))
    (R0 : ∀ x, R (0, x) = x) (R1 : ∀ x, R (1, x) = i (r x)) (Ri : ∀ t a, R (t, i a) = i a) :
    Generates (once.map i.continuous) := by
  have hm (α : Path (0 : A) 0) : FundamentalGroup.map i 0 (cls α) = cls (α.map i.continuous) := rfl
  constructor
  · intro g
    obtain ⟨γ, rfl⟩ := cls_surj g
    let α : Path (0 : A) 0 := (γ.map r.continuous).cast (hr 0).symm (hr 0).symm
    have h : γ.Homotopic (α.map i.continuous) := ⟨{
      toFun := fun z => R (z.1, γ z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun s => R0 _
      map_one_left := fun s => R1 _
      prop' := by
        rintro t s (rfl | hs)
        · change R (t, γ 0) = γ 0
          rw [γ.source, Ri]
        · obtain rfl : s = 1 := hs
          change R (t, γ 1) = γ 1
          rw [γ.target, Ri] }⟩
    obtain ⟨k, hk⟩ := once_generates (cls α)
    refine ⟨k, ?_⟩
    rw [cls_eq.2 h, ← hm, ← hm, hk, map_zpow]
  · intro k hk
    apply once_infinite
    obtain ⟨α, hα⟩ := cls_surj (cls once ^ k)
    rw [← hm, ← map_zpow, hα, hm, cls_one, cls_eq] at hk
    have h := (hk.map r).pathCast (hr 0).symm (hr 0).symm
    change cls once ^ k = 1
    rw [hα, cls_one, cls_eq]
    convert! h using 1
    · ext t; exact (hr _).symm
    · ext t; exact (hr _).symm

/-- A movement of a loop carries the first class to the last one, by the isomorphism of the
groups that belongs to the path of the base point. -/
lemma moved {f g : C(A, X)} (F : f.Homotopy g) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (F.evalAt 0) (cls (once.map f.continuous)) =
      cls (once.map g.continuous) := by
  let v : FundamentalGroupoid.mk (f 0) ⟶ FundamentalGroupoid.mk (g 0) :=
    Path.Homotopic.Quotient.mk (F.evalAt 0)
  let a : FundamentalGroupoid.mk (f 0) ⟶ FundamentalGroupoid.mk (f 0) :=
    Path.Homotopic.Quotient.mk (once.map f.continuous)
  let b : FundamentalGroupoid.mk (g 0) ⟶ FundamentalGroupoid.mk (g 0) :=
    Path.Homotopic.Quotient.mk (once.map g.continuous)
  have h : a ≫ v = v ≫ b := Quotient.sound (Path.Homotopic.map_trans_evalAt F once)
  ext
  change CategoryTheory.Groupoid.inv v ≫ a ≫ v = b
  rw [h, ← CategoryTheory.Category.assoc, CategoryTheory.Groupoid.inv_comp,
    CategoryTheory.Category.id_comp]

theorem Generates.move {f g : C(A, X)} (F : f.Homotopy g)
    (h : Generates (once.map g.continuous)) : Generates (once.map f.continuous) := by
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (F.evalAt 0)
  have e : φ (cls (once.map f.continuous)) = cls (once.map g.continuous) := moved F
  constructor
  · intro a
    obtain ⟨k, hk⟩ := h.1 (φ a)
    exact ⟨k, φ.injective (by rw [hk, map_zpow, e])⟩
  · intro k hk
    apply h.2
    rw [← e, ← map_zpow, hk, map_one]

/-- A generator cannot be contracted, even if its base point may move. -/
theorem Generates.essential {f : C(A, X)} (h : Generates (once.map f.continuous)) :
    ¬ f.Nullhomotopic := by
  rintro ⟨c, ⟨F⟩⟩
  have e := moved F
  have r : cls (once.map (ContinuousMap.const A c).continuous) = 1 := rfl
  rw [r, map_eq_one_iff _ (MulEquiv.injective _)] at e
  exact one_ne_zero (h.2 1 (by rw [e, one_zpow]))

end
end Arche.Lessons.Fibrations.CircleGroups
