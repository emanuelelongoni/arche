import Mathlib
import Arche.Lessons.Loops.Degree
import Arche.Lessons.Loops.Winding
noncomputable section
namespace Arche.Lessons.Loops.Disc
open Degree FundamentalGroup
open scoped unitInterval
def inc : C(Circle,Degree.Disc) := ⟨boundary,by unfold boundary; fun_prop⟩
def base := inc 1
def blend (t : I) (x : Degree.Disc) : Degree.Disc :=
  ⟨(1-t.val) • x.val + (t.val:ℂ),by
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2),
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    nlinarith [x.property,t.property.2]⟩

lemma anchor (t) : blend t base = base := by
  apply Subtype.ext
  change (1-t.val) • (1:ℂ) + (t.val:ℂ) = 1
  simp [Complex.real_smul]

lemma contract (p : Path base base) : p.Homotopic (Path.refl base) := by
  refine ⟨{ toFun := fun s => blend s.1 (p s.2)
            continuous_toFun := by unfold blend; fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro s
    apply Subtype.ext
    simp [blend]
  · intro s
    apply Subtype.ext
    change (blend 1 (p s)).val = (1:ℂ)
    simp [blend]
  · intro t s hs
    change blend t (p s) = p s
    rcases hs with h|h
    · rw [h,p.source,anchor]
    · rw [Set.mem_singleton_iff] at h
      rw [h,p.target,anchor]

lemma trivial : Subsingleton (FundamentalGroup Degree.Disc base) := by
  constructor
  intro a b
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  exact congrArg fromPath (hp.symm.trans ((Path.Homotopic.Quotient.eq.mpr
    ((contract p).trans (contract q).symm)).trans hq))

lemma split {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A,X)) (r : C(X,A)) (hr : ∀ a, r (i a) = a) (b : A) :
    Function.LeftInverse (mapOfEq r (hr b)) (FundamentalGroup.map i b) ∧
    Function.Injective (FundamentalGroup.map i b) := by
  suffices H : Function.LeftInverse (mapOfEq r (hr b)) (FundamentalGroup.map i b) from
    ⟨H,H.injective⟩
  intro a
  have aux (g : C(A,A)) (hg : g = ContinuousMap.id A) (e : g b = b) :
      (a.toPath.map g).cast e.symm e.symm = a.toPath := by
    subst g
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    rw [← hp]
    rfl
  rw [mapOfEq_apply]
  apply congrArg fromPath
  change ((a.toPath.map i).map r).cast _ _ = a.toPath
  rw [← Path.Homotopic.Quotient.map_comp]
  exact aux _ (ContinuousMap.ext hr) (hr b)

/-- top.loops.false-injective.witness. The general correction is split. -/
theorem witness : ¬ Function.Injective (FundamentalGroup.map inc 1) := by
  intro h
  obtain ⟨x,hx⟩ := Winding.winding.1.2 0
  obtain ⟨y,hy⟩ := Winding.winding.1.2 1
  have e := h (trivial.elim (FundamentalGroup.map inc 1 x) (FundamentalGroup.map inc 1 y))
  exact zero_ne_one (hx.symm.trans ((congrArg Winding.value e).trans hy))
end Arche.Lessons.Loops.Disc

