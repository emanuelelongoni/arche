import Arche.Lessons.Degree.HairyBallDegree
import Mathlib.Analysis.Normed.Group.BallSphere

namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Sphere

open Metric Arche.Lessons.Degree.HairyBallDegree
open scoped RealInnerProductSpace

noncomputable abbrev S (m : ℕ) := sphere (0 : V m) 1

/-- Project f(x) to the tangent space. Vanishing of this projection would make
the two unit vectors equal or opposite. -/
lemma even_case {m : ℕ} (hm : 2 ≤ m) (he : Even m) (f : S m → S m)
    (hf : Continuous f) : ∃ x, f x = x ∨ f x = -x := by
  by_contra! h
  let v : S m → V m := fun x => (f x).val - ⟪(f x).val, x.val⟫ • x.val
  apply (Nat.not_even_iff_odd.mpr ((hairy_ball m (by omega)).mp ?_)) he
  refine ⟨v, ?_, fun x => ⟨?_, ?_⟩⟩
  · unfold v
    fun_prop
  · unfold v
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  · intro hz
    have e := sub_eq_zero.mp hz
    have ha : |⟪(f x).val, x.val⟫| = 1 := by
      have hn := congrArg norm e
      simpa [norm_smul] using hn.symm
    rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp ha with h1 | h1
    · exact (h x).1 (Subtype.ext (by simpa [h1] using e))
    · apply (h x).2
      apply Subtype.ext
      change (f x).val = -x.val
      simpa [h1] using e

/-- Normalize a nowhere-zero tangent field on an odd sphere. -/
lemma odd_case {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) :
    ∃ f : S m → S m, Continuous f ∧ ∀ x, f x ≠ x ∧ f x ≠ -x := by
  obtain ⟨v,hv,ht⟩ := (hairy_ball m hm).mpr ho
  obtain ⟨w,hw,h⟩ := radial v hv ht
  have mem (x : S m) : w x.val ∈ sphere (0 : V m) 1 := by
    rw [mem_sphere, dist_zero_right, (h x.val).2]
    simp
  refine ⟨fun x => ⟨_, mem x⟩, (hw.comp continuous_subtypeVal).subtype_mk _, fun x => ?_⟩
  have e := (h x.val).1
  constructor
  · intro hx
    have he : w x.val = x.val := congrArg Subtype.val hx
    rw [he, real_inner_self_eq_norm_sq] at e
    simp at e
  · intro hx
    have he : w x.val = -x.val := congrArg Subtype.val hx
    rw [he, inner_neg_left, real_inner_self_eq_norm_sq] at e
    simp at e

theorem certificate :
    (∀ m : ℕ, 2 ≤ m → Even m → ∀ f : S m → S m, Continuous f →
      ∃ x, f x = x ∨ f x = -x) ∧
    (∀ m : ℕ, 1 ≤ m → Odd m → ∃ f : S m → S m, Continuous f ∧
      ∀ x, f x ≠ x ∧ f x ≠ -x) :=
  ⟨fun _ => even_case, fun _ => odd_case⟩

end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Sphere
