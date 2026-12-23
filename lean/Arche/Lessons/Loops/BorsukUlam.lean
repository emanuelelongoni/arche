import Mathlib
import Arche.Lessons.Loops.Degree
noncomputable section
namespace Arche.Lessons.Loops.BorsukUlam
open Degree
abbrev S := {p : ℂ × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

def opp (x : S) : S := ⟨-x.val, by simpa using x.property⟩
@[fun_prop] lemma copp : Continuous opp := by unfold opp; fun_prop
@[simp] lemma twice (x : S) : opp (opp x) = x := Subtype.ext (neg_neg _)

def cap (d : Disc) : S := ⟨(d.val, Real.sqrt (1 - ‖d.val‖ ^ 2)), by
  change ‖d.val‖ ^ 2 + Real.sqrt _ ^ 2 = 1
  rw [Real.sq_sqrt (by nlinarith [d.property, norm_nonneg d.val])]
  ring⟩
@[fun_prop] lemma ccap : Continuous cap := by unfold cap; fun_prop
@[fun_prop] lemma cb : Continuous boundary := by unfold boundary; fun_prop
lemma rim (z : Circle) : cap (boundary (-z)) = opp (cap (boundary z)) := by
  apply Subtype.ext
  simp [cap, boundary, opp]

def direction (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by change _ ∈ Metric.sphere (0 : ℂ) 1; simp [h]⟩

/-- top.loops.borsuk-ulam.proof -/
theorem antipodes (f : S → ℂ) (hf : Continuous f) : ∃ x, f x = f (opp x) := by
  by_contra! h
  let d (x : S) := f x - f (opp x)
  have nz (x) : d x ≠ 0 := sub_ne_zero.mpr (h x)
  let g (x) := direction (d x) (nz x)
  have cg : Continuous g := by
    have cd : Continuous d := by unfold d; fun_prop
    exact Continuous.subtype_mk (cd.div (by fun_prop) (by simp [nz])) _
  have odd (x) : g (opp x) = -g x := by
    apply Subtype.ext
    have hd : d (opp x) = -d x := by simp [d]
    change d (opp x) / _ = -(d x / (‖d x‖ : ℂ))
    rw [hd, norm_neg, neg_div]
  let u : C(Circle,Circle) := ⟨fun z => g (cap (boundary z)), by fun_prop⟩
  have ho := odd_degree u (fun z => by simp [u, rim, odd])
  have hz := (extension_iff u).mp ⟨⟨g ∘ cap, cg.comp ccap⟩, fun _ => rfl⟩
  rw [hz] at ho
  exact (by decide : ¬ Odd (0 : ℤ)) ho

end Arche.Lessons.Loops.BorsukUlam
