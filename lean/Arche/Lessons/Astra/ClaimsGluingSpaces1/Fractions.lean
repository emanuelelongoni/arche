import Mathlib
namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Fractions
open Set Topology
abbrev Pos := Ioi (0:ℝ)

def same : Setoid Pos where
  r x y := ∃ q : ℚ, x.val = q*y.val
  iseqv := by
    constructor
    · intro x; exact ⟨1,by simp⟩
    · rintro x y ⟨q,e⟩
      have h : (q:ℝ) ≠ 0 := by
        intro z
        rw [z,zero_mul] at e
        exact (mem_Ioi.mp x.property).ne' e
      exact ⟨q⁻¹,by rw [Rat.cast_inv,e,inv_mul_cancel_left₀ h]⟩
    · rintro x y z ⟨p,e⟩ ⟨q,h⟩
      exact ⟨p*q,by rw [e,h,Rat.cast_mul,mul_assoc]⟩

def one : Pos := ⟨1,by simp⟩
noncomputable def root : Pos := ⟨√2,by simp⟩

theorem certificate {Y : Type*} [TopologicalSpace Y] [T1Space Y] :
    Quotient.mk same root ≠ Quotient.mk same one ∧
    ∀ f : Quotient same → Y, Continuous f → ∀ z, f z = f (Quotient.mk same one) := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := Quotient.exact h
    exact irrational_sqrt_two.ne_rat q (by simpa [one,root] using e)
  intro f hf z
  induction z using Quotient.inductionOn with
  | _ x =>
    let A := (f ∘ Quotient.mk same) ⁻¹' {f (Quotient.mk same one)}
    have hc : IsClosed A := isClosed_singleton.preimage (hf.comp isQuotientMap_quotient_mk'.continuous)
    change x ∈ A
    rw [← hc.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q,lo,hi⟩ := exists_rat_btwn (show x.val < x.val + ε by linarith)
    let y : Pos := ⟨q, (mem_Ioi.mp x.property).trans lo⟩
    refine ⟨y,?_,?_⟩
    · apply congrArg f
      exact Quotient.sound (show ∃ r : ℚ, y.val = r*one.val from ⟨q,by simp [y,one]⟩)
    · change dist x.val (q:ℝ) < ε
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith

end Arche.Lessons.Astra.ClaimsGluingSpaces1.Fractions

