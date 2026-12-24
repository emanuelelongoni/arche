import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check02

universe u

/-- The three statements that hold, for every ring and all two-sided ideals `I`, `J`
with `R = I ⊕ J` and `1 = e + f`. -/
theorem holds (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (_hsup : I ⊔ J = ⊤) (hinf : I ⊓ J = ⊥) (e f : R) (he : e ∈ I) (hf : f ∈ J)
    (hef : 1 = e + f) :
    (∀ r : R, e * r = r * e) ∧ (∀ r : R, r ∈ J ↔ r * e = 0) ∧ (∀ x ∈ I, x * e = x) := by
  have zero : ∀ z : R, z ∈ I → z ∈ J → z = 0 := by
    intro z hzI hzJ
    have : z ∈ I ⊓ J := ⟨hzI, hzJ⟩
    rwa [hinf, Ideal.mem_bot] at this
  have right (r : R) : r = r * e + r * f := by rw [← mul_add, ← hef, mul_one]
  have left (r : R) : r = e * r + f * r := by rw [← add_mul, ← hef, one_mul]
  refine ⟨fun r => ?_, fun r => ⟨fun hr => ?_, fun hr => ?_⟩, fun x hx => ?_⟩
  · have h : e * r - r * e = r * f - f * r := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (r * f), ← right r]
      exact (left r).symm
    refine sub_eq_zero.mp (zero _ ?_ ?_)
    · exact I.sub_mem (I.mul_mem_right r he) (I.mul_mem_left r he)
    · rw [h]
      exact J.sub_mem (J.mul_mem_left r hf) (J.mul_mem_right r hf)
  · exact zero _ (I.mul_mem_left r he) (J.mul_mem_right e hr)
  · have h := right r
    rw [hr, zero_add] at h
    rw [h]
    exact J.mul_mem_left r hf
  · have hxf : x * f = 0 := zero _ (I.mul_mem_right f hx) (J.mul_mem_left x hf)
    have h := right x
    rw [hxf, add_zero] at h
    exact h.symm

/-- `e ≠ 0` can fail: `ℤ = 0 ⊕ ℤ`, with `1 = 0 + 1`. -/
theorem identity_part_can_be_zero :
    ∃ (I J : Ideal ℤ), I.IsTwoSided ∧ J.IsTwoSided ∧ I = ⊥ ∧ J = ⊤ ∧
      I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ ∧ (0 : ℤ) ∈ I ∧ (1 : ℤ) ∈ J ∧ (1 : ℤ) = 0 + 1 :=
  ⟨⊥, ⊤, inferInstance, inferInstance, rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩

/-- `I` can contain idempotents other than `0` and `e`: in `ℤ/30`, with `I` the even classes,
`J = {0, 15}` and `1 = 16 + 15`, the element `6` of `I` is its own square. -/
theorem another_idempotent :
    ∃ (I J : Ideal (ZMod 30)), I.IsTwoSided ∧ J.IsTwoSided ∧
      (∀ x, x ∈ I ↔ ∃ k, x = 2 * k) ∧ (∀ x, x ∈ J ↔ x = 0 ∨ x = 15) ∧
      I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ ∧ (16 : ZMod 30) ∈ I ∧ (15 : ZMod 30) ∈ J ∧
      (1 : ZMod 30) = 16 + 15 ∧
      (6 : ZMod 30) ∈ I ∧ (6 : ZMod 30) * 6 = 6 ∧ (6 : ZMod 30) ≠ 0 ∧ (6 : ZMod 30) ≠ 16 := by
  have memI (x : ZMod 30) : x ∈ Ideal.span ({2} : Set (ZMod 30)) ↔ ∃ a, a * 2 = x :=
    Ideal.mem_span_singleton'
  have memJ (x : ZMod 30) : x ∈ Ideal.span ({15} : Set (ZMod 30)) ↔ ∃ a, a * 15 = x :=
    Ideal.mem_span_singleton'
  have h16 : (16 : ZMod 30) ∈ Ideal.span ({2} : Set (ZMod 30)) := (memI _).mpr (by decide)
  have h15 : (15 : ZMod 30) ∈ Ideal.span ({15} : Set (ZMod 30)) := (memJ _).mpr (by decide)
  have one : (1 : ZMod 30) = 16 + 15 := by decide
  refine ⟨Ideal.span {2}, Ideal.span {15}, inferInstance, inferInstance, ?_, ?_, ?_, ?_,
    h16, h15, one, (memI _).mpr (by decide), by decide, by decide, by decide⟩
  · intro x
    rw [memI]
    exact exists_congr fun a => by rw [mul_comm, eq_comm]
  · intro x
    rw [memJ]
    revert x
    decide
  · rw [Ideal.eq_top_iff_one, one]
    exact Submodule.add_mem_sup h16 h15
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨hI, hJ⟩ := Submodule.mem_inf.mp hx
    rw [memI] at hI
    rw [memJ] at hJ
    rw [Ideal.mem_bot]
    have key : ∀ y : ZMod 30, (∃ a, a * 2 = y) → (∃ a, a * 15 = y) → y = 0 := by decide
    exact key x hI hJ

/-- The first, second and fifth statements hold for all rings and all such ideals; the third
and the fourth, read as statements about all of them, are false. -/
theorem certificate :
    (∀ (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → ∀ e f : R, e ∈ I → f ∈ J → 1 = e + f →
        (∀ r : R, e * r = r * e) ∧ (∀ r : R, r ∈ J ↔ r * e = 0) ∧ (∀ x ∈ I, x * e = x)) ∧
    (¬ ∀ (R : Type) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → ∀ e f : R, e ∈ I → f ∈ J → 1 = e + f → e ≠ 0) ∧
    (¬ ∀ (R : Type) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → ∀ e f : R, e ∈ I → f ∈ J → 1 = e + f →
        ∀ g ∈ I, g * g = g → g = 0 ∨ g = e) := by
  refine ⟨fun R _ I J _ _ hsup hinf e f he hf hef => holds R I J hsup hinf e f he hf hef,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨I, J, _, _, _, _, hsup, hinf, h0, h1, hef⟩ := identity_part_can_be_zero
    exact h ℤ I J hsup hinf 0 1 h0 h1 hef rfl
  · obtain ⟨I, J, _, _, _, _, hsup, hinf, he, hf, hef, hg, hgg, hg0, hge⟩ :=
      another_idempotent
    exact (h (ZMod 30) I J hsup hinf 16 15 he hf hef 6 hg hgg).elim hg0 hge

end Arche.Developments.RingSplittingIdempotentOneElement.Check02
