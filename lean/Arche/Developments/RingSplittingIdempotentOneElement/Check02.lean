import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check02

universe u

/-- The two statements that hold, for every ring and all two-sided ideals `I`, `J`
with `R = I ⊕ J` and `1 = e + f`. -/
theorem holds (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (hinf : I ⊓ J = ⊥) (e f : R) (he : e ∈ I) (hf : f ∈ J) (hef : 1 = e + f) :
    (∀ r : R, r ∈ J ↔ r * e = 0) ∧ (∀ g ∈ I, (∀ x ∈ I, g * x = x) → g = e) := by
  have zero : ∀ z : R, z ∈ I → z ∈ J → z = 0 := by
    intro z hzI hzJ
    have : z ∈ I ⊓ J := ⟨hzI, hzJ⟩
    rwa [hinf, Ideal.mem_bot] at this
  have right (r : R) : r = r * e + r * f := by rw [← mul_add, ← hef, mul_one]
  refine ⟨fun r => ⟨fun hr => ?_, fun hr => ?_⟩, fun g hg hgx => ?_⟩
  · exact zero _ (I.mul_mem_left r he) (J.mul_mem_right e hr)
  · have h := right r
    rw [hr, zero_add] at h
    rw [h]
    exact J.mul_mem_left r hf
  · -- `ge = e`, since `e ∈ I`; and `xe = x` for every `x ∈ I`, so `ge = g`
    have hge : g * e = e := hgx e he
    have hxe : ∀ x ∈ I, x * e = x := by
      intro x hx
      have hxf : x * f = 0 := zero _ (I.mul_mem_right f hx) (J.mul_mem_left x hf)
      have h := right x
      rw [hxf, add_zero] at h
      exact h.symm
    exact (hxe g hg).symm.trans hge

/-- `e ≠ 0` can fail: `ℤ = 0 ⊕ ℤ`, with `1 = 0 + 1`. -/
theorem identity_part_can_be_zero :
    ∃ (I J : Ideal ℤ), I.IsTwoSided ∧ J.IsTwoSided ∧ I = ⊥ ∧ J = ⊤ ∧
      I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ ∧ (0 : ℤ) ∈ I ∧ (1 : ℤ) ∈ J ∧ (1 : ℤ) = 0 + 1 :=
  ⟨⊥, ⊤, inferInstance, inferInstance, rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩

/-- `I` can contain idempotents other than `0` and `e`: in `ℤ/30`, with `I` the even classes,
`J = {0, 15}` and `1 = 16 + 15`, the element `6` of `I` is its own square. It is not an identity
of `I`, since `6 * 2 ≠ 2`. -/
theorem another_idempotent :
    ∃ (I J : Ideal (ZMod 30)), I.IsTwoSided ∧ J.IsTwoSided ∧
      (∀ x, x ∈ I ↔ ∃ k, x = 2 * k) ∧ (∀ x, x ∈ J ↔ x = 0 ∨ x = 15) ∧
      I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ ∧ (16 : ZMod 30) ∈ I ∧ (15 : ZMod 30) ∈ J ∧
      (1 : ZMod 30) = 16 + 15 ∧
      (6 : ZMod 30) ∈ I ∧ (6 : ZMod 30) * 6 = 6 ∧ (6 : ZMod 30) ≠ 0 ∧ (6 : ZMod 30) ≠ 16 ∧
      (2 : ZMod 30) ∈ I ∧ (6 : ZMod 30) * 2 ≠ 2 := by
  have memI (x : ZMod 30) : x ∈ Ideal.span ({2} : Set (ZMod 30)) ↔ ∃ a, a * 2 = x :=
    Ideal.mem_span_singleton'
  have memJ (x : ZMod 30) : x ∈ Ideal.span ({15} : Set (ZMod 30)) ↔ ∃ a, a * 15 = x :=
    Ideal.mem_span_singleton'
  have h16 : (16 : ZMod 30) ∈ Ideal.span ({2} : Set (ZMod 30)) := (memI _).mpr (by decide)
  have h15 : (15 : ZMod 30) ∈ Ideal.span ({15} : Set (ZMod 30)) := (memJ _).mpr (by decide)
  have one : (1 : ZMod 30) = 16 + 15 := by decide
  refine ⟨Ideal.span {2}, Ideal.span {15}, inferInstance, inferInstance, ?_, ?_, ?_, ?_,
    h16, h15, one, (memI _).mpr (by decide), by decide, by decide, by decide,
    (memI _).mpr (by decide), by decide⟩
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

/-- The first and the fourth statement hold for all rings and all such ideals; the second and the
third, read as statements about all of them, are false. The counterexamples are those of the
explanation: `ℤ = 0 ⊕ ℤ`, and the element `6` of `ℤ/30`. The last part gives the second one in full,
with the remark that `6` is not an identity of `I`. -/
theorem certificate :
    (∀ (R : Type u) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → ∀ e f : R, e ∈ I → f ∈ J → 1 = e + f →
        (∀ r : R, r ∈ J ↔ r * e = 0) ∧ (∀ g ∈ I, (∀ x ∈ I, g * x = x) → g = e)) ∧
    (¬ ∀ (R : Type) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → ∀ e f : R, e ∈ I → f ∈ J → 1 = e + f → e ≠ 0) ∧
    (¬ ∀ (R : Type) [Ring R] (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided],
      I ⊔ J = ⊤ → I ⊓ J = ⊥ → ∀ e f : R, e ∈ I → f ∈ J → 1 = e + f →
        ∀ g ∈ I, g * g = g → g = 0 ∨ g = e) ∧
    (∃ (I J : Ideal (ZMod 30)), (∀ x, x ∈ I ↔ ∃ k, x = 2 * k) ∧ (∀ x, x ∈ J ↔ x = 0 ∨ x = 15) ∧
      I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ ∧ (16 : ZMod 30) ∈ I ∧ (15 : ZMod 30) ∈ J ∧
      (1 : ZMod 30) = 16 + 15 ∧ (6 : ZMod 30) ∈ I ∧ (6 : ZMod 30) * 6 = 6 ∧
      (6 : ZMod 30) ≠ 0 ∧ (6 : ZMod 30) ≠ 16 ∧ (2 : ZMod 30) ∈ I ∧ (6 : ZMod 30) * 2 ≠ 2) := by
  refine ⟨fun R _ I J _ _ _ hinf e f he hf hef => holds R I J hinf e f he hf hef,
    fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨I, J, _, _, _, _, hsup, hinf, h0, h1, hef⟩ := identity_part_can_be_zero
    exact h ℤ I J hsup hinf 0 1 h0 h1 hef rfl
  · obtain ⟨I, J, _, _, _, _, hsup, hinf, he, hf, hef, hg, hgg, hg0, hge, _⟩ :=
      another_idempotent
    exact (h (ZMod 30) I J hsup hinf 16 15 he hf hef 6 hg hgg).elim hg0 hge
  · obtain ⟨I, J, _, _, rest⟩ := another_idempotent
    exact ⟨I, J, rest⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Check02
