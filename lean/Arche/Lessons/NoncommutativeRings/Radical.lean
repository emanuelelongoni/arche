import Mathlib
namespace Arche.Lessons.NoncommutativeRings.Radical

open MulOpposite
universe u
variable {R : Type u} [Ring R]

def Kills (x : R) := ∀ (M : Type u) [AddCommGroup M] [Module R M]
  [IsSimpleModule R M], ∀ m : M, x • m = 0
def Left (x : R) := ∀ r : R, ∃ u, u*(1-r*x) = 1
def UnitsTest (x : R) := ∀ r s : R, IsUnit (1-r*x*s)

lemma first {x : R} (h : x ∈ Ring.jacobson R) : Left x := by
  intro r
  by_contra hn
  have proper : Ideal.span {1-r*x} ≠ (⊤ : Ideal R) := by
    intro ht
    apply hn
    exact Ideal.mem_span_singleton'.mp (show (1:R) ∈ Ideal.span {1-r*x} by rw [ht]; trivial)
  obtain ⟨I,hI,le⟩ := Ideal.exists_le_maximal _ proper
  have hx := Ring.jacobson_le_of_isMaximal I h
  have hy : 1-r*x ∈ I := le (Ideal.subset_span (by simp))
  exact hI.ne_top (I.eq_top_iff_one.mpr (by simpa using I.add_mem hy (I.mul_mem_left r hx)))

lemma second {x : R} (h : Left x) : Kills x := by
  intro M _ _ _ m
  by_contra hn
  obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hn m
  change r • x • m = m at hr
  have hz : (1-r*x) • m = 0 := by rw [sub_smul, one_smul, mul_smul, hr, sub_self]
  obtain ⟨u,hu⟩ := h r
  have hm := congrArg (u • ·) hz
  rw [← mul_smul, hu, one_smul, smul_zero] at hm
  exact hn (by rw [hm, smul_zero])

lemma third {x : R} (h : Kills x) : x ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  have : IsSimpleModule R (R ⧸ I) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI)
  have hx := h (R ⧸ I) (I.mkQ 1)
  rw [← map_smul, smul_eq_mul, mul_one] at hx
  exact (Submodule.Quotient.mk_eq_zero I).mp hx

lemma sandwich {x : R} (h : Kills x) (r s : R) : Kills (r*x*s) := by
  intro M _ _ _ m
  rw [mul_smul, mul_smul, h M, smul_zero]

lemma fifth {x : R} (h : Kills x) : UnitsTest x := by
  intro r s
  let y := r*x*s
  have hy : Kills y := sandwich h r s
  obtain ⟨u,hu⟩ := first (third hy) 1
  rw [one_mul] at hu
  have hn : Kills (-(u*y)) := by
    intro M _ _ _ m
    rw [neg_smul, mul_smul, hy M, smul_zero, neg_zero]
  obtain ⟨v,hv⟩ := first (third hn) 1
  have eq : u = 1 + u*y := sub_eq_iff_eq_add.mp (by simpa [mul_sub] using hu)
  rw [one_mul, sub_neg_eq_add, ← eq] at hv
  have e := left_inv_eq_right_inv hv hu
  rw [e] at hv
  exact ⟨⟨1-y,u,hv,hu⟩,rfl⟩

/-- ring.noncomm.radical.proof, the four tests and closure on the right. -/
theorem descriptions (x : R) :
    (x ∈ Ring.jacobson R ↔ Left x) ∧ (Left x ↔ Kills x) ∧
    (Kills x ↔ UnitsTest x) ∧ (Kills x → ∀ s, x*s ∈ Ring.jacobson R) := by
  refine ⟨⟨first, third ∘ second⟩, ⟨second, first ∘ third⟩, ⟨fifth, ?_⟩, ?_⟩
  · intro h
    apply second
    intro r
    obtain ⟨u,hu⟩ := h r 1
    rw [mul_one] at hu
    exact ⟨↑u⁻¹, by rw [← hu]; simp⟩
  · intro h s
    simpa using third (sandwich h 1 s)

/-- ring.noncomm.radical.proof, the right ideal and right module tests. -/
theorem right (x : R) : (x ∈ Ring.jacobson R ↔ op x ∈ Ring.jacobson Rᵐᵒᵖ) ∧
    (x ∈ Ring.jacobson R ↔ Kills (op x)) := by
  have test (a : R) := (descriptions a).1.trans
    ((descriptions a).2.1.trans (descriptions a).2.2.1)
  have e : UnitsTest x ↔ UnitsTest (op x) := by
    constructor
    · intro h r s
      simpa [mul_assoc] using (isUnit_op.mpr (h s.unop r.unop))
    · intro h r s
      apply isUnit_op.mp
      simpa [mul_assoc] using h (op s) (op r)
  have d := descriptions (op x)
  exact ⟨(test x).trans (e.trans (d.1.trans (d.2.1.trans d.2.2.1)).symm),
    (test x).trans (e.trans d.2.2.1.symm)⟩

/-- ring.noncomm.radical.proof: the tests on both sides and two-sided closure. -/
theorem certificate (x : R) :
    (x ∈ Ring.jacobson R ↔ Left x) ∧ (Left x ↔ Kills x) ∧
    (Kills x ↔ UnitsTest x) ∧ (Kills x → ∀ s, x*s ∈ Ring.jacobson R) ∧
    (x ∈ Ring.jacobson R ↔ op x ∈ Ring.jacobson Rᵐᵒᵖ) ∧
    (x ∈ Ring.jacobson R ↔ Kills (op x)) :=
  ⟨(descriptions x).1,(descriptions x).2.1,(descriptions x).2.2.1,
    (descriptions x).2.2.2,right x⟩
end Arche.Lessons.NoncommutativeRings.Radical
