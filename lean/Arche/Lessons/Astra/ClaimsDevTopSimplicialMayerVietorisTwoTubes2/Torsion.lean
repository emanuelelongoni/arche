import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Torsion
theorem seven {H : Type*} [AddCommGroup H] (e : H ≃+ ZMod 2)
    (w : H) (gen : ∀ x, ∃ n : ℤ, n • w = x) :
    7 • w = w ∧ w ≠ 0 ∧ 2 • w = 0 ∧ 7 • w ≠ 2 • w := by
  have ne : w ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := gen (e.symm 1)
    rw [h,smul_zero] at hn
    have eq := congrArg e hn
    simp at eq
  have two : 2 • w = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero]
    exact (show ∀ a : ZMod 2, 2 • a = 0 by decide) _
  have s : 7 • w = w := by
    rw [show 7 = 3 * 2 + 1 by decide,add_smul,mul_smul,two,smul_zero,one_smul,zero_add]
  exact ⟨s,ne,two,by rwa [s,two]⟩

-- Apply the calculation after extending coefficients. No injectivity
-- assumption on the coefficient maps or nonboundary hypothesis is needed.
theorem half {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W]
    (i : C →+ U) (j : D →+ V) (d : C →+ D) (b : U →ₗ[ℚ] V) (a : V →ₗ[ℚ] W)
    (comm : ∀ c, b (i c) = j (d c)) (chain : ∀ u, a (b u) = 0)
    (c : C) (w : D) (h : d c = 2 • w) :
    b ((1/2 : ℚ) • i c) = j w ∧ b (i c) = 2 • j w ∧ a (j w) = 0 := by
  have he : b (i c) = 2 • j w := by rw [comm,h,map_nsmul]
  have hr : b ((1/2 : ℚ) • i c) = j w := by
    rw [map_smul,he,← Nat.cast_smul_eq_nsmul ℚ,smul_smul]
    norm_num
  exact ⟨hr,he,hr ▸ chain _⟩
end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Torsion
