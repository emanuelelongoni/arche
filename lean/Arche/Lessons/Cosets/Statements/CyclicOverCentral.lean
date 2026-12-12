import Mathlib

namespace Arche.Lessons.Cosets.Statements.CyclicOverCentral

open Subgroup

variable {G : Type*} [Group G]

private theorem subgroupOfCentreNormalByConjugation (N : Subgroup G) (central : N ≤ center G) :
    N.Normal where
  conj_mem z hz g := by
    rw [mem_center_iff.mp (central hz) g, mul_inv_cancel_right]
    exact hz

private theorem elementIsGeneratorPowerTimesKernel (N : Subgroup G) [N.Normal]
    (g : G) (generate : zpowers (g : G ⧸ N) = ⊤) (x : G) :
    ∃ i : ℤ, ∃ z ∈ N, x = g ^ i * z := by
  have xPow : (x : G ⧸ N) ∈ zpowers (g : G ⧸ N) := generate.symm ▸ mem_top _
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp xPow
  rw [← QuotientGroup.mk_zpow] at hi
  have hz : (g ^ i)⁻¹ * x ∈ N := QuotientGroup.eq.mp hi
  exact ⟨i, (g ^ i)⁻¹ * x, hz, (mul_inv_cancel_left _ _).symm⟩

private theorem cyclicOverCentralByPowerProducts (N : Subgroup G) [N.Normal]
    (central : N ≤ center G) (g : G) (generate : zpowers (g : G ⧸ N) = ⊤) :
    ∀ x y : G, x * y = y * x := by
  intro x y
  obtain ⟨i, z, hz, rfl⟩ := elementIsGeneratorPowerTimesKernel N g generate x
  obtain ⟨j, w, hw, rfl⟩ := elementIsGeneratorPowerTimesKernel N g generate y
  have normalForm (i j : ℤ) (a b : G) (ha : a ∈ N) :
      (g ^ i * a) * (g ^ j * b) = g ^ (i + j) * (a * b) := by
    have move := mem_center_iff.mp (central ha) (g ^ j)
    calc
      _ = g ^ i * (a * g ^ j) * b := by simp only [mul_assoc]
      _ = g ^ i * (g ^ j * a) * b := by rw [← move]
      _ = _ := by rw [zpow_add]; simp only [mul_assoc]
  rw [normalForm i j z w hz, normalForm j i w z hw, add_comm j i,
    mem_center_iff.mp (central hz) w]

private def powersTimesCentre (g : G) : Subgroup G where
  carrier := {x | ∃ i : ℤ, ∃ z ∈ center G, x = g ^ i * z}
  one_mem' := ⟨0, 1, (center G).one_mem, by simp⟩
  mul_mem' {x y} := by
    rintro ⟨i, z, hz, rfl⟩ ⟨j, w, hw, rfl⟩
    refine ⟨i+j, z*w, (center G).mul_mem hz hw, ?_⟩
    have move := mem_center_iff.mp hz (g ^ j)
    calc
      _ = g ^ i * (z * g ^ j) * w := by simp only [mul_assoc]
      _ = g ^ i * (g ^ j * z) * w := by rw [← move]
      _ = _ := by rw [zpow_add]; simp only [mul_assoc]
  inv_mem' {x} := by
    rintro ⟨i, z, hz, rfl⟩
    have hinv := (center G).inv_mem hz
    refine ⟨-i, z⁻¹, hinv, ?_⟩
    rw [mul_inv_rev, zpow_neg, mem_center_iff.mp hinv (g ^ i)⁻¹]

private theorem quotientOfCentreGeneratedByOneElement (g : G) :
    closure ((center G : Set G) ∪ {g}) = ⊤ ↔ zpowers (g : G ⧸ center G) = ⊤ := by
  constructor
  · intro hyp
    have inc : (center G : Set G) ∪ {g} ⊆ powersTimesCentre g := by
      intro x hx
      rcases hx with hz | rfl
      · exact ⟨0, x, hz, by simp⟩
      · exact ⟨1, 1, (center G).one_mem, by simp⟩
    have all := (closure_le _).mpr inc
    rw [hyp] at all
    apply top_unique
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center G) q
    obtain ⟨i, z, hz, eq⟩ := all (mem_top x)
    refine mem_zpowers_iff.mpr ⟨i, ?_⟩
    change (g : G ⧸ center G) ^ i = (x : G ⧸ center G)
    have one : (z : G ⧸ center G) = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    rw [eq, QuotientGroup.mk_mul, one, mul_one, QuotientGroup.mk_zpow]
  · intro generate
    apply top_unique
    intro x _
    obtain ⟨i, z, hz, rfl⟩ := elementIsGeneratorPowerTimesKernel (center G) g generate x
    exact (Subgroup.closure _).mul_mem
      ((Subgroup.closure _).zpow_mem (subset_closure (Or.inr rfl)) _) (subset_closure (Or.inl hz))

/-- Source: grp.cosets.cyclic-over-central. -/
theorem cyclicOverCentral (N : Subgroup G) (central : N ≤ center G) :
    ∃ normal : N.Normal,
      let := normal
      (IsCyclic (G ⧸ N) → ∀ x y : G, x * y = y * x) ∧
      ((∃ g : G, closure ((center G : Set G) ∪ {g}) = ⊤) ↔ IsCyclic (G ⧸ center G)) ∧
      ((∃ g : G, closure ((center G : Set G) ∪ {g}) = ⊤) → ∀ x y : G, x * y = y * x) := by
  let normal := subgroupOfCentreNormalByConjugation N central
  let := normal
  have abelian (H : Subgroup G) [H.Normal] (hH : H ≤ center G)
      (cyclic : IsCyclic (G ⧸ H)) : ∀ x y : G, x * y = y * x := by
    obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    exact cyclicOverCentralByPowerProducts H hH g hq
  have equiv : (∃ g : G, closure ((center G : Set G) ∪ {g}) = ⊤) ↔
      IsCyclic (G ⧸ center G) := by
    rw [isCyclic_iff_exists_zpowers_eq_top]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g : G ⧸ center G), (quotientOfCentreGeneratedByOneElement g).mp hg⟩
    · rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G) q
      exact ⟨g, (quotientOfCentreGeneratedByOneElement g).mpr hq⟩
  exact ⟨normal, abelian N central, equiv, fun h => abelian (center G) le_rfl (equiv.mp h)⟩

end Arche.Lessons.Cosets.Statements.CyclicOverCentral
