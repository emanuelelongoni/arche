import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalSubgroupEquivalences

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

def normalityConjugation (g x : G) : G := g * x * g⁻¹
def normalityImage (g : G) (s : Set G) : Set G := normalityConjugation g '' s
def normalityClass (x : G) : Set G := Set.range (fun g => normalityConjugation g x)

private theorem normalityConjugationOne (x : G) : normalityConjugation 1 x = x := by
  simp [normalityConjugation]

private theorem normalityConjugationProduct (g h x : G) :
    normalityConjugation (g * h) x = normalityConjugation g (normalityConjugation h x) := by
  unfold normalityConjugation
  group

private theorem normalityImageOne (S : Set G) : normalityImage 1 S = S := by
  unfold normalityImage
  rw [show normalityConjugation (1 : G) = id from funext normalityConjugationOne, Set.image_id]

private theorem normalityImageProduct (g h : G) (S : Set G) :
    normalityImage (g * h) S = normalityImage g (normalityImage h S) := by
  simp only [normalityImage, Set.image_image]
  congr 1
  funext x
  exact normalityConjugationProduct g h x

private theorem conjugationInclusionsGiveEquality {H : Subgroup G} {g : G}
    (forward : normalityImage g (H : Set G) ⊆ H)
    (backward : normalityImage g⁻¹ (H : Set G) ⊆ H) :
    normalityImage g (H : Set G) = H := by
  have reverse := Set.image_mono (f := normalityConjugation g) backward
  change normalityImage g (normalityImage g⁻¹ (H : Set G)) ⊆ normalityImage g (H : Set G) at reverse
  rw [← normalityImageProduct, mul_inv_cancel, normalityImageOne] at reverse
  exact Set.Subset.antisymm forward reverse

private theorem movePastNormalBySolving (H : Subgroup G) [H.Normal] (a : G) {n : G} (hn : n ∈ H) :
    (a * n = (a * n * a⁻¹) * a ∧ a * n * a⁻¹ ∈ H) ∧
      (n * a = a * (a⁻¹ * n * a) ∧ a⁻¹ * n * a ∈ H) := by
  have normal : H.Normal := inferInstance
  refine ⟨⟨by group, normal.conj_mem n hn a⟩, ?_⟩
  exact ⟨by group, by simpa only [inv_inv] using normal.conj_mem n hn a⁻¹⟩

private theorem normalityTwoToOne (H : Subgroup G) (h : H.Normal) :
    ∀ g, normalityImage g (H : Set G) = H := by
  intro g
  apply conjugationInclusionsGiveEquality
  · rintro _ ⟨x, hx, rfl⟩
    exact h.conj_mem x hx g
  · rintro _ ⟨x, hx, rfl⟩
    exact h.conj_mem x hx g⁻¹

private theorem normalityOneToThree (H : Subgroup G) (h : ∀ g, normalityImage g (H : Set G) = H) :
    ∀ g : G, g • (H : Set G) = op g • (H : Set G) := by
  intro g
  have same : g • (H : Set G) = op g • normalityImage g (H : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
      exact Set.mem_smul_set.mpr ⟨normalityConjugation g a, ⟨a, ha, rfl⟩,
        by simp [normalityConjugation]⟩
    · intro hx
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hx
      exact Set.mem_smul_set.mpr ⟨a, ha, by simp [normalityConjugation]⟩
  rw [h] at same
  exact same

private theorem pointThroughLeftCoset (H : Subgroup G) (a : G) : a ∈ a • (H : Set G) :=
  Set.mem_smul_set.mpr ⟨1, H.one_mem, mul_one _⟩

private theorem pointThroughRightCoset (H : Subgroup G) (a : G) : a ∈ op a • (H : Set G) :=
  Set.mem_smul_set.mpr ⟨1, H.one_mem, one_mul _⟩

private theorem normalityFourLeftToThree (H : Subgroup G)
    (h : ∀ g : G, ∃ k : G, g • (H : Set G) = op k • (H : Set G)) :
    ∀ g : G, g • (H : Set G) = op g • (H : Set G) := by
  intro g
  obtain ⟨k, e⟩ := h g
  have hg := pointThroughLeftCoset H g
  rw [e] at hg
  rw [e, rightCoset_eq_iff H]
  exact (mem_rightCoset_iff k).mp hg

private theorem normalityFourRightToThree (H : Subgroup G)
    (h : ∀ g : G, ∃ k : G, op g • (H : Set G) = k • (H : Set G)) :
    ∀ g : G, g • (H : Set G) = op g • (H : Set G) := by
  intro g
  obtain ⟨k, e⟩ := h g
  have hg := pointThroughRightCoset H g
  rw [e] at hg
  rw [e, eq_comm, leftCoset_eq_iff H]
  exact (mem_leftCoset_iff k).mp hg

private theorem normalityThreeToTwo (H : Subgroup G)
    (h : ∀ g : G, g • (H : Set G) = op g • (H : Set G)) : H.Normal := by
  constructor
  intro x hx g
  have mem : g * x ∈ g • (H : Set G) := Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
  rw [h] at mem
  exact (mem_rightCoset_iff g).mp mem

private theorem normalityTwoToSix (H : Subgroup G) (h : H.Normal) :
    ∀ a b : G, a * b ∈ H ↔ b * a ∈ H := by
  have swap (a b : G) (hm : a * b ∈ H) : b * a ∈ H := by
    have mem := h.conj_mem (a * b) hm a⁻¹
    simpa only [inv_inv, inv_mul_cancel_left] using mem
  exact fun a b => ⟨swap a b, swap b a⟩

private theorem normalitySixToTwo (H : Subgroup G) (h : ∀ a b : G, a * b ∈ H ↔ b * a ∈ H) :
    H.Normal := by
  constructor
  intro x hx g
  have mem : (x * g⁻¹) * g ∈ H := by simpa only [inv_mul_cancel_right] using hx
  simpa only [← mul_assoc] using (h _ _).mp mem

private theorem normalityThreeCosetProduct (H : Subgroup G)
    (h : ∀ g : G, g • (H : Set G) = op g • (H : Set G)) (a b : G) :
    (a • (H : Set G)) * (b • (H : Set G)) = (a * b) • (H : Set G) := by
  let : H.Normal := normalityThreeToTwo H h
  ext x
  constructor
  · intro hm
    obtain ⟨_, hmU, _, hmV, rfl⟩ := Set.mem_mul.mp hm
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hmU
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hmV
    have move := (movePastNormalBySolving H b (n := u) hu).2
    exact Set.mem_smul_set.mpr ⟨(b⁻¹ * u * b) * v, H.mul_mem move.2 hv, by
      change (a * b) * ((b⁻¹ * u * b) * v) = (a * u) * (b * v)
      calc
        _ = a * (b * (b⁻¹ * u * b)) * v := by simp only [mul_assoc]
        _ = _ := by rw [← move.1]; simp only [mul_assoc]⟩
  · intro hm
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hm
    exact Set.mem_mul.mpr ⟨a, pointThroughLeftCoset H a, b * v, Set.mem_smul_set.mpr ⟨v, hv, rfl⟩,
      (mul_assoc a b v).symm⟩

private theorem normalitySevenToTwo (H : Subgroup G)
    (h : ∀ a b : G, ∃ c : G, (a • (H : Set G)) * (b • (H : Set G)) = c • (H : Set G)) :
    H.Normal := by
  constructor
  intro x hx a
  obtain ⟨c, e⟩ := h a a⁻¹
  have one : (1 : G) ∈ (a • (H : Set G)) * (a⁻¹ • (H : Set G)) :=
    Set.mem_mul.mpr ⟨a, pointThroughLeftCoset H a, a⁻¹, pointThroughLeftCoset H a⁻¹, mul_inv_cancel _⟩
  rw [e] at one
  have equal : c • (H : Set G) = (H : Set G) := by
    have hc : c⁻¹ ∈ H := by simpa using (mem_leftCoset_iff c).mp one
    exact leftCoset_mem_leftCoset H (by simpa using H.inv_mem hc)
  have incl : a * x * a⁻¹ ∈ (a • (H : Set G)) * (a⁻¹ • (H : Set G)) :=
    Set.mem_mul.mpr ⟨a * x, Set.mem_smul_set.mpr ⟨x, hx, rfl⟩, a⁻¹, pointThroughLeftCoset H a⁻¹, rfl⟩
  rw [e, equal] at incl
  exact incl

private theorem normalityByCycleOfImplications (H : Subgroup G) :
    (H.Normal ↔ ∀ g, normalityImage g (H : Set G) = H) ∧
    (H.Normal ↔ ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, g • (H : Set G) = op k • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, op g • (H : Set G) = k • (H : Set G)) ∧
    (H.Normal ↔ ∀ x ∈ H, normalityClass x ⊆ H) ∧
    (H.Normal ↔ ∀ a b : G, a * b ∈ H ↔ b * a ∈ H) ∧
    (H.Normal ↔ ∀ a b : G, ∃ c : G, (a • (H : Set G)) * (b • (H : Set G)) = c • (H : Set G)) := by
  have cosets (h : H.Normal) := normalityOneToThree H (normalityTwoToOne H h)
  refine ⟨⟨normalityTwoToOne H, ?_⟩, ⟨cosets, normalityThreeToTwo H⟩,
    ⟨fun h g => ⟨g, cosets h g⟩, fun h => normalityThreeToTwo H (normalityFourLeftToThree H h)⟩,
    ⟨fun h g => ⟨g, (cosets h g).symm⟩, fun h => normalityThreeToTwo H (normalityFourRightToThree H h)⟩,
    ⟨?_, ?_⟩, ⟨normalityTwoToSix H, normalitySixToTwo H⟩, ⟨?_, normalitySevenToTwo H⟩⟩
  · intro eq
    constructor
    intro x hx g
    change normalityConjugation g x ∈ (H : Set G)
    rw [← eq g]
    exact ⟨x, hx, rfl⟩
  · rintro h x hx _ ⟨g, rfl⟩
    exact h.conj_mem x hx g
  · exact fun h => ⟨fun x hx g => h x hx ⟨g, rfl⟩⟩
  · exact fun h a b => ⟨a * b, normalityThreeCosetProduct H (cosets h) a b⟩

/-- Source: grp.cosets.normal-subgroup-equivalences. -/
theorem normalSubgroupEquivalences (H : Subgroup G) :
    (H.Normal ↔ ∀ g, normalityImage g (H : Set G) = H) ∧
    (H.Normal ↔ ∀ g, normalityImage g (H : Set G) ⊆ H) ∧
    (H.Normal ↔ ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, g • (H : Set G) = op k • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, op g • (H : Set G) = k • (H : Set G)) ∧
    (H.Normal ↔ ∀ x ∈ H, normalityClass x ⊆ H) ∧
    (H.Normal ↔ ∀ a b : G, a * b ∈ H ↔ b * a ∈ H) ∧
    (H.Normal ↔ ∀ a b : G, ∃ c : G, (a • (H : Set G)) * (b • (H : Set G)) = c • (H : Set G)) ∧
    (H.Normal → ∀ a b : G, (a • (H : Set G)) * (b • (H : Set G)) = (a * b) • (H : Set G)) := by
  obtain ⟨eq, sameCosets, left, right, classes, swap, product⟩ := normalityByCycleOfImplications H
  refine ⟨eq, ?_, sameCosets, left, right, classes, swap, product,
    fun hn => normalityThreeCosetProduct H (sameCosets.mp hn)⟩
  exact ⟨fun hn g => (eq.mp hn g).le, fun h =>
    ⟨fun x hx g => h g ⟨x, hx, rfl⟩⟩⟩

end Arche.Lessons.Cosets.Statements.NormalSubgroupEquivalences
