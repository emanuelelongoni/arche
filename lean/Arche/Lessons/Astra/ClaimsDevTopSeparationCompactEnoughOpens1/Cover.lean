import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsDevTopSeparationCompactEnoughOpens1.Cover
open Set

noncomputable def U (y : ℝ) := Ioo (-y/2) (y/2)
noncomputable def V (y : ℝ) := Ioo (y/2) (3*y/2)

lemma missed (S : Finset ℝ) (h : S.Nonempty) :
    ∀ x ∈ Ioc 0 (S.min' h / 2), x ∉ ⋃ y ∈ S, V y := by
  intro x hx cov
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp cov
  exact (not_lt.mpr hx.2) (lt_of_le_of_lt (by linarith [S.min'_le y hy] :
    S.min' h / 2 ≤ y / 2) hxy.1)

theorem certificate :
    (∀ y : ℝ, 0 < y → Disjoint (U y) (V y)) ∧
    (∀ a : ℝ, 0 < a → a ≤ 2 → ∃ S ⊆ Icc a 2, S.Finite ∧ Icc a 2 ⊆ ⋃ y ∈ S, V y) ∧
    ∀ S : Finset ℝ, (∀ y ∈ S, y ∈ Ioc (0 : ℝ) 2) →
      (¬ Ioc (0 : ℝ) 2 ⊆ ⋃ y ∈ S, V y) ∧
      ∀ h : S.Nonempty, ∀ x ∈ Ioc 0 (S.min' h / 2), x ∉ ⋃ y ∈ S, V y := by
  refine ⟨fun _ _ => disjoint_left.mpr fun _ hu hv => hu.2.not_ge hv.1.le, ?_, ?_⟩
  · intro a ha _
    apply isCompact_Icc.elim_finite_subcover_image (fun _ _ => isOpen_Ioo)
    intro x hx
    have pos := ha.trans_le hx.1
    exact mem_iUnion₂.mpr ⟨x,hx,by constructor <;> linarith⟩
  · intro S hs
    refine ⟨fun cover => ?_, missed S⟩
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (cover (show (2 : ℝ) ∈ Ioc 0 2 from
      ⟨by norm_num,le_rfl⟩))
    have h : S.Nonempty := ⟨y,hy⟩
    obtain ⟨pos,upper⟩ := hs _ (S.min'_mem h)
    exact missed S h _ ⟨by linarith,le_rfl⟩ (cover ⟨by linarith,by linarith⟩)

example : (1 : ℝ) ∈ V 1 ∧ (1/2 : ℝ) ∉ V 1 := by norm_num [V]

end Arche.Lessons.Astra.ClaimsDevTopSeparationCompactEnoughOpens1.Cover
