import Arche.Lessons.Astra.AnaPiecesComputation1.Cea

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Question
open Cea
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : H →L[ℝ] H →L[ℝ] ℝ} {f ℓ : H →L[ℝ] ℝ} {c C : ℝ} {V : Submodule ℝ H} {u p z : H}

lemma dual [CompleteSpace H] (ha : Bounds a c C) (ℓ : H →L[ℝ] ℝ) :
    ∃! z, ∀ v, a v z = ℓ v := by
  have h : IsCoercive a.flip := by
    refine ⟨c,ha.pos,fun x => ?_⟩
    rw [mul_assoc, ← sq]
    exact ha.lower x
  exact solve h ℓ

lemma error (hu : ∀ v, a u v = f v) (hp : Galerkin a f V p) (hz : ∀ v, a v z = ℓ v)
    (w : H) (hw : w ∈ V) : ℓ u - ℓ p = a (u-p) (z-w) := by
  rw [← map_sub,map_sub (a (u-p)),orthogonal hu hp w hw,sub_zero,hz]

lemma estimate (ha : Bounds a c C) (hu : ∀ v, a u v = f v) (hp : Galerkin a f V p)
    (hz : ∀ v, a v z = ℓ v) (w : H) (hw : w ∈ V) :
    |ℓ u - ℓ p| ≤ C*‖u-p‖*‖z-w‖ := by
  rw [error hu hp hz w hw]
  exact ha.upper _ _

lemma work (ha : Bounds a c C) (hu : ∀ v, a u v = f v) (hp : Galerkin a f V p)
    (hs : ∀ x y, a x y = a y x) :
    f u - f p = energy a (u-p)^2 ∧ f p ≤ f u ∧ (f p = f u → p = u) := by
  have hz (v : H) : a v u = f v := (hs v u).trans (hu v)
  have he := error hu hp hz p hp.1
  refine ⟨?_, sub_nonneg.mp (he.symm ▸ nonneg ha (u-p) : 0 ≤ f u - f p), ?_⟩
  · rw [he,energy,Real.sq_sqrt (nonneg ha _)]
  · intro h
    exact (sub_eq_zero.mp (vanish ha (u-p) (he.symm.trans (sub_eq_zero.mpr h.symm)))).symm

theorem certificate [CompleteSpace H] (ha : Bounds a c C) (hu : ∀ v, a u v = f v)
    (hp : Galerkin a f V p) (ℓ : H →L[ℝ] ℝ) :
    (∃! z, ∀ v, a v z = ℓ v) ∧
    (∀ z, (∀ v, a v z = ℓ v) →
      (∀ w ∈ V, ℓ u - ℓ p = a (u-p) (z-w) ∧ |ℓ u - ℓ p| ≤ C*‖u-p‖*‖z-w‖) ∧
      (z ∈ V → ℓ p = ℓ u)) ∧
    ((∀ x y, a x y = a y x) → f u - f p = energy a (u-p)^2 ∧
      f p ≤ f u ∧ (f p = f u → p = u)) := by
  refine ⟨dual ha ℓ, ?_, work ha hu hp⟩
  intro z hz
  refine ⟨fun w hw => ⟨error hu hp hz w hw,estimate ha hu hp hz w hw⟩, ?_⟩
  intro hv
  symm
  apply sub_eq_zero.mp
  rw [error hu hp hz z hv,sub_self,map_zero]

end Arche.Lessons.Astra.AnaPiecesComputation1.Question
