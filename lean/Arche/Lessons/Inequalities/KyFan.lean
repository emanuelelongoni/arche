import Mathlib
import Arche.Lessons.Inequalities.Weyl

noncomputable section
namespace Arche.Lessons.Inequalities.KyFan
open Weyl Finset
variable {n : ℕ} {A B : M n}
abbrev X (m : ℕ) := EuclideanSpace ℂ (Fin m)
abbrev J (k : Fin n) := ↥(Iic k)
def topSum (ha : A.IsHermitian) (k : Fin n) := ∑ j ∈ Iic k, (data ha).l j
def value (A : M n) (k : Fin n) (u : J k → X n) :=
  ∑ i, q A.toEuclideanLin (u i)

lemma maximum (ha : A.IsHermitian) (k : Fin n) :
    IsGreatest {r | ∃ u : J k → X n, Orthonormal ℂ u ∧ value A k u = r} (topSum ha k) := by
  let a := data ha
  have bound (u : J k → X n) (hu : Orthonormal ℂ u) : value A k u ≤ topSum ha k := by
    let w := fun j => ∑ i, ‖inner ℂ (a.b j) (u i)‖ ^ 2
    have expand : value A k u = ∑ j, a.l j * w j := by
      unfold value q
      simp_rw [average _ _ _ a.acts,RCLike.ofReal_re]
      rw [sum_comm]
      simp [w,mul_sum]
    have nonneg (j) : 0 ≤ w j := by unfold w; positivity
    have cap (j) : w j ≤ 1 := by
      simpa [w,norm_inner_symm (a.b j),a.b.orthonormal.1] using
        (hu.sum_inner_products_le (s := univ) (a.b j))
    have mass : ∑ j, w j = ((Iic k).card : ℝ) := by
      unfold w
      rw [sum_comm]
      simp [a.b.sum_sq_norm_inner_right,hu.1,J]
    have centered : ∑ j, (a.l j - a.l k) * w j ≤ ∑ j ∈ Iic k, (a.l j - a.l k) := by
      rw [← univ_inter (Iic k),← sum_ite_mem]
      apply sum_le_sum
      intro j _
      split
      · next h => exact mul_le_of_le_one_right (sub_nonneg.mpr (a.sorted (mem_Iic.mp h))) (cap j)
      · next h => exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (a.sorted (le_of_not_ge (mt mem_Iic.mpr h)))) (nonneg j)
    simp only [sub_mul,sum_sub_distrib,← mul_sum,mass,sum_const,nsmul_eq_mul] at centered
    rw [expand]
    change _ ≤ ∑ j ∈ Iic k, a.l j
    linarith
  refine ⟨⟨fun i => a.b i,a.b.orthonormal.comp _ Subtype.val_injective,?_⟩,
    by rintro _ ⟨u,h,rfl⟩; exact bound u h⟩
  unfold value topSum
  conv_rhs => rw [← sum_attach]
  change ∑ i : J k, q A.toEuclideanLin (a.b i) = ∑ i ∈ (Iic k).attach, a.l i
  simp only [q,a.acts,inner_smul_left,inner_self_eq_norm_sq_to_K,a.b.orthonormal.1]
  simp [J]

lemma subadd (ha : A.IsHermitian) (hb : B.IsHermitian) (k : Fin n) :
    topSum (ha.add hb) k ≤ topSum ha k + topSum hb k := by
  obtain ⟨u,hu,eq⟩ := (maximum (ha.add hb) k).1
  rw [← eq]
  have add : value (A+B) k u = value A k u + value B k u := by
    simp [value,q,inner_add_left,sum_add_distrib]
  rw [add]
  exact add_le_add ((maximum ha k).2 ⟨u,hu,rfl⟩) ((maximum hb k).2 ⟨u,hu,rfl⟩)

lemma scaled (ha : A.IsHermitian) (t : ℝ) : ((t : ℂ) • A).IsHermitian :=
  ha.smul (by simp [IsSelfAdjoint])

lemma scaleBound (ha : A.IsHermitian) (k : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    topSum (scaled ha t) k ≤ t * topSum ha k := by
  obtain ⟨u,hu,eq⟩ := (maximum (scaled ha t) k).1
  rw [← eq]
  have sc : value ((t : ℂ) • A) k u = t * value A k u := by
    simp only [value,q,map_smul,LinearMap.smul_apply,inner_smul_left]
    simp [mul_sum,RCLike.re_to_complex]
  rw [sc]
  exact mul_le_mul_of_nonneg_left ((maximum ha k).2 ⟨u,hu,rfl⟩) ht

/-- lin.inequalities.ky-fan.proof. The initial segment ends at zero-based k. -/
theorem fan (ha : A.IsHermitian) (k : Fin n) :
    IsGreatest {r | ∃ u : J k → X n, Orthonormal ℂ u ∧ value A k u = r} (topSum ha k) ∧
    ∀ {B : M n} (hb : B.IsHermitian), topSum (ha.add hb) k ≤ topSum ha k + topSum hb k ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      topSum ((scaled ha t).add (scaled hb (1-t))) k ≤ t * topSum ha k + (1-t) * topSum hb k :=
  ⟨maximum ha k,fun hb => ⟨subadd ha hb k, fun t ht h =>
    (subadd _ _ k).trans (add_le_add (scaleBound ha k t ht)
      (scaleBound hb k _ (sub_nonneg.mpr h)))⟩⟩
end Arche.Lessons.Inequalities.KyFan
