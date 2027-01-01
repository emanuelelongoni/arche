import Mathlib
import Arche.Lessons.RootSystems.Diagrams

namespace Arche.Lessons.Astra.LevelsAboveTreatises.Scale
open Arche.Lessons.RootSystems.Dynkin
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def press (m : V → V → ℕ) (x : V → ℝ) (i : V) (j : V) :=
  x j + (if i = j then -2*x i else 0) + m i j * x i

def Step (m : V → V → ℕ) (x y : V → ℝ) := ∃ i, x i < 0 ∧ y = press m x i
def score (w x : V → ℝ) := ∑ i, w i * x i

lemma delta (m : V → V → ℕ) (x w : V → ℝ) (i : V) :
    score w (press m x i) = score w x + (-x i) * (2*w i - ∑ j, m i j*w j) := by
  simp only [score,press,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [show (∑ j, w j * (m i j * x i)) = (∑ j, (m i j:ℝ)*w j)*x i by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring]
  ring

lemma forever (m : V → V → ℕ) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 2*w i ≤ ∑ j, m i j*w j)
    (i : V) (hi : 0 < w i) (x : V → ℝ)
    (reach : Relation.ReflTransGen (Step m) (Pi.single i (-1)) x) :
    score w x < 0 ∧ ∃ y, Step m x y := by
  have neg : score w x < 0 := by
    induction reach with
    | refl => simpa [score,Pi.single_apply] using hi
    | tail _ step ih =>
      obtain ⟨j,hj,rfl⟩ := step
      rw [delta]
      exact add_neg_of_neg_of_nonpos ih (mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr hj.le) (sub_nonpos.mpr (h j)))
  refine ⟨neg,?_⟩
  by_contra! h
  exact neg.not_ge (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (le_of_not_gt fun hj =>
    h (press m x j) ⟨j,hj,rfl⟩))

theorem balanced (g : Ext) :
    (∀ x y, Step g.m x y → score (fun i => (g.δ i:ℝ)) y = score (fun i => (g.δ i:ℝ)) x) ∧
    ∀ (i : g.V) x, Relation.ReflTransGen (Step g.m) (Pi.single i (-1)) x →
      ∃ y, Step g.m x y := by
  have b (i : g.V) : 2*(g.δ i:ℝ) = ∑ j, (g.m i j:ℝ)*g.δ j := by
    exact_mod_cast Ext.balance g i
  have hp (i : g.V) : 0 < (g.δ i:ℝ) := by exact_mod_cast Ext.δ_pos g i
  constructor
  · rintro x _ ⟨i,_,rfl⟩
    rw [delta,b,sub_self,mul_zero,add_zero]
  · exact fun i x hx => (forever g.m _ (fun j => (hp j).le) (fun j => (b j).le) i (hp i) x hx).2

theorem contains (m : V → V → ℕ) (g : Ext) (hc : Contains g.m m) :
    ∃ (e : g.V → V) (w : V → ℝ), Function.Injective e ∧
      (∀ i, w (e i) = g.δ i) ∧ (∀ j, j ∉ Set.range e → w j = 0) ∧
      (∀ x y, Step m x y → score w y ≤ score w x) ∧
      ∀ i x, Relation.ReflTransGen (Step m) (Pi.single (e i) (-1)) x →
        score w x < 0 ∧ ∃ y, Step m x y := by
  classical
  obtain ⟨e,he,h⟩ := hc
  let w := Function.extend e (fun i => (g.δ i:ℝ)) (0 : V → ℝ)
  have ex (i) : w (e i) = g.δ i := he.extend_apply _ _ _
  have outside (j) (hj : j ∉ Set.range e) : w j = 0 :=
    Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hj)
  have pos (i) : 0 < w (e i) := by rw [ex]; exact_mod_cast Ext.δ_pos g i
  have hw (j) : 0 ≤ w j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj; exact (pos i).le
    · rw [outside j hj]
  have sub (j) : 2*w j ≤ ∑ t, (m j t:ℝ)*w t := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [ex,show 2*(g.δ i:ℝ) = ∑ t, (g.m i t:ℝ)*g.δ t by exact_mod_cast Ext.balance g i]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (Finset.univ.image e)) (fun t _ _ => mul_nonneg (by positivity) (hw t)))
      rw [Finset.sum_image he.injOn]
      apply Finset.sum_le_sum
      intro t _
      rw [ex]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i t) (by positivity)
    · rw [outside j hj,mul_zero]
      exact Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hw t)
  refine ⟨e,w,he,ex,outside,?_,fun i => forever m w hw sub _ (pos i)⟩
  rintro x _ ⟨i,hi,rfl⟩
  rw [delta]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (neg_nonneg.mpr hi.le) (sub_nonpos.mpr (sub i)))
end
end Arche.Lessons.Astra.LevelsAboveTreatises.Scale

