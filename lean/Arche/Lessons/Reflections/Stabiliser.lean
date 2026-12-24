import Mathlib
import Arche.Lessons.Reflections.SimpleRoots
import Arche.Lessons.Reflections.Length

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.Reflections.SimpleRoots
namespace Arche.Lessons.Reflections.Stabiliser
open Length (n opposite step zero)
variable {G E I : Type} [Group G] [Fintype G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Fintype I] (R : Roots G E I)
open Classical

lemma descent (g : G) (hne : g ≠ 1) : ∃ i, -R.A g (R.d i) ∈ R.P := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero
    (show n R g ≠ 0 from fun e => hne (zero R g e)))
  obtain ⟨hx,hneg⟩ := Finset.mem_filter.mp hx
  have neg := R.pos _ ((R.signs g _ hx).resolve_left hneg)
  rw [inner_neg_right] at neg
  by_contra! h
  obtain ⟨f,hf,ef⟩ := R.cone _ hx
  have H : 0 ≤ ⟪R.v,R.A g x⟫ := by
    rw [← ef,map_sum,inner_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_smul,real_inner_smul_right]
    exact mul_nonneg (hf i) (R.pos _ ((R.signs _ _ (R.mem i)).resolve_right (h i))).le
  linarith

lemma fixes (u : E) (hu : ∀ i, 0 ≤ ⟪u,R.d i⟫) (g : G) (hg : R.A g u = u)
    (hne : g ≠ 1) : ∃ i, R.A (R.s i) u = u ∧ n R (g * R.s i) < n R g := by
  obtain ⟨i,hi⟩ := descent R g hne
  have h := step R g i
  rw [ite_eq_right (show R.A g (R.d i) ∉ R.P from by simpa using opposite R _ hi)] at h
  obtain ⟨f,hf,ef⟩ := R.cone _ hi
  have H : 0 ≤ ⟪u,-R.A g (R.d i)⟫ := by
    rw [← ef,dot]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (hu j)
  have e := R.iso g u (R.d i)
  rw [hg] at e
  rw [inner_neg_right,e] at H
  have z : ⟪R.d i,u⟫ = 0 := by rw [real_inner_comm]; linarith [hu i]
  exact ⟨i,by rw [Roots.s,R.formula _ (R.mem i),z]; simp,by omega⟩

/-- x.grp.reflections.stabiliser.solution — every letter in the product fixes u. -/
theorem stabiliser (u : E) (hu : ∀ i, 0 ≤ ⟪u,R.d i⟫) (g : G) (hg : R.A g u = u) :
    ∃ l, R.word l = g ∧ ∀ i ∈ l, R.A (R.s i) u = u := by
  induction g using WellFounded.induction (measure (n R)).wf with
  | h g ih =>
    by_cases e : g = 1
    · exact ⟨[],by simp [e],by simp⟩
    obtain ⟨i,hi,lt⟩ := fixes R u hu g hg e
    obtain ⟨l,hl,hfix⟩ := ih (g * R.s i) lt (by rw [R.act,hi,hg])
    refine ⟨l ++ [i],by simp [hl,mul_assoc], ?_⟩
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hfix j h
    simpa [List.mem_singleton.mp h] using hi
end Arche.Lessons.Reflections.Stabiliser
