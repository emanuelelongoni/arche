import Mathlib
import Arche.Lessons.Degree.Coercive
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Solutions
open Set
noncomputable section
open Arche.Lessons.Degree

theorem perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : E → E) (hc : Continuous h)
    (hm : ∃ M : ℝ, ∀ x, ‖h x‖ ≤ M) (p : E) : ∃ x, x + h x = p :=
  (Coercive.coercive E).2 h hc hm p

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def cube (n : ℕ) : Set (Space n) := {x | ∀ i, |x i| ≤ 1}

theorem faces {n : ℕ} (f : Space n → Space n) (hf : ContinuousOn f (cube n))
    (lo : ∀ x ∈ cube n, ∀ i, x i = -1 → f x i < 0)
    (hi : ∀ x ∈ cube n, ∀ i, x i = 1 → 0 < f x i) :
    ∃ x : Space n, (∀ i, |x i| < 1) ∧ f x = 0 := by
  let U : Set (Space n) := {x | ∀ i, |x i| < 1}
  have op : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have cl : IsClosed (cube n) := by
    unfold cube
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have sub : closure U ⊆ cube n :=
    closure_minimal (fun _ hx i => (hx i).le) cl
  have bd : Bornology.IsBounded U := by
    have k := isCompact_Icc (a := fun _ : Fin n => (-1:ℝ)) (b := fun _ => (1:ℝ))
    apply (k.image (PiLp.continuous_toLp 2 _)).isBounded.subset
    intro x hx
    exact ⟨fun i => x i, ⟨fun i => (abs_lt.mp (hx i)).1.le,
      fun i => (abs_lt.mp (hx i)).2.le⟩, rfl⟩
  let H : ℝ × Space n → Space n := fun z => (1-z.1) • z.2 + z.1 • f z.2
  have hc : ContinuousOn H (Icc 0 1 ×ˢ closure U) := by
    have cf : ContinuousOn (fun z : ℝ × Space n => f z.2) (Icc 0 1 ×ˢ closure U) :=
      hf.comp continuousOn_snd (fun _ hz => sub hz.2)
    unfold H
    exact ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
      (continuousOn_fst.smul cf)
  have av (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : Space n) (hx : x ∈ frontier U) :
      H (t,x) ≠ 0 := by
    rw [op.frontier_eq] at hx
    have hx' := sub hx.1
    obtain ⟨i,hi'⟩ := not_forall.mp (show ¬ ∀ i, |x i| < 1 from hx.2)
    have ha := (hx' i).antisymm (le_of_not_gt hi')
    intro e
    have eq : (1-t)*x i + t*f x i = 0 := congrArg (fun z : Space n => z i) e
    rcases ht.1.eq_or_lt with ht0|ht0
    · rw [← ht0] at eq
      simp [show x i = 0 by simpa using eq] at ha
    rcases le_total 0 (x i) with h|h
    · rw [abs_of_nonneg h] at ha
      rw [ha] at eq
      linarith [mul_pos ht0 (hi x hx' i ha), ht.2]
    · rw [abs_of_nonpos h, neg_eq_iff_eq_neg] at ha
      rw [ha] at eq
      linarith [mul_neg_of_pos_of_neg ht0 (lo x hx' i ha), ht.2]
  obtain ⟨D,spec⟩ := Degree.degree (Space n)
  obtain ⟨_,one,hom,_,exc⟩ := spec U op bd
  have eq := hom H (fun _ => 0) hc continuousOn_const av 1 (by simp) 0 (by simp)
  simp [H] at eq
  rw [one 0 (by simp [U])] at eq
  exact (exc f 0 (hf.mono sub) (fun x hx => by simpa [H] using av 1 (by simp) x hx)).2
    (by rw [eq]; exact one_ne_zero)
end
end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Solutions
