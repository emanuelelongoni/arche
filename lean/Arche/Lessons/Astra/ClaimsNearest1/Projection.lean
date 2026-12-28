import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Projection
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Best (s : Set E) (x p : E) := p ∈ s ∧ ‖x-p‖ = ⨅ q : s, ‖x-q‖

lemma unique {s : Set E} (hc : Convex ℝ s) {x p q : E}
    (h : Best s x p) (g : Best s x q) : p = q := by
  have a := (norm_eq_iInf_iff_real_inner_le_zero hc h.1).mp h.2 q g.1
  have b := (norm_eq_iInf_iff_real_inner_le_zero hc g.1).mp g.2 p h.1
  rw [← neg_sub q p, inner_neg_right] at b
  have r := inner_sub_left (𝕜 := ℝ) (x-p) (x-q) (q-p)
  rw [show x-p-(x-q) = q-p by abel,real_inner_self_eq_norm_sq] at r
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖q-p‖ = 0))).symm

theorem angle (U : Submodule ℝ E) (x p : E) (hp : p ∈ U) :
    (Best U x p ↔ ∀ w ∈ U, inner ℝ (x-p) w = 0) ∧
    (∀ q, Best U x p → Best U x q → p = q) := by
  refine ⟨?_,fun _ => unique U.convex⟩
  exact (and_iff_right hp).trans (U.norm_eq_iInf_iff_real_inner_eq_zero hp)

theorem jump (r x : ℝ) (hr : 0 < r) (hu : r < 1) :
    Tendsto (fun n : ℕ => (fun t : ℝ => (1-r)^2*t+2*r)^[n] x) atTop (𝓝 (2/(2-r))) := by
  let a := (1-r)^2
  let b := 2/(2-r)
  have fix : a*b+2*r=b := by
    unfold a b
    have hp : 0 < 2-r := by linarith
    field_simp
    ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ a by unfold a; positivity)
    (show a < 1 by unfold a; nlinarith)).mul_const (x-b)
  have t := lim.add_const b
  rw [zero_mul, zero_add] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  change a^n*(x-b)+b = (fun y => a*y+2*r)^[n] x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ]
    linarith
theorem complete (s : Set E) (ne : s.Nonempty) (hc : IsComplete s)
    (mid : ∀ p ∈ s, ∀ q ∈ s, (1/2:ℝ) • (p+q) ∈ s) (x : E) :
    ∃! p, Best s x p := by
  have cv : Convex ℝ s := by
    have approx (n : ℕ) (p q : E) (hp : p ∈ s) (hq : q ∈ s)
        (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
        ∃ z ∈ s, ‖a • p + b • q - z‖ ≤ (1/2:ℝ)^n * ‖p-q‖ := by
      induction n generalizing p q a b with
      | zero =>
        refine ⟨q,hq,?_⟩
        rw [show a • p + b • q - q = a • (p-q) by
          rw [show b = 1-a by linarith]; module, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,pow_zero]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      | succ n ih =>
        let w := (1/2:ℝ) • (p+q)
        have hw : w ∈ s := mid p hp q hq
        rcases le_total b a with h|h
        · obtain ⟨z,hz,he⟩ := ih p w hp hw (a-b) (2*b) (by linarith) (by linarith) (by linarith)
          rw [show (a-b) • p + (2*b) • w = a • p + b • q by unfold w; module,
            show p-w = (1/2:ℝ) • (p-q) by unfold w; module, norm_smul,Real.norm_eq_abs,
            abs_of_pos (by norm_num : 0 < (1/2:ℝ))] at he
          exact ⟨z,hz,by rw [pow_succ]; linarith⟩
        · obtain ⟨z,hz,he⟩ := ih w q hw hq (2*a) (b-a) (by linarith) (by linarith) (by linarith)
          rw [show (2*a) • w + (b-a) • q = a • p + b • q by unfold w; module,
            show w-q = (1/2:ℝ) • (p-q) by unfold w; module, norm_smul,Real.norm_eq_abs,
            abs_of_pos (by norm_num : 0 < (1/2:ℝ))] at he
          exact ⟨z,hz,by rw [pow_succ]; linarith⟩
    intro p hp q hq a b ha hb hab
    rw [← hc.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε he
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const ‖p-q‖
    rw [zero_mul] at t
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds he)).exists
    obtain ⟨z,hz,h⟩ := approx n p q hp hq a b ha hb hab
    exact ⟨z,hz,by rw [dist_eq_norm]; exact h.trans_lt hn⟩
  obtain ⟨p,hp,h⟩ := exists_norm_eq_iInf_of_complete_convex ne hc cv x
  exact ⟨p,⟨hp,h⟩,fun _ hq => unique cv hq ⟨hp,h⟩⟩

end
end Arche.Lessons.Astra.ClaimsNearest1.Projection
