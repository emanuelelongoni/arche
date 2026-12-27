import Mathlib
open Filter Set Real
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Boundary
noncomputable section

abbrev I := Icc (0:ℝ) 1
def shape (e x : ℝ) := 1 - log (1 + x/e) / log (1 + 1/e)

def solution (e : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 1 ∧ u 1 = 0 ∧ ∃ v : ℝ → ℝ, ∀ x ∈ I,
    HasDerivWithinAt u (v x) I x ∧ HasDerivWithinAt (fun y => (e+y)*v y) 0 I x

private lemma const {u : ℝ → ℝ} (h : ∀ x ∈ I, HasDerivWithinAt u 0 I x)
    {x : ℝ} (hx : x ∈ I) : u x = u 0 := by
  rcases hx.1.eq_or_lt with e|ht
  · rw [← e]
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope u (fun _ => 0) ht
    (fun y hy => (h y ⟨hy.1,hy.2.trans hx.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right hx.2))
    (fun y hy => (h y ⟨hy.1.le,hy.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (by linarith))

private lemma der {e x : ℝ} (he : 0 < e) (hx : 0 ≤ x) :
    HasDerivAt (fun y => log (1+y/e)) (1/(e+x)) x := by
  convert (((hasDerivAt_id' x).div_const e).const_add 1).log (by dsimp; positivity) using 1
  field_simp

private lemma solved {e : ℝ} (he : 0 < e) : solution e (shape e) := by
  have hp : 0 < log (1+1/e) := log_pos (lt_add_of_pos_right _ (by positivity))
  refine ⟨by simp [shape], by rw [shape, div_self hp.ne', sub_self], fun x => -(1/(e+x) / log (1+1/e)), ?_⟩
  intro x hx
  refine ⟨(((der he hx.1).div_const _).const_sub 1).hasDerivWithinAt, ?_⟩
  have e1 (y : ℝ) (hy : y ∈ I) : (e+y) * -(1/(e+y)/log (1+1/e)) = -(1/log (1+1/e)) := by
    have := hy.1
    field_simp
  exact (hasDerivAt_const x (-(1/log (1+1/e)))).hasDerivWithinAt.congr e1 (e1 x hx)

private lemma only {e : ℝ} (he : 0 < e) {u : ℝ → ℝ} (hu : solution e u) :
    EqOn u (shape e) I := by
  obtain ⟨h0,h1,v,hv⟩ := hu
  let c := (e+0)*v 0
  have hc (x : ℝ) (hx : x ∈ I) : (e+x)*v x = c :=
    const (u := fun y => (e+y)*v y) (fun y hy => (hv y hy).2) hx
  have h (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (fun y => u y - c * log (1+y/e)) 0 I x := by
    have hn := hx.1
    have hne : e+x ≠ 0 := by positivity
    convert (hv x hx).1.sub ((der he hx.1).const_mul c).hasDerivWithinAt using 1
    rw [← hc x hx]
    field_simp
    ring
  have eq (x : ℝ) (hx : x ∈ I) : u x - c*log (1+x/e) = 1 := by
    simpa [h0] using const (u := fun y => u y - c * log (1+y/e)) h hx
  have h2 := eq 1 ⟨zero_le_one,le_rfl⟩
  rw [h1] at h2
  have hp : 0 < log (1+1/e) := log_pos (lt_add_of_pos_right _ (by positivity))
  intro x hx
  rw [shape]
  suffices hh : 1-u x = log (1+x/e) / log (1+1/e) by linarith
  rw [eq_div_iff hp.ne']
  linear_combination -log (1+1/e) * eq x hx + log (1+x/e) * h2

private lemma limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun e => shape e x) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun e : ℝ => log (1+1/e)) (𝓝[>] 0) atTop := by
    apply tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun e => by simp [one_div]) tendsto_inv_nhdsGT_zero
  have ht : Tendsto (fun e : ℝ => log ((e+1)/(e+x))) (𝓝[>] 0) (𝓝 (log ((0+1)/(0+x)))) :=
    (show ContinuousAt (fun e : ℝ => log ((e+1)/(e+x))) 0 by
      apply ContinuousAt.log
      · fun_prop (disch := positivity)
      · dsimp; positivity).continuousWithinAt
  apply (ht.div_atTop hd).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have hp : 0 < e := he
  have hn : 0 < log (1+1/e) := log_pos (lt_add_of_pos_right _ (by positivity))
  rw [show (e+1)/(e+x) = (1+1/e)/(1+x/e) by field_simp, log_div (by positivity) (by positivity), shape]
  rw [sub_div, div_self hn.ne']

set_option maxRecDepth 4096 in
private lemma numeric : shape (10^(-6 : ℤ)) (1/100) ∈ Ioo 0.33 0.34 := by
  have h : log ((10001:ℝ)^100) < log ((1000001:ℝ)^67) := by
    apply log_lt_log (pow_pos (by norm_num) _)
    norm_num
  have g : log ((1000001:ℝ)^66) < log ((10001:ℝ)^100) := by
    apply log_lt_log (pow_pos (by norm_num) _)
    norm_num
  rw [log_pow,log_pow] at h g
  norm_num [shape,mem_Ioo] at h g ⊢
  have hp : 0 < log 1000001 := log_pos (by norm_num)
  constructor <;> field_simp <;> linarith

theorem certificate :
    (∀ e : ℝ, 0 < e → solution e (shape e) ∧ ∀ u, solution e u → EqOn u (shape e) I) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, Tendsto (fun e => shape e x) (𝓝[>] 0) (𝓝 0)) ∧
    shape (10^(-6:ℤ)) (1/100) ∈ Ioo 0.33 0.34 :=
  ⟨fun _ he => ⟨solved he,fun _ h => only he h⟩,fun _ hx => limit hx.1,numeric⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Boundary
