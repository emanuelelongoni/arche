import Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
import Arche.Lessons.Astra.ClaimsTwoEnds1.Compliance

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Trace
noncomputable section

open Set Filter Topology MeasureTheory Jacobi
open Compliance (u g)
variable {p w f : ℝ → ℝ} {s : ℝ} {L : ℕ → ℝ} {v dv : ℕ → ℝ → ℝ}

def G (p : ℝ → ℝ) (s x : ℝ) := min (u p x) (u p s) - u p x * (u p s / u p 1)

lemma rope (r : Rope p w) : Compliance.Rope p := ⟨r.cp,r.pp⟩

lemma smooth (r : Rope p w) : ContDiffOn ℝ 1 (u p) I :=
  smooth_of_slope (fun _ hx => (rope r).slope hx)
    (continuousOn_const.div r.cp (fun x hx => (r.pp x hx).ne'))

lemma shape (r : Rope p w) (hs : s ∈ I) : Shape (G p s) := by
  have m := (rope r).mono.monotoneOn
  have a : u p 0 ≤ u p s := m (by simp) hs hs.1
  have b : u p s ≤ u p 1 := m hs (by simp) hs.2
  refine ⟨?_,?_,?_⟩
  · rw [G,min_eq_left a,Compliance.start,zero_mul,sub_zero]
  · rw [G,min_eq_right b,mul_div_cancel₀ _ (rope r).total.ne',sub_self]
  obtain ⟨K,hK⟩ := (smooth r).exists_lipschitzOnWith (by decide) (convex_Icc ..) isCompact_Icc
  have hm : LipschitzOnWith K (fun x => min (u p x) (u p s)) I := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa only [Real.dist_eq] using hK.dist_le_mul x hx y hy
    · simp; positivity
  obtain ⟨D,hD⟩ := ((smooth r).mul (contDiffOn_const (c := u p s / u p 1))).exists_lipschitzOnWith
    (by decide) (convex_Icc ..) isCompact_Icc
  exact ⟨_,hm.sub hD⟩

lemma diag (r : Rope p w) : G p s s = g p s := by
  rw [G, min_self, g]
  have := (rope r).total
  field_simp

lemma green (r : Rope p w) (hs : s ∈ I) (hf : Shape f) : energy p (G p s) f = f s := by
  let c := u p s / u p 1
  have d (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (u p) (1/p x) x :=
    ((rope r).slope (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hl := hf.ac.mono (show uIcc 0 s ⊆ uIcc (0:ℝ) 1 by
    rw [Jacobi.unit,uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
  have hr := hf.ac.mono (show uIcc s 1 ⊆ uIcc (0:ℝ) 1 by
    rw [Jacobi.unit,uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)
  let H := fun x => p x * deriv (G p s) x * deriv f x
  have left : (∫ x in (0:ℝ)..s, H x) = (1-c) * (f s - f 0) := by
    rw [← hl.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
    rcases hs.1.eq_or_lt with e|e
    · simp [← e]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt e]
    intro x hx
    have xi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le hs.2⟩
    have eq : G p s =ᶠ[𝓝 x] fun y => u p y - u p y * c := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact congrArg (· - u p y * c) (min_eq_left ((rope r).mono.monotoneOn
        ⟨hy.1.le,hy.2.le.trans hs.2⟩ hs hy.2.le))
    have nz := r.pp _ (Ioo_subset_Icc_self xi)
    dsimp only [H]
    rw [eq.deriv_eq]
    erw [((d x xi).sub ((d x xi).mul_const c)).deriv]
    field_simp
    all_goals ring
  have right : (∫ x in s..1, H x) = (-c) * (f 1 - f s) := by
    rw [← hr.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
    rcases hs.2.eq_or_lt with e|e
    · simp [e]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt e]
    intro x hx
    have xi : x ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_lt hx.1,hx.2⟩
    have eq : G p s =ᶠ[𝓝 x] fun y => u p s - u p y * c := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact congrArg (· - u p y * c) (min_eq_right ((rope r).mono.monotoneOn
        hs ⟨hs.1.trans hy.1.le,hy.2.le⟩ hy.1.le))
    have nz := r.pp _ (Ioo_subset_Icc_self xi)
    dsimp only [H]
    rw [eq.deriv_eq, (((d x xi).mul_const c).const_sub (u p s)).deriv]
    field_simp
    all_goals ring
  have int : IntervalIntegrable H volume 0 1 := energy_int r (shape r hs) hf
  change (∫ x in (0:ℝ)..1, H x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int.mono_set (show uIcc 0 s ⊆ uIcc (0:ℝ) 1 by
      rw [Jacobi.unit,uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2))
    (int.mono_set (show uIcc s 1 ⊆ uIcc (0:ℝ) 1 by
      rw [Jacobi.unit,uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)),
    left,right,hf.left,hf.right]
  ring

def partial (L : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range n, v i s ^ 2 / L i

lemma identities (r : Rope p w) (t : Tones p w L v dv) (hs : s ∈ I) (n : ℕ) :
    let z := Jacobi.residual w v (G p s) n
    z s = energy p z z ∧ energy p z z = g p s - partial L v n s := by
  intro z
  have hf := shape r hs
  constructor
  · rw [← residual_orth r t hf n, green r hs (residual_shape r t hf n)]
  rw [energy_residual r t hf n,green r hs hf,diag r,partial,
    ← Fin.sum_univ_eq_sum_range (fun i => v i s ^ 2 / L i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e := (t.mode i).green r hf
  rw [energy_comm,green r hs (t.shape r i)] at e
  rw [mass_comm w (G p s),e]
  have := t.pos i
  field_simp

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Trace
