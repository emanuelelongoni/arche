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
  have int : IntervalIntegrable H volume 0 1 := energy_int r (shape r hs) hf
  change (∫ x in (0:ℝ)..1, H x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int.mono_set (show uIcc 0 s ⊆ uIcc (0:ℝ) 1 by
      rw [Jacobi.unit,uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2))
    (int.mono_set (show uIcc s 1 ⊆ uIcc (0:ℝ) 1 by
      rw [Jacobi.unit,uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)),
    left,right,hf.left,hf.right]
  ring

def truncation (L : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range n, v i s ^ 2 / L i

lemma identities (r : Rope p w) (t : Tones p w L v dv) (hs : s ∈ I) (n : ℕ) :
    let z := Jacobi.residual w v (G p s) n
    z s = energy p z z ∧ energy p z z = g p s - truncation L v n s := by
  intro z
  have hf := shape r hs
  constructor
  · rw [← residual_orth r t hf n, green r hs (residual_shape r t hf n)]
  rw [energy_residual r t hf n,green r hs hf,diag r,truncation,
    ← Fin.sum_univ_eq_sum_range (fun i => v i s ^ 2 / L i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e := (t.mode i).green r hf
  rw [energy_comm,green r hs (t.shape r i)] at e
  rw [mass_comm w (G p s),e]
  have := t.pos i
  field_simp

lemma nonneg (r : Rope p w) (f : ℝ → ℝ) : 0 ≤ energy p f f := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  rw [mul_assoc]
  exact mul_nonneg (r.pp x hx).le (mul_self_nonneg _)

lemma cap (r : Rope p w) (t : Tones p w L v dv) (hs : s ∈ I) (n : ℕ) :
    0 ≤ truncation L v n s ∧ truncation L v n s ≤ g p s := by
  refine ⟨Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (t.pos i).le,sub_nonneg.mp ?_⟩
  rw [← (identities r t hs n).2]
  exact nonneg r _

lemma intG (r : Rope p w) :
    IntervalIntegrable (fun x => w x * g p x) volume 0 1 := by
  have c := (smooth r).continuousOn
  exact (r.cw.mul ((c.mul (continuousOn_const.sub c)).div_const _)).intervalIntegrable_of_Icc
    zero_le_one

lemma intTerm (r : Rope p w) (t : Tones p w L v dv) (i : ℕ) :
    IntervalIntegrable (fun x => w x * (v i x ^ 2 / L i)) volume 0 1 :=
  (r.cw.mul (((t.mode i).cont.pow 2).div_const _)).intervalIntegrable_of_Icc zero_le_one

lemma intTrunc (r : Rope p w) (t : Tones p w L v dv) (n : ℕ) :
    IntervalIntegrable (fun x => w x * truncation L v n x) volume 0 1 := by
  simp only [truncation,Finset.mul_sum]
  have h := IntervalIntegrable.sum (Finset.range n) (fun i _ => intTerm r t i)
  convert! h using 1
  ext x
  simp [Finset.sum_apply]

lemma intSum (r : Rope p w) (t : Tones p w L v dv) (n : ℕ) :
    (∫ x in (0:ℝ)..1, w x * truncation L v n x) = ∑ i ∈ Finset.range n, 1 / L i := by
  simp only [truncation,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => intTerm r t i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_div_assoc, sq, ← mul_assoc,intervalIntegral.integral_div]
  exact congrArg (· / L i) (t.norm i)

lemma summable (r : Rope p w) (t : Tones p w L v dv) :
    Summable fun i => 1 / L i := by
  refine summable_of_sum_range_le (fun i => (one_div_pos.mpr (t.pos i)).le)
    (c := ∫ x in (0:ℝ)..1, w x * g p x) ?_
  intro n
  rw [← intSum r t n]
  exact intervalIntegral.integral_mono_on zero_le_one (intTrunc r t n) (intG r)
    (fun x hx => mul_le_mul_of_nonneg_left (cap r t hx n).2 (r.pw x hx).le)

lemma uniform (r : Rope p w) (t : Tones p w L v dv) :
    TendstoUniformlyOn (truncation L v) (g p) atTop I := by
  obtain ⟨K,hK,b⟩ := point_bound r
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  let δ := ε / (3*K)
  have hd : 0 < δ := by unfold δ; positivity
  have lim := (summable r t).tendsto_atTop_zero
  filter_upwards [lim.eventually (gt_mem_nhds (sq_pos_of_pos hd))] with n hn
  intro s hs
  have hf := shape r hs
  let z := Jacobi.residual w v (G p s) n
  let E := energy p z z
  have pos : 0 ≤ E := nonneg r z
  obtain ⟨a,c⟩ := identities r t hs n
  rw [Real.dist_eq, ← c, abs_of_nonneg pos]
  have est : E^2 ≤ K * (δ * E + mass w z z / δ) := by
    have h := b z (residual_shape r t hf n) s hs δ hd
    rwa [show z s = E from a] at h
  have massle : mass w z z ≤ δ^2 * E := calc
    _ ≤ 1 / L n * E := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ (t.pos n)).mpr (by rw [mul_comm]; exact (every_shape r t hf n).1)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hn) pos
  have aux : mass w z z / δ ≤ δ * E :=
    (div_le_iff₀ hd).mpr (by linarith only [massle])
  have e : 3*K*δ = ε := by unfold δ; field_simp
  have le : E^2 ≤ 2*K*δ*E := by
    linarith only [est,mul_le_mul_of_nonneg_left aux hK.le]
  change E < ε
  rcases pos.eq_or_lt with q|q
  · exact q ▸ he
  exact lt_of_le_of_lt (le_of_mul_le_mul_right (by rw [sq] at le) q)
    (by nlinarith [mul_pos hK hd])

theorem certificate (r : Rope p w) (t : Tones p w L v dv) :
    TendstoUniformlyOn (fun n s => ∑ i ∈ Finset.range n, v i s ^ 2 / L i)
      (g p) atTop I ∧
    HasSum (fun i => 1 / L i) (∫ x in (0:ℝ)..1, w x * g p x) := by
  refine ⟨uniform r t, ?_⟩
  have lim : Tendsto (fun n => ∫ x in (0:ℝ)..1, w x * truncation L v n x)
      atTop (𝓝 (∫ x in (0:ℝ)..1, w x * g p x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => w x * g p x)
      (Eventually.of_forall fun n => (intTrunc r t n).aestronglyMeasurable) ?_ (intG r) ?_
    · refine Eventually.of_forall fun n => Eventually.of_forall ?_
      rw [uIoc_of_le zero_le_one]
      intro x hx
      have xi := Ioc_subset_Icc_self hx
      have wp := (r.pw x xi).le
      have m := cap r t xi n
      rw [Real.norm_of_nonneg (mul_nonneg wp m.1)]
      exact mul_le_mul_of_nonneg_left m.2 wp
    · refine Eventually.of_forall ?_
      rw [uIoc_of_le zero_le_one]
      exact fun x hx => ((uniform r t).tendsto_at (Ioc_subset_Icc_self hx)).const_mul _
  simp_rw [intSum r t] at lim
  exact tendsto_nhds_unique (summable r t).hasSum.tendsto_sum_nat lim ▸ (summable r t).hasSum

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Trace
