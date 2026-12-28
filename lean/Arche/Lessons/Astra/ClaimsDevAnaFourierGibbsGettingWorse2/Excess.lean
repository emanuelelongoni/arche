import Arche.Lessons.FourierPointwise.Jump

open Filter Topology Set
open Arche.Lessons.FourierPointwise Shared Kernel Gibbs Jump
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Excess

variable {δ : ℝ} {f : ℝ → ℝ}

def g (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 7 else if 1 ≤ x then 3 else f x

lemma interior {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : g f x = f x := by
  simp [g,not_le.mpr hx.1,not_le.mpr hx.2]

lemma regular (hf : Function.Periodic f 1) (hc : ContDiffOn ℝ 1 f (Ioo 0 1))
    (hd : 0 < δ) (hl : ∀ x ∈ Ico (-δ) 0, f x = 3) (hr : ∀ x ∈ Ioc (0:ℝ) δ, f x = 7) :
    ContDiffOn ℝ 1 (g f) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl|hx'
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (7:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hd,gt_mem_nhds (zero_lt_one (α := ℝ))] with y hy hy1
    rcases le_or_gt y 0 with h|h
    · simp [g,h]
    · exact (interior ⟨h,hy1⟩).trans (hr y ⟨h,hy.le⟩)
  rcases hx.2.eq_or_lt with rfl|hx''
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (3:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show 1-δ < 1 by linarith),lt_mem_nhds (zero_lt_one (α := ℝ))]
      with y hy hy0
    rcases le_or_gt 1 y with h|h
    · simp [g,h,not_le.mpr hy0]
    · rw [interior ⟨hy0,h⟩,← sub_add_cancel y 1,hf]
      exact hl _ ⟨by linarith,by linarith⟩
  · apply ContDiffAt.contDiffWithinAt
    apply (hc.contDiffAt (Ioo_mem_nhds hx' hx'')).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx' hx''] with y hy
    exact interior hy

def F (f : ℝ → ℝ) (x : ℝ) := (f x : ℂ)

def top (f : ℝ → ℝ) (N : ℕ) (x : ℝ) := (S (F f) N x).re

lemma compactMax (f : ℝ → ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 δ, top f N y ≤ top f N x := by
  have c : Continuous (top f N) := by unfold top S; fun_prop
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd.le) c.continuousOn
  exact ⟨x,hx,fun _ hy => h hy⟩

theorem excess_of_a_jump (hf : Function.Periodic f 1) (hc : ContDiffOn ℝ 1 f (Ioo 0 1))
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hl : ∀ x ∈ Ico (-δ) 0, f x = 3)
    (hr : ∀ x ∈ Ioc (0:ℝ) δ, f x = 7) :
    Tendsto (fun N => S (F f) N 0) atTop (𝓝 5) ∧
    ∃ M : ℕ → ℝ, (∀ N, IsGreatest (top f N '' Icc 0 δ) (M N)) ∧
      (∀ᶠ N in atTop, IsGreatest (top f N '' Ioo 0 δ) (M N)) ∧
      Tendsto M atTop (𝓝 (7 + 4*(G - 1/2))) := by
  obtain ⟨L,hlip⟩ := (regular hf hc hd hl hr).exists_lipschitzOnWith
    one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hg : ∀ x ∈ Icc (0:ℝ) (0+1), ∀ y ∈ Icc (0:ℝ) (0+1),
      |g f x - g f y| ≤ (L:ℝ) * |x-y| := by
    rw [zero_add]
    intro x hx y hy
    simpa only [Real.dist_eq] using hlip.dist_le_mul x hx y hy
  have per : Function.Periodic (F f) 1 := fun x => by simp only [F,hf x]
  have hfg : ∀ x ∈ Ioo (0:ℝ) (0+1), F f x = (g f x : ℂ) := by
    rw [zero_add]
    intro x hx
    rw [interior hx]; rfl
  let u := F (h (g f) 0)
  have pu : Function.Periodic u 1 := fun x => by simp only [u,F,h_per _ _ x]
  have uni := (Absolutely.absolutely pu (L := (L:ℝ) + |g f 0 - g f (0+1)|)
    (α := 1) (by norm_num) fun x y => by
      unfold u F
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.rpow_one]
      exact h_lip hg x y).2
  have ea : g f 0 = 7 := by simp [g]
  have eb : g f (0+1) = 3 := by norm_num [g]
  have eq (N : ℕ) (x : ℝ) :
      S (F f) N x = S u N x + 4 * (s N x : ℂ) := by
    rw [S_split per hfg hg,partialSum,ea,eb,sub_zero]
    norm_num [u,F]
    rfl
  have localU (x : ℝ) (hx : x ∈ Icc 0 δ) : u x = ((5 + 4*x : ℝ) : ℂ) := by
    have gx : g f x = 7 := by
      rcases hx.1.eq_or_lt with rfl|h0
      · exact ea
      · rw [interior ⟨h0,by linarith [hx.2]⟩,hr x ⟨h0,hx.2⟩]
    unfold u F
    rw [h_on _ _ 0 (by simpa using hx.1) (by norm_num; linarith [hx.2]),
      Int.cast_zero, sub_zero, rest, ea,eb,gx]
    ring_nf
  have zero : Tendsto (fun N => S (F f) N 0) atTop (𝓝 5) := by
    have a := uni.tendsto_at 0
    rw [localU 0 ⟨le_rfl,hd.le⟩] at a
    simpa [eq,s,sines] using a
  have endpoint (x : ℝ) (hx : x ∈ Icc 0 δ) :
      Tendsto (fun N => top f N x) atTop (𝓝 (5 + 4*x + 4*w x)) := by
    have a := uni.tendsto_at x
    rw [localU x hx] at a
    have b := a.add (((Complex.continuous_ofReal.tendsto _).comp (converge x)).const_mul (4:ℂ))
    simpa [Function.comp_def,top,eq] using (Complex.continuous_re.tendsto _).comp b

  choose x hx hm using compactMax f hd
  let M := fun N => top f N (x N)
  have peak (N) : IsGreatest (top f N '' Icc 0 δ) (M N) := by
    refine ⟨⟨_,hx N,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm N y hy
  have lim : Tendsto M atTop (𝓝 (7 + 4*(G - 1/2))) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      have a := (jump per hfg hg).1
      rw [ea,eb,show (7:ℝ) + (G-1/2)*(7-3) = 7+4*(G-1/2) by ring] at a
      have low := (Complex.continuous_re.tendsto _).comp a
      rw [Complex.ofReal_re] at low
      have dz : Tendsto (fun N : ℕ => 1 / (2*N+1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
      filter_upwards [low.eventually (lt_mem_nhds hb),dz.eventually (gt_mem_nhds hd)] with N hN hδ
      exact lt_of_lt_of_le hN (hm N (0+1/(2*N+1)) ⟨by positivity,by simpa using hδ.le⟩)
    · intro b hb
      let ε := (b-(7+4*(G-1/2)))/8
      have he : 0 < ε := by unfold ε; linarith
      filter_upwards [Metric.tendstoUniformly_iff.mp uni ε he,
        J_lim.eventually (gt_mem_nhds (show G < G+ε by linarith))] with N hN hJ
      have e := hN (x N)
      rw [dist_comm,dist_eq_norm,localU _ (hx N)] at e
      have r := (Complex.abs_re_le_norm _).trans_lt e
      rw [Complex.sub_re,Complex.ofReal_re] at r
      have l := (left_half N (hx N).1 ((hx N).2.trans hd')).2
      unfold M top
      rw [eq]
      norm_num
      unfold ε at *
      linarith [(abs_lt.mp r).2]
  refine ⟨zero,M,peak,?_,lim⟩
  have e := endpoint 0 ⟨le_rfl,hd.le⟩
  have a := endpoint δ ⟨hd.le,le_rfl⟩
  rw [w_zero] at e
  rw [w_in hd (by linarith)] at a
  have gt := G_big
  filter_upwards [e.eventually_lt lim (by linarith),a.eventually_lt lim (by linarith)]
    with N h0 hδ
  have xi : x N ∈ Ioo 0 δ := by
    refine ⟨(hx N).1.lt_of_ne ?_,(hx N).2.lt_of_ne ?_⟩
    · intro eq'
      change top f N 0 < top f N (x N) at h0
      rw [eq'] at h0
      exact lt_irrefl _ h0
    · intro eq'
      change top f N δ < top f N (x N) at hδ
      rw [eq'] at hδ
      exact lt_irrefl _ hδ
  exact ⟨⟨_,xi,rfl⟩,fun _ hy => (peak N).2 (image_mono Ioo_subset_Icc_self hy)⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Excess
end
