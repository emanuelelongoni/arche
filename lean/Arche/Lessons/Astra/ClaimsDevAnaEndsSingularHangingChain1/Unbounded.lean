import Mathlib

open Set Filter Topology Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Unbounded

def term (l : ℝ) (n : ℕ) (x : ℝ) := (-l*x)^n / (n.factorial : ℝ)^2
def B (l x : ℝ) := ∑' n, term l n x
private def D (l : ℝ) (n : ℕ) (x : ℝ) := -l * term l n x / ((n:ℝ)+1)

private theorem series_deriv (l : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (term l (n+1)) (D l n x) x ∧
    HasDerivAt (fun t => t * D l n t) (-l * term l n x) x := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hd : HasDerivAt (term l (n+1)) (D l n x) x := by
    unfold D term
    convert! ((((hasDerivAt_id' x).const_mul (-l)).fun_pow (n+1)).div_const
      (((n+1).factorial:ℝ)^2)) using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  refine ⟨hd, ?_⟩
  have he : (fun t => t * D l n t) = fun t => ((n:ℝ)+1) * term l (n+1) t := by
    ext t
    unfold D term
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  rw [he]
  convert! hd.const_mul ((n:ℝ)+1) using 1
  unfold D
  field_simp


private def J := Ioo (-2:ℝ) 2
private def major (l : ℝ) (n : ℕ) := (|l| * 2)^n / (n.factorial : ℝ)

private lemma majorizes (l : ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ J) :
    ‖term l n t‖ ≤ major l n := by
  have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold term major
  rw [Real.norm_eq_abs, abs_div, abs_pow,abs_mul,abs_neg]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg l)) _)
    (by linarith) (by nlinarith [le_abs_self ((n.factorial:ℝ)^2)])

private lemma term_summable (l t : ℝ) (ht : t ∈ J) : Summable (fun n => term l n t) :=
  .of_norm_bounded (Real.summable_pow_div_factorial (|l| * 2)) (fun n => majorizes l n t ht)

private def P (l x : ℝ) := x * ∑' n, D l n x
private theorem series (l x : ℝ) (hx : x ∈ J) :
    HasDerivAt (B l) (∑' n, D l n x) x ∧ HasDerivAt (P l) (-l * B l x) x := by
  have hm : Summable (fun n => |l| * major l n) :=
    (Real.summable_pow_div_factorial (|l| * 2)).mul_left |l|
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ J) : ‖-l * term l n t‖ ≤ |l| * major l n := by
    rw [norm_mul, norm_neg,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (majorizes l n t ht) (abs_nonneg l)
  have hb' (n : ℕ) (t : ℝ) (ht : t ∈ J) : ‖D l n t‖ ≤ |l| * major l n := by
    rw [D, norm_div]
    apply le_trans _ (hb n t ht)
    exact div_le_self (norm_nonneg _) (by rw [Real.norm_of_nonneg (by positivity)]; simp)
  constructor
  · have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n => term l (n+1))
      (g' := D l) hm isOpen_Ioo isPreconnected_Ioo
      (fun n t _ => (series_deriv l n t).1) hb' hx
      ((summable_nat_add_iff 1).mpr (term_summable l x hx)) hx
    apply (hd.const_add (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [B, (term_summable l t ht).tsum_eq_zero_add]
    simp [term]
  · have hs : Summable (fun n => D l n x) := .of_norm_bounded hm (fun n => hb' n x hx)
    have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n t => t * D l n t)
      (g' := fun n t => -l * term l n t) hm isOpen_Ioo isPreconnected_Ioo
      (fun n t _ => (series_deriv l n t).2) hb hx (hs.mul_left x) hx
    simpa only [P,B,tsum_mul_left] using! hd


private abbrev I := Ioc (0:ℝ) 1
private def Sol (l : ℝ) (u p : ℝ → ℝ) :=
  ∀ x ∈ I, HasDerivWithinAt u (p x / x) I x ∧ HasDerivWithinAt p (-l * u x) I x

private theorem basic (l : ℝ) : Sol l (B l) (P l) ∧ ContinuousAt (B l) 0 ∧ B l 0 = 1 := by
  have h : (0:ℝ) ∈ J := by norm_num [J]
  refine ⟨?_, (series l 0 h).1.continuousAt, ?_⟩
  · intro x hx
    obtain ⟨hd,hp⟩ := series l x (by unfold J; constructor <;> linarith [hx.1,hx.2])
    refine ⟨?_,hp.hasDerivWithinAt⟩
    rw [P, mul_div_cancel_left₀ _ hx.1.ne']
    exact hd.hasDerivWithinAt
  · rw [B, (term_summable l 0 h).tsum_eq_zero_add]
    simp [term]

variable {l : ℝ} {u p : ℝ → ℝ}

private theorem unique (hu : Sol l u p) {a : ℝ} (ha : a ∈ I)
    (hu0 : u a = 0) (hp0 : p a = 0) (x : ℝ) (hx : x ∈ Icc a 1) : u x = 0 := by
  let F := fun t => (u t,p t)
  let G := fun t => (p t / t, -l * u t)
  have hd t (ht : t ∈ Icc a 1) : HasDerivWithinAt F (G t) I t := by
    obtain ⟨h1,h2⟩ := hu t ⟨ha.1.trans_le ht.1,ht.2⟩
    exact h1.prodMk h2
  have hc : ContinuousOn F (Icc a 1) := fun t ht =>
    (hd t ht).continuousWithinAt.mono (fun _ hv => ⟨ha.1.trans_le hv.1,hv.2⟩)
  have hg t (ht : t ∈ Ico a 1) : HasDerivWithinAt F (G t) (Ici t) t :=
    ((hd t ⟨ht.1,ht.2.le⟩).hasDerivAt (Ioc_mem_nhds (ha.1.trans_le ht.1) ht.2)).hasDerivWithinAt
  have hm t (ht : t ∈ Ico a 1) : ‖G t‖ ≤ max a⁻¹ |l| * ‖F t‖ + 0 := by
    rw [add_zero,Prod.norm_def]
    have ht0 := ha.1.trans_le ht.1
    have ha0 := ha.1
    change max ‖p t / t‖ ‖-l * u t‖ ≤ _
    rw [norm_div, norm_mul, norm_neg, Real.norm_of_nonneg ht0.le, div_eq_inv_mul]
    exact max_le (mul_le_mul ((inv_anti₀ ha0 ht.1).trans (le_max_left a⁻¹ |l|)) (norm_snd_le (F t)) (norm_nonneg _)
        (le_max_of_le_right (abs_nonneg _)))
      (mul_le_mul (le_max_right _ _) (norm_fst_le (F t)) (norm_nonneg _)
        (le_max_of_le_right (abs_nonneg _)))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hg
    (show ‖F a‖ ≤ 0 by simp [F,hu0,hp0]) hm x hx
  rw [gronwallBound_ε0,zero_mul] at h
  exact norm_le_zero_iff.mp ((norm_fst_le (F x)).trans h)

private theorem wronskian (hu : Sol l u p) :
    ∃ k, ∀ x ∈ I, p x * B l x - u x * P l x = k := by
  let W := p * B l - u * P l
  have h t (ht : t ∈ I) : HasDerivWithinAt W 0 I t := by
    obtain ⟨h1,h2⟩ := hu t ht
    obtain ⟨h3,h4⟩ := (basic l).1 t ht
    convert! (h2.mul h3).sub (h1.mul h4) using 1
    ring
  have hc : ContinuousOn W I := fun x hx => (h x hx).continuousWithinAt
  have hd t (ht : t ∈ interior I) := (h t (interior_subset ht)).mono interior_subset
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _) hc hd (fun _ _ => le_rfl)
  have hn := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _) hc hd (fun _ _ => le_rfl)
  refine ⟨W 1,fun x hx => le_antisymm (hm hx ⟨zero_lt_one,le_rfl⟩ hx.2)
    (hn hx ⟨zero_lt_one,le_rfl⟩ hx.2)⟩

private theorem dependent (hu : Sol l u p)
    (hw : ∀ x ∈ I, p x * B l x - u x * P l x = 0)
    (r : ℝ) (hr : r ∈ I) (hb : ∀ x ∈ Ioc 0 r, 1/2 < B l x) :
    ∃ c : ℝ, ∀ x ∈ I, u x = c * B l x := by
  let c := fun t => u t / B l t
  have h t (ht : t ∈ Ioc 0 r) (x : ℝ) (hx : x ∈ Icc t 1) :
      u x = c t * B l x := by
    have ht' : t ∈ I := ⟨ht.1,ht.2.trans hr.2⟩
    have hB : B l t ≠ 0 := by linarith [hb t ht]
    have hd : Sol l (fun a => u a - c t * B l a) (fun a => p a - c t * P l a) := by
      intro a ha
      obtain ⟨h1,h2⟩ := hu a ha
      obtain ⟨h3,h4⟩ := (basic l).1 a ha
      constructor
      · convert! h1.sub (h3.const_mul (c t)) using 1
        ring
      · convert! h2.sub (h4.const_mul (c t)) using 1
        ring
    apply sub_eq_zero.mp
    exact unique hd ht' (by simp [c,hB]) (by
      dsimp [c]
      field_simp
      linarith [hw t ht']) x hx
  refine ⟨c r, fun x hx => ?_⟩
  rcases le_total r x with he|he
  · exact h r ⟨hr.1,le_rfl⟩ x ⟨he,hx.2⟩
  · have hr' := h x ⟨hx.1,he⟩ r ⟨he,hr.2⟩
    have hB : B l r ≠ 0 := by linarith [hb r ⟨hr.1,le_rfl⟩]
    have heq : c r = c x := (div_eq_iff hB).mpr hr'
    rw [heq]
    exact h x ⟨hx.1,he⟩ x ⟨le_rfl,hx.2⟩


private theorem diverge (hu : Sol l u p) {k : ℝ} (hk : k ≠ 0)
    (hw : ∀ x ∈ I, p x * B l x - u x * P l x = k)
    (r : ℝ) (hr : r ∈ I) (hb : ∀ x ∈ Ioc 0 r, B l x ∈ Ioo (1/2) 2) :
    Tendsto (fun x => |u x|) (𝓝[>] 0) atTop := by
  let Q := fun x => u x / B l x / k
  let H := fun x => Q x - log x / 4
  let H' := fun x => 1 / (x * (B l x)^2) - x⁻¹ / 4
  have sub : Ioc 0 r ⊆ I := fun _ ht => ⟨ht.1,ht.2.trans hr.2⟩
  have hd t (ht : t ∈ Ioc 0 r) : HasDerivWithinAt H (H' t) (Ioc 0 r) t := by
    have ht0 := ht.1.ne'
    have hB : B l t ≠ 0 := by linarith [(hb t ht).1]
    have h1 := (hu t (sub ht)).1
    have h2 := ((basic l).1 t (sub ht)).1
    have hq : HasDerivWithinAt Q (1 / (t * B l t ^ 2)) I t := by
      convert! ((h1.div h2 hB).div_const k) using 1
      field_simp
      linarith [hw t (sub ht)]
    exact (hq.mono sub).sub ((Real.hasDerivAt_log ht0).div_const 4).hasDerivWithinAt
  have hm : MonotoneOn H (Ioc 0 r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := H') (convex_Ioc _ _)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    intro x hx
    have ht := interior_subset hx
    have h0 : 0 < x := ht.1
    have hx0 : 0 < B l x := by linarith [(hb x ht).1]
    have hx1 := (hb x ht).2
    unfold H'
    field_simp
    nlinarith
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hr.1)] with t ht ht'
    exact ⟨ht,le_of_lt ht'⟩
  have hq : Tendsto (fun x => |Q x|) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [he, Real.tendsto_log_nhdsGT_zero.eventually
      (eventually_le_atBot (-4*(b + H r)))] with t ht ht'
    have hh : Q t - log t / 4 ≤ H r := hm ht ⟨hr.1,le_rfl⟩ ht.2
    linarith [neg_le_abs (Q t)]
  have hy : Tendsto (fun x => |B l x|) (𝓝[>] 0) (𝓝 1) := by
    simpa [(basic l).2.2] using ((basic l).2.1.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).abs
  apply ((hq.atTop_mul_const (abs_pos.mpr hk)).atTop_mul_pos zero_lt_one hy).congr'
  filter_upwards [he] with t ht
  have hB : B l t ≠ 0 := by linarith [(hb t ht).1]
  dsimp [Q]
  rw [← abs_mul, ← abs_mul, div_mul_cancel₀ _ hk, div_mul_cancel₀ _ hB]

/-- The pressure x u' is differentiated on the half-open interval, including a
left derivative at the upper endpoint. -/
theorem m5 (l : ℝ) (u : ℝ → ℝ) (hd : DifferentiableOn ℝ u (Ioc 0 1))
    (he : ∀ x ∈ Ioc (0:ℝ) 1,
      HasDerivWithinAt (fun t => t * derivWithin u (Ioc 0 1) t) (-l * u x) (Ioc 0 1) x)
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Ioc (0:ℝ) 1, u x = c * B l x) :
    Tendsto (fun x => |u x|) (𝓝[>] 0) atTop := by
  let p := fun t => t * derivWithin u I t
  have hu : Sol l u p := by
    intro x hx
    refine ⟨?_,he x hx⟩
    rw [show p x / x = derivWithin u I x from mul_div_cancel_left₀ _ hx.1.ne']
    exact (hd x hx).hasDerivWithinAt
  have hy : B l ⁻¹' Ioo (1/2) 2 ∈ 𝓝 0 := (basic l).2.1.preimage_mem_nhds
    (Ioo_mem_nhds (by rw [(basic l).2.2];norm_num) (by rw [(basic l).2.2];norm_num))
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hy
  let r := min s 1
  have hr : r ∈ I := ⟨lt_min hs zero_lt_one,min_le_right _ _⟩
  have hb : ∀ x ∈ Ioc 0 r, B l x ∈ Ioo (1/2) 2 := by
    intro x hx
    apply hsub
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg hx.1.le]
    exact hx.2.trans (min_le_left _ _)
  obtain ⟨k,hk⟩ := wronskian hu
  by_cases hz : k = 0
  · subst k
    exact (hn (dependent hu hk r hr fun x hx => (hb x hx).1)).elim
  exact diverge hu hz hk r hr hb

end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Unbounded
end
