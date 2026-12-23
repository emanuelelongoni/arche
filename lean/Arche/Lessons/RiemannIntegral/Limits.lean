import Mathlib
import Arche.Lessons.RiemannIntegral.Defs
open Set Filter
open scoped Topology
namespace Arche.Lessons.RiemannIntegral.Limits
open Arche.Lessons.RiemannIntegral.Defs
variable {a b e : ℝ} {f g : ℝ → ℝ}

lemma perturb (h : Bounded g a b) (near : ∀ t ∈ Icc a b, |f t - g t| ≤ e)
    (p : Partition a b) :
    lower g p - e*(b-a) ≤ lower f p ∧ upper f p ≤ upper g p + e*(b-a) := by
  induction p with
  | @one x y hxy =>
    have l : lo g x y - e ≤ lo f x y := le_lo hxy.le fun t ht => by
      linarith [(h.bounds ht).1,(abs_le.mp (near t ht)).1]
    have r : hi f x y ≤ hi g x y + e := hi_le hxy.le fun t ht => by
      linarith [(h.bounds ht).2,(abs_le.mp (near t ht)).2]
    have d := sub_nonneg.mpr hxy.le
    change lo g x y * (y-x) - _ ≤ lo f x y * (y-x) ∧
      hi f x y * (y-x) ≤ hi g x y * (y-x) + _
    rw [← sub_mul, ← add_mul]
    exact ⟨mul_le_mul_of_nonneg_right l d,mul_le_mul_of_nonneg_right r d⟩
  | @join x y z p q L R =>
    obtain ⟨l,r⟩ := L (h.sub le_rfl q.lt.le) (fun t ht => near t (Icc_subset_Icc le_rfl q.lt.le ht))
    obtain ⟨u,v⟩ := R (h.sub p.lt.le le_rfl) (fun t ht => near t (Icc_subset_Icc p.lt.le le_rfl ht))
    change lower g p + lower g q - _ ≤ lower f p + lower f q ∧
      upper f p + upper f q ≤ upper g p + upper g q + _
    constructor <;> linarith

lemma estimate (hf : Bounded f a b) (hg : Integrable g a b)
    (near : ∀ t ∈ Icc a b, |f t - g t| ≤ e) :
    |integral g a b - integral f a b| ≤ e*(b-a) := by
  by_contra! h
  obtain ⟨p,hp⟩ := hg.2 _ (sub_pos.mpr h)
  obtain ⟨l,r⟩ := perturb hg.1 near p
  obtain ⟨u,v⟩ := enclosure hf p
  obtain ⟨i,j⟩ := enclosure hg.1 p
  exact (not_le.mpr hp) (sub_le_iff_le_add.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- ana.integral.uniform-limit.proof -/
theorem uniformLimit (hab : a < b) (F : ℕ → ℝ → ℝ)
    (h : ∀ n, Integrable (F n) a b)
    (u : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, |F n t - f t| ≤ ε) :
    Integrable f a b ∧ Tendsto (fun n => integral (F n) a b) atTop (𝓝 (integral f a b)) ∧
    ((∀ n, ContinuousOn (F n) (Icc a b)) → ContinuousOn f (Icc a b)) := by
  have bf : Bounded f a b := by
    obtain ⟨n,hn⟩ := (u 1 one_pos).exists
    obtain ⟨M,hM⟩ := (h n).1
    refine ⟨M+1, fun t ht => ?_⟩
    obtain ⟨l,r⟩ := abs_le.mp (hM t ht)
    obtain ⟨i,j⟩ := abs_le.mp (hn t ht)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have len := sub_pos.mpr hab
  refine ⟨⟨bf,?_⟩,?_,?_⟩
  · intro ε he
    let δ := ε / (1+2*(b-a))
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨n,hn⟩ := (u δ hd).exists
    obtain ⟨p,hp⟩ := (h n).2 δ hd
    obtain ⟨l,r⟩ := perturb (f := f) (h n).1 (fun t ht => by rw [abs_sub_comm]; exact hn t ht) p
    have eq : δ*(1+2*(b-a)) = ε := div_mul_cancel₀ _ (by positivity)
    exact ⟨p,by linarith⟩
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [u (ε/2/(b-a)) (by positivity)] with n hn
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (estimate bf (h n) (fun t ht => by rw [abs_sub_comm]; exact hn t ht))
    rw [div_mul_cancel₀ _ len.ne']
    linarith
  · intro c x hx
    refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := (u (ε/3) (by positivity)).exists
    obtain ⟨δ,hd,H⟩ := Metric.continuousWithinAt_iff.mp (c n x hx) (ε/3) (by positivity)
    refine ⟨δ,hd,fun y hy dy => ?_⟩
    have step := H hy dy
    rw [Real.dist_eq] at step ⊢
    obtain ⟨i,j⟩ := abs_le.mp (hn x hx)
    obtain ⟨k,l⟩ := abs_le.mp (hn y hy)
    obtain ⟨r,s⟩ := abs_lt.mp step
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

open intervalIntegral
noncomputable def tent (n : ℕ) (x : ℝ) :=
  (n:ℝ)^2 * max 0 (min x (2/(n:ℝ)-x))

lemma ct (n : ℕ) : Continuous (tent n) := by unfold tent; fun_prop

lemma area (n : ℕ) (hn : 2 ≤ n) : (∫ x in (0:ℝ)..1, tent n x) = 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  let r := 1/(n:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have db : 2/(n:ℝ) = 2*r := by unfold r; ring
  have top : 2*r ≤ 1 := by rw [← db,div_le_iff₀ pos]; linarith
  have left : (∫ x in (0:ℝ)..r, tent n x) = 1/2 := by
    calc
      _ = ∫ x in (0:ℝ)..r, (n:ℝ)^2*x := by
        apply integral_congr
        rw [uIcc_of_le hr.le]
        intro x hx
        unfold tent
        rw [db,min_eq_left (by linarith [hx.2] : x ≤ 2*r-x),max_eq_right hx.1]
      _ = _ := by rw [integral_const_mul,integral_id]; unfold r; field_simp; ring
  have right : (∫ x in r..2*r, tent n x) = 1/2 := by
    have e := integral_comp_sub_left (a := (0:ℝ)) (b := r) (tent n) (2*r)
    rw [sub_zero,show 2*r-r = r by ring] at e
    rw [← e,← left]
    apply integral_congr
    intro x _
    unfold tent
    simp only [db,sub_sub_cancel,min_comm]
  have rest : (∫ x in 2*r..1, tent n x) = 0 := by
    trans ∫ _ in 2*r..1, (0:ℝ)
    · apply integral_congr
      rw [uIcc_of_le top]
      intro x hx
      unfold tent
      rw [db,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx.1)),mul_zero]
    simp
  have i := (ct n).intervalIntegrable (μ := MeasureTheory.volume)
  rw [← integral_add_adjacent_intervals (i 0 (2*r)) (i (2*r) 1),
    ← integral_add_adjacent_intervals (i 0 r) (i r (2*r)),left,right,rest]
  norm_num

/-- ana.integral.false-pointwise.witness -/
theorem spikes :
    (∀ n, Continuous (tent n)) ∧ (∀ n ≥ 2, (∫ x in (0:ℝ)..1, tent n x) = 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => tent n x) atTop (𝓝 0)) ∧
    Continuous (fun _ : ℝ => (0:ℝ)) ∧
    ¬ Tendsto (fun n => ∫ x in (0:ℝ)..1, tent n x) atTop
      (𝓝 (∫ _ in (0:ℝ)..1, (0:ℝ))) := by
  refine ⟨ct,area,?_,continuous_const,?_⟩
  · intro x hx
    apply tendsto_const_nhds.congr'
    rcases hx.1.eq_or_lt with h|h
    · subst x
      exact Eventually.of_forall fun n => by simp [tent]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/x))]
      with n hn
    have p : (0:ℝ) < n := lt_trans (by positivity) hn
    have le : 2/(n:ℝ) ≤ x := (div_le_iff₀ p).mpr (by linarith [(div_lt_iff₀ h).mp hn])
    simp only [tent,max_eq_left ((min_le_right x _).trans (sub_nonpos.mpr le)),mul_zero]
  · intro h
    have one : Tendsto (fun n => ∫ x in (0:ℝ)..1, tent n x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun n hn => (area n hn).symm)
    simpa using tendsto_nhds_unique one h
end Arche.Lessons.RiemannIntegral.Limits
