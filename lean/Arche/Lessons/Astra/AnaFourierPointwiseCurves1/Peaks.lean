import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Residual

/-! # Extrema on small closed intervals -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Peaks

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared Residual Gibbs

def values (f : Fn) (n : ℕ) (x : ℝ) := (S f n x).re
def window (c η : ℝ) := Icc (c-η) (c+η)
def high (l r : ℂ) := r.re + (G-1/2)*(r-l).re
def low (l r : ℂ) := l.re - (G-1/2)*(r-l).re

lemma realS {f : Fn} (hf : Per f) (h : ∀ x, (f x).im = 0) (n : ℕ) (x : ℝ) :
    (S f n x).im = 0 := by
  rw [Kernel.formula hf,← Complex.imCLM_apply,← Complex.imCLM.intervalIntegral_comp_comm
    (Localize.ri hf n x 0 (1/2))]
  simp [Complex.mul_im,h]

lemma cont (f : Fn) (n : ℕ) : Continuous (values f n) := by
  unfold values S
  fun_prop

lemma attained (f : Fn) (n : ℕ) (c : ℝ) {η : ℝ} (p : 0 < η) :
    ∃ a b, IsGreatest (values f n '' window c η) a ∧ IsLeast (values f n '' window c η) b := by
  have t : c-η ≤ c+η := by linarith
  obtain ⟨x,hx,u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr t) (cont f n).continuousOn
  obtain ⟨y,hy,v⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr t) (cont f n).continuousOn
  exact ⟨_,_,⟨⟨x,hx,rfl⟩,by rintro _ ⟨j,hj,rfl⟩;exact u hj⟩,
    ⟨⟨y,hy,rfl⟩,by rintro _ ⟨j,hj,rfl⟩;exact v hj⟩⟩

lemma saw_peak : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 G) ∧
    ∀ᶠ n in atTop, (∀ x, -t n ≤ s n x ∧ s n x ≤ t n) ∧
      ∃ u, 0 < u ∧ u ≤ 1 / width n ∧ s n u = t n ∧ s n (-u) = -t n := by
  have a := gibbs
  simp only [partialSum,Complex.ofReal_re] at a
  obtain ⟨_,_,_,⟨t,mt,lt⟩,_,_,loc⟩ := a
  refine ⟨t,lt,?_⟩
  filter_upwards [loc] with n hn
  have h (x) : s n x ≤ t n := (mt n).2 ⟨x,rfl⟩
  have e (x) : -t n ≤ s n x := neg_le.mp (by simpa [Away.odd] using h (-x))
  obtain ⟨x,hx⟩ := (mt n).1
  have eq : s n (Int.fract x) = t n := by
    have d := ((s_per n).int_mul ⌊x⌋) (Int.fract x)
    rw [← d,← hx]
    congr 1
    rw [← Int.self_sub_floor]
    ring
  obtain ⟨p,q⟩ := hn.2 _ (Int.fract_nonneg x) (Int.fract_lt_one x) (by rw [eq];exact h)
  exact ⟨fun x ↦ ⟨e x,h x⟩,Int.fract x,p,q,eq,by rw [Away.odd,eq]⟩

lemma hi (l r : ℂ) : high l r = (middle l r).re + (r-l).re * G := by
  simp [high,middle]; ring
lemma lo (l r : ℂ) : low l r = (middle l r).re - (r-l).re * G := by
  simp [low,middle]; ring


variable {f g : Fn} {c δ M η ε : ℝ} {l r : ℂ}

lemma window_iff {x : ℝ} : x ∈ window c η ↔ |x-c| ≤ η := by
  simp only [window,mem_Icc,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

lemma local_control (d : Data f c δ l r g M) (p : 0 < δ) (e : 0 < ε) :
    ∃ η₀ ∈ Ioo (0:ℝ) δ, ∀ᶠ n in atTop, ∀ x ∈ window c η₀,
      |values f n x - (middle l r).re - (r-l).re * s n (x-c)| ≤ ε/2 := by
  let η₀ := min (δ/2) (ε/(4*M))
  have u := d.pos
  have v : 0 < η₀ := lt_min (half_pos p) (by positivity)
  have w : η₀ ≤ δ/2 := min_le_left _ _
  refine ⟨η₀,⟨v,w.trans_lt (half_lt_self p)⟩,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (d.uniform _ (half_pos p) (half_lt_self p)) (ε/4) (by positivity)] with n hn x hx
  have b := window_iff.mp hx
  have a : x ∈ core c δ (δ/2) := core_iff.mpr (b.trans (by linarith))
  have z := hn x a
  rw [dist_comm,dist_eq_norm] at z
  have l1 := d.lip x trivial c trivial
  rw [d.center] at l1
  have l2 : M * |x-c| ≤ ε/4 := by
    have q := (le_div_iff₀ (by positivity : 0 < 4*M)).mp
      (b.trans (show η₀ ≤ ε/(4*M) from min_le_right _ _))
    linarith
  have t := (Complex.abs_re_le_norm (rest f c (r-l) n x - middle l r)).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans (add_le_add z.le (l1.trans l2)))
  simp only [rest,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero] at t
  unfold values
  rw [sub_right_comm]
  exact t.trans (by linarith)

theorem extrema (d : Data f c δ l r g M) (p : 0 < δ) (j : 0 < (r-l).re) (e : 0 < ε) :
    ∃ η₀ ∈ Ioo (0:ℝ) δ, ∀ η ∈ Ioc (0:ℝ) η₀, ∀ᶠ n in atTop,
      ∃ a b, IsGreatest (values f n '' window c η) a ∧
        IsLeast (values f n '' window c η) b ∧
        |a - high l r| ≤ ε ∧ |b - low l r| ≤ ε := by
  obtain ⟨η₀,z,ctrl⟩ := local_control d p e
  obtain ⟨t,mt,peaks⟩ := saw_peak
  refine ⟨η₀,z,fun η h ↦ ?_⟩
  have q := h.1
  filter_upwards [ctrl,peaks,(shrinks 1).eventually (ge_mem_nhds q),
    Metric.tendsto_nhds.mp (mt.const_mul (r-l).re) (ε/2) (half_pos e)]
    with n B A small err
  rw [Real.dist_eq,abs_lt] at err
  obtain ⟨a,b,ha,hb⟩ := attained f n c q
  obtain ⟨x,xt,xe⟩ := ha.1
  obtain ⟨y,yt,ye⟩ := hb.1
  obtain ⟨u,u0,un,up,dn⟩ := A.2
  have t1 : c+u ∈ window c η := by
    rw [window_iff,add_sub_cancel_left,abs_of_pos u0]
    exact un.trans small
  have t2 : c-u ∈ window c η := by
    rw [window_iff,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos u0]
    exact un.trans small
  have full {x : ℝ} (hx : x ∈ window c η) := abs_le.mp (B x
    (window_iff.mpr ((window_iff.mp hx).trans h.2)))
  have a1 := full xt
  have a2 := full t1
  have b1 := full yt
  have b2 := full t2
  rw [add_sub_cancel_left,up] at a2
  rw [sub_right_comm c u c,sub_self,zero_sub,dn] at b2
  have ax := mul_le_mul_of_nonneg_left (A.1 (x-c)).2 j.le
  have by' := mul_le_mul_of_nonneg_left (A.1 (y-c)).1 j.le
  have au := ha.2 (mem_image_of_mem _ t1)
  have bu := hb.2 (mem_image_of_mem _ t2)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · rw [hi,abs_le]
    constructor <;> linarith
  rw [lo,abs_le]
  constructor <;> linarith

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Peaks
