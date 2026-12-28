import Arche.Lessons.Astra.AnaEndsTwoEnds2.PowerEval
import Arche.Lessons.Astra.AnaEndsTwoEnds2.Identity

/-! # The hanging chain, the singular end

The second coordinate is the flux x u'. We use derivatives within (0,1],
so the equation at the upper end is one-sided. Values at zero play no
role in the definition of a solution.
-/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Shared

open Arche.Lessons.Astra.AnaEndsTwoEnds2 PowerFormal PowerEval PowerRadius PowerSeries
open Set Filter Topology MeasureTheory

abbrev Fn := ℝ → ℂ
abbrev J := Ioc (0 : ℝ) 1
abbrev K := Icc (0 : ℝ) 1
abbrev μ := volume.restrict K
abbrev H := Lp ℂ 2 μ

def Sol (l : ℂ) (u v : Fn) : Prop :=
  ∀ x ∈ J, HasDerivWithinAt u (v x / (x : ℂ)) J x ∧ HasDerivWithinAt v (-l * u x) J x

def BoundedEnd (u : Fn) : Prop := ∃ C : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ), ‖u x‖ ≤ C

def termB (z : ℂ) (n : ℕ) := (-z)^n / (n.factorial : ℂ)^2
def B (z : ℂ) := ∑' n, termB z n
def Y (l : ℂ) (x : ℝ) := B (l * x)

lemma term_bound {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) (n : ℕ) :
    ‖termB z n‖ ≤ r^n / n.factorial := by
  rw [termB, norm_div, norm_pow, norm_neg, norm_pow, Complex.norm_natCast]
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have hr := (norm_nonneg z).trans h
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) h n)
    (sq_nonneg _)).trans (div_le_div_of_nonneg_left (pow_nonneg hr n)
      (by positivity) (by nlinarith))

lemma sumB (z : ℂ) : HasSum (termB z) (B z) :=
  (Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) (term_bound le_rfl)).hasSum

lemma contB : Continuous B := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  have sub : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖z‖ + 1 :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simp))
  have c : ContinuousOn B {w | ‖w‖ < ‖z‖ + 1} :=
    continuousOn_tsum (f := fun n w ↦ termB w n) (fun n ↦ by unfold termB; fun_prop)
      (Real.summable_pow_div_factorial _) (fun n _ h ↦ term_bound h.le n)
  exact c.continuousAt sub

@[simp] lemma B0 : B 0 = 1 := by
  rw [B, tsum_eq_single 0]
  · simp [termB]
  intro n hn
  simp [termB, zero_pow hn]

@[simp] lemma Y0 (l : ℂ) : Y l 0 = 1 := by simp [Y]
@[simp] lemma Y1 (l : ℂ) : Y l 1 = B l := by simp [Y]

lemma contY (l : ℂ) : Continuous (Y l) :=
  contB.comp (continuous_const.mul Complex.continuous_ofReal)

def series (l : ℂ) : S := PowerSeries.mk (termB l)
def V (l : ℂ) := ev (D (series l))

lemma series_good (l : ℂ) (R : ℝ) : Good R (series l) := by
  apply of_terms
  intro z _
  apply (sumB (l*z)).summable.congr
  intro n
  simp only [term,series,coeff_mk,termB,← neg_mul,mul_pow,div_mul_eq_mul_div]

lemma series_ev (l : ℂ) : ev (series l) = Y l := by
  ext1 x
  apply tsum_congr
  intro n
  simp only [term,series,coeff_mk,termB,← neg_mul,mul_pow,div_mul_eq_mul_div]

/-- Substitution in the differential equation, coefficient by coefficient. -/
lemma recurrence (l : ℂ) (n : ℕ) :
    ((n:ℂ)+1)^2 * termB l (n+1) = -l * termB l n := by
  rw [termB, termB, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (-l)]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

lemma euler_sq (l : ℂ) : D (D (series l)) = series l * (C (-l) * X^1) := by
  ext n
  rw [coeffD, coeffD, ← mul_assoc, ← sq, ← mul_assoc (series l)]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_mul_X_pow, coeff_mul_C, series, coeff_mk, coeff_mk, Nat.cast_succ,
      recurrence, mul_comm]

lemma solY (l : ℂ) : Sol l (Y l) (V l) := by
  intro x hx
  have h : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have good := series_good l 2
  have a := evD good h
  have b := evD good.euler h
  rw [euler_sq, evMul good (monoGood _ _ _) h, evCM, pow_one, series_ev] at b
  rw [series_ev] at a
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  rw [show Y l x * (-l*x) / (x : ℂ) = -l * Y l x by field_simp] at b
  exact ⟨a.hasDerivWithinAt,b.hasDerivWithinAt⟩

/-- An explicit factor of x in B(λx) - 1. -/
lemma first_order (l : ℂ) :
    ∃ f : Fn, ContinuousAt f 0 ∧ ∀ x : ℝ, Y l x = 1 + x * f x := by
  let a : S := PowerSeries.mk fun n ↦ termB l (n+1)
  have tail (z : ℂ) (n : ℕ) : term (series l) z (n+1) = z * term a z n := by
    simp only [term, series, a, coeff_mk, pow_succ]; ring
  have good : Good 2 a := by
    apply of_terms
    intro z hz
    by_cases h : z = 0
    · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        simp [term,h,zero_pow hn]
    have H := (summable_nat_add_iff 1).mpr (((series_good l 2).abs hz).of_norm)
    exact (H.mul_left z⁻¹).congr fun n ↦ by rw [tail, inv_mul_cancel_left₀ h]
  refine ⟨ev a, PowerEval.cont good (by norm_num), ?_⟩
  intro x
  have hc := (series_good l (‖(x:ℂ)‖+1)).abs (z := x) (by linarith)
  rw [← series_ev, ev, hc.of_norm.tsum_eq_zero_add]
  simp only [tail, tsum_mul_left]
  simp [term,series,termB,ev]


/-- Regular subproblems, used only away from the singular endpoint. -/
def trunc (r : ℝ) (hr : 0 < r) (h : r < 1) : Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared.Coeff :=
  ⟨r,1,h,id,fun _ ↦ 1,fun _ hx ↦ hr.trans_le hx.1,continuousOn_const,
    fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt⟩

variable {l : ℂ} {u v : Fn}

lemma Sol.restrict (s : Sol l u v) (r : ℝ) (hr : 0 < r) (h : r < 1) :
    Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared.Sol (trunc r hr h) (fun _ ↦ -l) 0 u v := by
  have sub : (trunc r hr h).I ⊆ J := fun _ hx ↦ ⟨hr.trans_le hx.1, hx.2⟩
  intro x hx
  obtain ⟨a,b⟩ := s x (sub hx)
  refine ⟨?_,?_⟩
  · rw [div_eq_inv_mul] at a
    exact a.mono sub
  · simpa only [Pi.zero_apply, sub_zero] using b.mono sub

def wr (l : ℂ) (u v : Fn) := Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared.W (Y l) (V l) u v 1

lemma const_wr (s : Sol l u v) (x : ℝ) (hx : x ∈ J) :
    Y l x * v x - V l x * u x = wr l u v := by
  let r := x/2
  have hr : 0 < r := half_pos hx.1
  have lt : r < 1 := (half_lt_self hx.1).trans_le hx.2
  have e := Identity.constant continuousOn_const ((solY l).restrict r hr lt) (s.restrict r hr lt)
  exact (e x ⟨(half_lt_self hx.1).le,hx.2⟩).trans (e 1 ⟨lt.le,le_rfl⟩).symm

lemma proportional (s : Sol l u v) (e : wr l u v = 0) :
    ∃ c : ℂ, EqOn u (c • Y l) J := by
  have m : ∀ᶠ t in 𝓝[>] (0:ℝ), Y l t ≠ 0 :=
    ((contY l).continuousAt.eventually_ne (by simp : Y l 0 ≠ 0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,mt,ht⟩ := (m.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)))).exists
  refine ⟨u t / Y l t, fun x hx ↦ ?_⟩
  let r := min t x
  have hr := lt_min ht.1 hx.1
  have lt := lt_of_le_of_lt (min_le_left t x) ht.2
  have tm : t ∈ (trunc r hr lt).I := ⟨min_le_left _ _, ht.2.le⟩
  have xm : x ∈ (trunc r hr lt).I := ⟨min_le_right _ _, hx.2⟩
  obtain ⟨c,he,-⟩ := Identity.multiple continuousOn_const ((solY l).restrict r hr lt)
    (s.restrict r hr lt) (fun hz ↦ mt (hz tm)) tm
    ((const_wr s t ⟨ht.1,ht.2.le⟩).trans e)
  have hc : u t / Y l t = c := (div_eq_iff mt).mpr (he tm)
  rw [hc]
  exact he xm

lemma ratio_deriv (s : Sol l u v) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : Y l x ≠ 0) :
    HasDerivAt (fun t ↦ u t / Y l t) (wr l u v / (x * Y l x ^ 2)) x := by
  have m : J ∈ 𝓝 x := Ioc_mem_nhds hx.1 hx.2
  have d := ((s x (Ioo_subset_Ioc_self hx)).1.hasDerivAt m).fun_div
    (((solY l) x (Ioo_subset_Ioc_self hx)).1.hasDerivAt m) hy
  convert d using 1
  rw [← const_wr s x (Ioo_subset_Ioc_self hx)]
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  field_simp


def remainder (l : ℂ) (u v : Fn) (x : ℝ) :=
  u x / Y l x - wr l u v * (Real.log x : ℂ)

/-- The derivative of the remainder has a continuous extension to zero,
since the factor x in Y - 1 cancels its simple pole. -/
lemma log_deriv (s : Sol l u v) : ∃ f : Fn, ContinuousAt f 0 ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (remainder l u v) (f x) x := by
  obtain ⟨g,c,e⟩ := first_order l
  let k := wr l u v
  let f : Fn := fun x ↦ -k * g x * (1 + Y l x) / Y l x ^ 2
  have cy := (contY l).continuousAt (x := 0)
  have cf : ContinuousAt f 0 :=
    ((continuousAt_const.mul c).mul (continuousAt_const.add cy)).div (cy.pow 2) (by simp)
  have m := cy.eventually_ne (by simp : Y l 0 ≠ 0)
  refine ⟨f,cf,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1),
    m.filter_mono nhdsWithin_le_nhds] with x hx hy
  have d := (ratio_deriv s hx hy).fun_sub ((Real.hasDerivAt_log hx.1.ne').ofReal_comp.const_mul k)
  convert d using 1
  · rfl
  change -k * g x * (1 + Y l x) / Y l x ^ 2 =
    k / (x * Y l x ^ 2) - k * ((x⁻¹ : ℝ) : ℂ)
  rw [Complex.ofReal_inv]
  have xn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  field_simp
  rw [e x]
  ring

lemma bounded_of_regular_deriv {F f : Fn} (c : ContinuousAt f 0)
    (d : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt F (f x) x) : BoundedEnd F := by
  let M := ‖f 0‖ + 1
  have h : ∀ᶠ x in 𝓝 (0:ℝ), ‖f x‖ < M :=
    c.norm.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (d.and (h.filter_mono nhdsWithin_le_nhds))
  have p : 0 < b := hb
  have half : b/2 ∈ Ioo (0:ℝ) b := ⟨half_pos p, half_lt_self p⟩
  refine ⟨M*b + ‖F (b/2)‖, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT p] with x hx
  have le : ‖F x - F (b/2)‖ ≤ M * ‖x - b/2‖ :=
    (convex_Ioo (0:ℝ) b).norm_image_sub_le_of_norm_deriv_le
      (f := F) (fun _ hz ↦ (sub hz).1.differentiableAt)
      (fun _ hz ↦ by rw [(sub hz).1.deriv]; exact (sub hz).2.le) half hx
  have hxb : ‖x - b/2‖ ≤ b := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have small := le.trans (mul_le_mul_of_nonneg_left hxb (show 0 ≤ M by unfold M; positivity))
  exact le_trans (norm_le_norm_sub_add _ _) (add_le_add_left small _)

lemma logarithmic (s : Sol l u v) : BoundedEnd (remainder l u v) := by
  obtain ⟨_,c,d⟩ := log_deriv s
  exact bounded_of_regular_deriv c d

lemma blows_up (s : Sol l u v) (hk : wr l u v ≠ 0) :
    Tendsto (fun x ↦ ‖u x‖) (𝓝[>] (0:ℝ)) atTop := by
  let k := wr l u v
  have pk : 0 < ‖k‖ := norm_pos_iff.mpr hk
  obtain ⟨C,hC⟩ := logarithmic s
  have ne : ∀ᶠ x in 𝓝 (0:ℝ), 1/2 < ‖Y l x‖ :=
    (contY l).continuousAt.norm.eventually (lt_mem_nhds (by norm_num))
  refine tendsto_atTop.mpr fun M ↦ ?_
  have ll := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-((2*M+C)/‖k‖)))
  filter_upwards [hC,ll,ne.filter_mono nhdsWithin_le_nhds] with x hx hl hn
  have e : 2*M+C ≤ ‖k * (Real.log x : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,mul_comm ‖k‖]
    apply (div_le_iff₀ pk).mp
    exact (le_neg.mpr hl).trans (neg_le_abs _)
  have E := norm_le_norm_sub_add (k * (Real.log x : ℂ)) (u x / Y l x)
  rw [norm_sub_rev] at E
  have H := e.trans (E.trans (add_le_add_left hx _))
  have bd : ‖u x / Y l x‖ ≤ 2 * ‖u x‖ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num : (0:ℝ) < 1/2) hn.le).trans
      (by linarith)
  change M ≤ ‖u x‖
  linarith only [H,bd]

lemma bounded_Y (c l : ℂ) : BoundedEnd (c • Y l) := by
  have h : Continuous (c • Y l) := continuous_const.mul (contY l)
  exact ⟨_, (h.continuousAt.norm.eventually
    (ge_mem_nhds (lt_add_one ‖(c • Y l) 0‖))).filter_mono nhdsWithin_le_nhds⟩

lemma BoundedEnd.congr {f g : Fn} (h : BoundedEnd f) (e : EqOn f g J) : BoundedEnd g := by
  obtain ⟨C,m⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [m, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx h'
  rwa [← e h']

/-- The complete dichotomy for solutions at the broken end. -/
theorem classify (s : Sol l u v) :
    (BoundedEnd u ↔ ∃ c : ℂ, EqOn u (c • Y l) J) ∧
    (¬ BoundedEnd u → Tendsto (fun x ↦ ‖u x‖) (𝓝[>] (0:ℝ)) atTop) := by
  have easy : (∃ c : ℂ, EqOn u (c • Y l) J) → BoundedEnd u :=
    fun ⟨c,e⟩ ↦ (bounded_Y c l).congr e.symm
  refine ⟨⟨?_,easy⟩,fun hn ↦ blows_up s (fun h ↦ hn (easy (proportional s h)))⟩
  rintro ⟨M,hM⟩
  by_cases hk : wr l u v = 0
  · exact proportional s hk
  obtain ⟨x,le,gt⟩ := (hM.and ((blows_up s hk).eventually (eventually_gt_atTop M))).exists
  exact (not_lt_of_ge le gt).elim

lemma zeros_solution (l : ℂ) :
    (∃ u v, Sol l u v ∧ BoundedEnd u ∧ ¬ EqOn u 0 J ∧ u 1 = 0) ↔ B l = 0 := by
  have j : (1:ℝ) ∈ J := ⟨one_pos,le_rfl⟩
  constructor
  · rintro ⟨u,v,s,h,n,e⟩
    obtain ⟨c,hc⟩ := (classify s).1.mp h
    have ne : c ≠ 0 := fun h ↦ n (by simpa [h] using hc)
    rw [hc j,Pi.smul_apply,smul_eq_mul,Y1] at e
    exact (mul_eq_zero.mp e).resolve_left ne
  · intro e
    refine ⟨Y l, V l, solY l, by simpa using bounded_Y 1 l, ?_, by rwa [Y1]⟩
    intro eq
    have h := (contY l).continuousAt.eventually_ne (by simp : Y l 0 ≠ 0)
    obtain ⟨x,hx,hx'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)))).exists
    exact hx (eq hx')

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Shared
