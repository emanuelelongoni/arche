import Mathlib

open Set MeasureTheory Filter Real Polynomial
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Enough

def Stream (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ ∃ M : ℝ, ∀ t > 0, ‖f t‖ ≤ M

noncomputable def price (p : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), exp (-p*t) * f t

private theorem weighted {p : ℝ} (hp : 0 < p) {f} (hf : Stream f) :
    IntegrableOn (fun t => exp (-p*t) * f t) (Ioi 0) := by
  obtain ⟨hc, M, hM⟩ := hf
  exact Integrable.mul_bdd (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0)
    (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hM t ht)

private theorem moments {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0))
    {x : ℝ → ℝ} (hx : Continuous x) (hm : MapsTo x (Ioi 0) (Icc 0 1))
    (hz : ∀ n : ℕ, (∫ t in Ioi 0, w t * x t ^ n) = 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun t => w t * g (x t)) (Ioi 0) ∧
    (∫ t in Ioi 0, w t * g (x t)) = 0 := by
  have hi (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
      IntegrableOn (fun t => w t * u (x t)) (Ioi 0) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    exact Integrable.mul_bdd hw ((hu.comp hx.continuousOn hm).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hM _ (hm ht))
  have hp (p : ℝ[X]) : (∫ t in Ioi 0, w t * p.eval (x t)) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      simp only [eval_add, mul_add]
      rw [integral_add (hi _ p.continuous.continuousOn) (hi _ q.continuous.continuousOn), a,b,add_zero]
    | monomial n c =>
      simp only [eval_monomial, mul_left_comm (w _) c]
      rw [integral_const_mul, hz, mul_zero]
  refine ⟨hi g hg, ?_⟩
  set A := ∫ t in Ioi 0, w t * g (x t)
  suffices ‖A‖ ≤ 0 by exact norm_le_zero_iff.mp this
  have bound (e : ℝ) (he : 0 < e) : ‖A‖ ≤ (∫ t in Ioi 0, ‖w t‖) * e := by
    obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn _ _ g hg e he
    have hb := norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
      (fun t => w t * p.eval (x t) - w t * g (x t))
    rw [integral_sub (hi _ p.continuous.continuousOn) (hi g hg), hp, zero_sub, norm_neg] at hb
    refine hb.trans ?_
    rw [← integral_mul_const]
    refine integral_mono_ae ((hi _ p.continuous.continuousOn).sub (hi g hg)).norm
      (hw.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hp' _ (hm ht)).le (norm_nonneg _)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun e : ℝ => (∫ t in Ioi 0, ‖w t‖) * e) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_const_nhds (x := ∫ t in Ioi 0, ‖w t‖) |>.mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
    (eventually_mem_nhdsWithin.mono fun e he => bound e he)


private theorem unique {f g} (hf : Stream f) (hg : Stream g) {p h : ℝ}
    (hp : 0 < p) (hh : 0 < h) (H : ∀ n : ℕ, price (p + n*h) f = price (p + n*h) g) :
    EqOn f g (Ioi 0) := by
  let u := fun t => f t - g t
  obtain ⟨M,hM⟩ := hf.2
  obtain ⟨N,hN⟩ := hg.2
  have hu : Stream u := ⟨hf.1.sub hg.1, M+N, fun t ht =>
    (norm_sub_le _ _).trans (add_le_add (hM _ ht) (hN _ ht))⟩
  let x := fun t => exp (-h*t)
  have hx (t : ℝ) (ht : t > 0) : x t ∈ Ioo (0 : ℝ) 1 :=
    ⟨exp_pos _, exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) ht)⟩
  let w := fun t => exp (-p*t) * u t
  have hz (n : ℕ) : (∫ t in Ioi 0, w t * x t ^ n) = 0 := by
    have he (t : ℝ) : w t * x t ^ n =
        exp (-(p + n*h)*t) * f t - exp (-(p + n*h)*t) * g t := by
      dsimp [w,x,u]
      rw [← exp_natCast_mul, show -(p + n*h)*t = -p*t + n*(-h*t) by ring, exp_add]
      ring
    have hpn : 0 < p + n*h := by positivity
    simp_rw [he]
    rw [integral_sub (weighted hpn hf) (weighted hpn hg)]
    exact sub_eq_zero.mpr (H n)
  let φ := fun y : ℝ => y * (1-y) * u (-log y / h)
  have hc : ContinuousOn φ (Icc 0 1) := by
    intro y hy
    by_cases hI : y ∈ Ioo (0 : ℝ) 1
    · have ht : 0 < -log y / h := div_pos (neg_pos.mpr (log_neg hI.1 hI.2)) hh
      have ha : ContinuousAt (fun z : ℝ => z * (1-z)) y := by fun_prop
      have hb : ContinuousAt (fun z => -log z / h) y := ((continuousAt_log hI.1.ne').neg).div_const h
      exact (ha.mul ((hu.1.continuousAt (isOpen_Ioi.mem_nhds ht)).comp (f := fun z => -log z / h)
        hb)).continuousWithinAt
    have hy0 : y * (1-y) = 0 := by
      simp only [mem_Ioo] at hI
      rcases hy.1.eq_or_lt with rfl|a
      · ring
      have : y = 1 := le_antisymm hy.2 (le_of_not_gt fun b => hI ⟨a,b⟩)
      rw [this]; ring
    change Tendsto φ _ (𝓝 (y * (1-y) * _))
    rw [hy0, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g :=
      fun z : ℝ => ‖z * (1-z)‖ * (M+N)) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with z hz'
      dsimp only [φ]
      rw [norm_mul]
      rcases hz'.1.eq_or_lt with rfl|a
      · simp
      rcases hz'.2.eq_or_lt with rfl|b
      · simp
      exact mul_le_mul_of_nonneg_left (by
        have ht := div_pos (neg_pos.mpr (log_neg a b)) hh
        exact (norm_sub_le _ _).trans (add_le_add (hM _ ht) (hN _ ht))) (norm_nonneg _)
    · have hcont : Continuous (fun z : ℝ => ‖z * (1-z)‖ * (M+N)) := by fun_prop
      simpa only [ContinuousWithinAt, hy0, norm_zero, zero_mul] using hcont.continuousWithinAt (x := y) (s := Icc 0 1)
  obtain ⟨hi,hi0⟩ := moments (weighted hp hu) (x := x) (by unfold x; fun_prop)
    (fun t ht => Ioo_subset_Icc_self (hx t ht)) hz hc
  have he (t : ℝ) : w t * φ (x t) =
      exp (-p*t) * x t * (1-x t) * u t ^ 2 := by
    have hx' : -log (x t) / h = t := by
      dsimp [x]; rw [log_exp]; field_simp
    unfold w φ
    rw [hx']; ring
  have hpos (t : ℝ) (ht : t > 0) : 0 < exp (-p*t) * x t * (1-x t) :=
    mul_pos (mul_pos (exp_pos _) (hx t ht).1) (sub_pos.mpr (hx t ht).2)
  have hn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ w t * φ (x t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [he]; exact mul_nonneg (hpos t ht).le (sq_nonneg _)
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf.1 hg.1 (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hi0,
    ae_restrict_mem measurableSet_Ioi] with t ht ht'
  change w t * φ (x t) = 0 at ht
  rw [he] at ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (hpos t ht').ne'))


private noncomputable def family {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :=
  ∑ i, a i * exp (-t) ^ (i : ℕ)

private theorem family_stream {n : ℕ} (a : Fin n → ℝ) : Stream (family a) := by
  refine ⟨by unfold family; fun_prop, ∑ i, ‖a i‖, fun t ht => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply pow_le_one₀ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  linarith

private theorem family_inj {n : ℕ} {a b : Fin n → ℝ}
    (he : EqOn (family a) (family b) (Ioi 0)) : a = b := by
  let P := fun c : Fin n → ℝ => ∑ i : Fin n, monomial (i : ℕ) (c i)
  have hp : P a - P b = 0 := by
    apply eq_zero_of_infinite_isRoot
    have hinj : Function.Injective (fun t : ℝ => exp (-t)) :=
      fun t s h => neg_injective (exp_injective h)
    refine ((Ioi_infinite 0).image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    change eval (exp (-t)) (P a - P b) = 0
    simp only [P,eval_sub, eval_finsetSum,eval_monomial]
    exact sub_eq_zero.mpr (he ht)
  have hc (c : Fin n → ℝ) (i : Fin n) : (P c).coeff i = c i := by
    unfold P
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp only [coeff_monomial]
      simp
    · intro j _ h
      have h' : j.val ≠ i.val := fun e => h (Fin.ext e)
      simp only [coeff_monomial]
      simp [Ne.symm h']
    · simp
  funext i
  rw [← hc a i, sub_eq_zero.mp hp, hc]

private noncomputable def value {n : ℕ} (k : ℝ → ℝ)
    (hi : ∀ a : Fin n → ℝ, IntegrableOn (fun t => k t * family a t) (Ioi 0)) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∫ t in Ioi 0, k t * family a t
  map_add' a b := by
    have he (t : ℝ) : k t * family (a+b) t = k t * family a t + k t * family b t := by
      simp [family,add_mul,Finset.sum_add_distrib,mul_add]
    simp_rw [he]
    exact integral_add (hi a) (hi b)
  map_smul' r a := by
    have he (t : ℝ) : k t * family (r • a) t = r * (k t * family a t) := by
      simp only [family,Pi.smul_apply,smul_eq_mul,mul_assoc, ← Finset.mul_sum]
      ring
    simp_rw [he]
    exact integral_const_mul _ _

private noncomputable def cost {n : ℕ} (p : ℝ) (hp : 0 < p) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  value (fun t => exp (-p*t)) fun a => weighted hp (family_stream a)

private noncomputable def year {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  value ((Iic 1).indicator (fun _ : ℝ => (1 : ℝ))) fun a => by
    simp only [← indicator_mul_left _ _ (family a), one_mul]
    rw [integrableOn_indicator_iff (measurableSet_Iic.nullMeasurableSet)]
    exact (show Continuous (family a) by unfold family; fun_prop).continuousOn.integrableOn_Icc (a := 0) (b := 1) |>.mono_set
      (fun _ h => ⟨le_of_lt (show 0 < _ from h.2), h.1⟩)

private theorem year_eq {n : ℕ} (a : Fin n → ℝ) :
    year a = ∫ t in Ioc (0 : ℝ) 1, family a t := by
  change (∫ t in Ioi 0, (Iic 1).indicator (fun _ : ℝ => (1 : ℝ)) t * family a t) = _
  simp only [← indicator_mul_left _ _ (family a), one_mul]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]


def Determines (D : (ℝ → ℝ) → (ℝ → ℝ) → Prop) :=
  ∀ f g, Stream f → Stream g → D f g → EqOn f g (Ioi 0)

theorem what_is_enough :
    (¬ Determines (fun f g => ∀ i : Fin 100,
      price ((i.val + 1 : ℝ)/100) f = price ((i.val + 1 : ℝ)/100) g)) ∧
    Determines (fun f g => ∀ n : ℕ,
      price (2 * (n+1 : ℝ)/100) f = price (2 * (n+1 : ℝ)/100) g) ∧
    Determines (fun f g => ∀ p > 10, price p f = price p g) ∧
    (¬ Determines (fun f g => price (5/100) f = price (5/100) g ∧
      (∫ t in Ioc (0 : ℝ) 1, f t) = ∫ t in Ioc (0 : ℝ) 1, g t)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    let L : (Fin 101 → ℝ) →ₗ[ℝ] (Fin 100 → ℝ) :=
      LinearMap.pi fun i => cost ((i.val + 1 : ℝ)/100) (by positivity)
    have hinj : Function.Injective L := fun a b he =>
      family_inj (h _ _ (family_stream a) (family_stream b) fun i => congrFun he i)
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp at this
  · intro f g hf hg he
    refine unique hf hg (p := 2/100) (h := 2/100) (by norm_num) (by norm_num) fun n => ?_
    rw [show 2/100 + (n : ℝ) * (2/100) = 2 * (n+1 : ℝ)/100 by ring]
    exact he n
  · intro f g hf hg he
    exact unique hf hg (p := 11) (h := 1) (by norm_num) one_pos fun n =>
      he _ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  · intro h
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ := (cost (5/100) (by norm_num)).prod year
    have hinj : Function.Injective L := by
      intro a b he
      refine family_inj (h _ _ (family_stream a) (family_stream b) ⟨congrArg Prod.fst he, ?_⟩)
      rw [← year_eq, ← year_eq]
      exact congrArg Prod.snd he
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp at this

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Enough
