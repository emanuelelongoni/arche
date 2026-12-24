import Arche.Lessons.CStarAlgebras.Positive

/-!
# The order of the self-adjoint elements

`ana.cstar.order`. The order is `Positive.Le`, defined by the spectrum. Mathlib's monotonicity of
conjugation, of the inverse and of the square root is not used.
-/

namespace Arche.Lessons.CStarAlgebras.Order

open Filter Topology
open Arche.Lessons.CStarAlgebras.Positive

variable {A : Type*} [CStarAlgebra A]

/-- Step 1. Conjugation keeps the order. -/
theorem conj_le {a b : A} (h : Le a b) (x : A) : Le (star x * a * x) (star x * b * x) := by
  refine ⟨h.1.conjugate' x, h.2.1.conjugate' x, ?_⟩
  set c := root (b - a) with hc
  have hcs : star c = c := (root_pos h.2.2).1
  have hcc : c * c = b - a := root_mul_self h.2.2
  have e : star x * b * x - star x * a * x = star (c * x) * (c * x) := by
    rw [star_mul, hcs]
    calc _ = star x * (b - a) * x := by rw [mul_sub, sub_mul]
      _ = _ := by rw [← hcc]; simp only [mul_assoc]
  rw [e]
  exact star_mul_self_pos _

/-- Conjugation with a self-adjoint element. -/
theorem conj_le_self {a b x : A} (h : Le a b) (hx : IsSelfAdjoint x) :
    Le (x * a * x) (x * b * x) := by
  simpa only [hx.star_eq] using conj_le h x

theorem real_mem {a : A} {t x : ℝ} (hx : x ∈ spectrum ℝ a) :
    t - x ∈ spectrum ℝ (algebraMap ℝ A t - a) := by
  rw [← spectrum.singleton_sub_eq]
  exact Set.sub_mem_sub rfl hx

theorem le_real {a : A} (ha : IsSelfAdjoint a) {t : ℝ} (h : ∀ x ∈ spectrum ℝ a, x ≤ t) :
    Le a (algebraMap ℝ A t) := by
  refine ⟨ha, isSelfAdjoint_real t, ?_⟩
  have e : algebraMap ℝ A t - a = cfc (fun x : ℝ => t - x) a := by
    rw [cfc_sub (fun _ => t) (fun x => x) a, cfc_const t a, cfc_id' ℝ a]
  rw [e]
  exact pos_function ha (by fun_prop) fun x hx => sub_nonneg.mpr (h x hx)

theorem real_le {a : A} (ha : IsSelfAdjoint a) {t : ℝ} (h : ∀ x ∈ spectrum ℝ a, t ≤ x) :
    Le (algebraMap ℝ A t) a := by
  refine ⟨isSelfAdjoint_real t, ha, ?_⟩
  have e : a - algebraMap ℝ A t = cfc (fun x : ℝ => x - t) a := by
    rw [cfc_sub (fun x => x) (fun _ => t) a, cfc_const t a, cfc_id' ℝ a]
  rw [e]
  exact pos_function ha (by fun_prop) fun x hx => sub_nonneg.mpr (h x hx)

theorem abs_le_norm [Nontrivial A] {a : A} {x : ℝ} (hx : x ∈ spectrum ℝ a) : |x| ≤ ‖a‖ :=
  spectrum.norm_le_norm_of_mem hx

/-- Step 2, first half. -/
theorem le_norm [Nontrivial A] {a : A} (ha : IsSelfAdjoint a) :
    Le (algebraMap ℝ A (-‖a‖)) a ∧ Le a (algebraMap ℝ A ‖a‖) :=
  ⟨real_le ha fun _ hx => (abs_le.mp (abs_le_norm hx)).1,
    le_real ha fun _ hx => (abs_le.mp (abs_le_norm hx)).2⟩

theorem norm_le_of_le_real {a : A} (ha : Pos a) {t : ℝ} (ht : 0 ≤ t)
    (h : Le a (algebraMap ℝ A t)) : ‖a‖ ≤ t := by
  have := ha.1
  rw [← cfc_id' ℝ a]
  refine norm_cfc_le ht fun x hx => ?_
  rw [Real.norm_of_nonneg (ha.real x hx)]
  linarith [h.2.2.real _ (real_mem hx)]

/-- Step 2, second half. The norm is monotone on positive elements. -/
theorem norm_mono [Nontrivial A] {a b : A} (ha : Pos a) (h : Le a b) : ‖a‖ ≤ ‖b‖ :=
  norm_le_of_le_real ha (norm_nonneg b) (h.trans (le_norm h.2.1).2)

theorem pos_of_le {a b : A} (ha : Pos a) (h : Le a b) : Pos b := by
  simpa using ha.add h.2.2

theorem le_one [Nontrivial A] {y : A} (hy : IsSelfAdjoint y) (h : ‖y‖ ≤ 1) : Le y 1 := by
  rw [← map_one (algebraMap ℝ A)]
  exact le_real hy fun x hx => (le_abs_self x).trans ((abs_le_norm hx).trans h)

/-- A positive element with a spectrum in `(0, ∞)`. -/
def Strict (b : A) : Prop := Pos b ∧ ∀ x ∈ spectrum ℝ b, 0 < x

/-- `1 / √b`. -/
noncomputable def rinv (b : A) : A := cfc (fun x : ℝ => (√x)⁻¹) b

theorem Strict.cont {b : A} (hb : Strict b) :
    ContinuousOn (fun x : ℝ => (√x)⁻¹) (spectrum ℝ b) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun x hx => (Real.sqrt_pos.mpr (hb.2 x hx)).ne'

theorem rinv_isSelfAdjoint (b : A) : IsSelfAdjoint (rinv b) := cfc_predicate _ b

theorem Strict.root_mul_rinv {b : A} (hb : Strict b) : root b * rinv b = 1 := by
  have := hb.1.1
  rw [root, rinv, ← cfc_mul Real.sqrt _ b Real.continuous_sqrt.continuousOn hb.cont,
    ← cfc_const_one ℝ b]
  exact cfc_congr fun x hx => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hb.2 x hx)).ne'

theorem Strict.rinv_mul_root {b : A} (hb : Strict b) : rinv b * root b = 1 := by
  rw [← hb.root_mul_rinv]; exact (cfc_commute_cfc _ _ b).eq

/-- `b ^ (-1/2) * b * b ^ (-1/2) = 1`. -/
theorem Strict.rinv_conj {b : A} (hb : Strict b) : rinv b * b * rinv b = 1 := by
  calc _ = rinv b * (root b * root b) * rinv b := by rw [root_mul_self hb.1]
    _ = (rinv b * root b) * (root b * rinv b) := by simp only [mul_assoc]
    _ = 1 := by rw [hb.rinv_mul_root, hb.root_mul_rinv, one_mul]

/-- `b` as a unit with the inverse `b ^ (-1/2) * b ^ (-1/2)`. -/
noncomputable def Strict.unit {b : A} (hb : Strict b) : Aˣ where
  val := b
  inv := rinv b * rinv b
  val_inv := by
    calc _ = (root b * root b) * (rinv b * rinv b) := by rw [root_mul_self hb.1]
      _ = root b * (root b * rinv b) * rinv b := by simp only [mul_assoc]
      _ = 1 := by rw [hb.root_mul_rinv, mul_one, hb.root_mul_rinv]
  inv_val := by
    calc _ = (rinv b * rinv b) * (root b * root b) := by rw [root_mul_self hb.1]
      _ = rinv b * (rinv b * root b) * root b := by simp only [mul_assoc]
      _ = 1 := by rw [hb.rinv_mul_root, mul_one, hb.rinv_mul_root]

/-- An invertible positive element is at least a positive number `ε`. -/
theorem exists_eps [Nontrivial A] {a : A} (ha : Pos a) (hu : IsUnit a) :
    ∃ ε : ℝ, 0 < ε ∧ Le (algebraMap ℝ A ε) a := by
  have hs := ha.1
  obtain ⟨ε, hε, hmin⟩ := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) a).exists_isLeast
    (ContinuousFunctionalCalculus.spectrum_nonempty a hs)
  refine ⟨ε, lt_of_le_of_ne (ha.real ε hε) fun h => ?_, real_le ha.1 fun x hx => hmin hx⟩
  exact spectrum.zero_notMem ℝ hu (h ▸ hε)

theorem strict_of_real_le {b : A} {ε : ℝ} (hε : 0 < ε) (h : Le (algebraMap ℝ A ε) b) :
    Strict b := by
  have key : ∀ x ∈ spectrum ℝ b, ε ≤ x := fun x hx => by
    have h1 : x - ε ∈ spectrum ℝ (b - algebraMap ℝ A ε) := by
      rw [← spectrum.sub_singleton_eq]
      exact Set.sub_mem_sub hx rfl
    linarith [h.2.2.real _ h1]
  exact ⟨(pos_iff h.2.1).mpr fun x hx => hε.le.trans (key x hx), fun x hx => hε.trans_le (key x hx)⟩

/-- `x = a ^ (1/2) * b ^ (-1/2)` has norm at most `1`. -/
theorem norm_quotient_le [Nontrivial A] {a b : A} (ha : Pos a) (h : Le a b) (hb : Strict b) :
    ‖root a * rinv b‖ ≤ 1 := by
  have e : star (root a * rinv b) * (root a * rinv b) = rinv b * a * rinv b := by
    rw [star_mul, (root_pos ha).1.star_eq, (rinv_isSelfAdjoint b).star_eq]
    conv_rhs => rw [← root_mul_self ha]
    simp only [mul_assoc]
  have h1 := conj_le_self h (rinv_isSelfAdjoint b)
  rw [hb.rinv_conj, ← e] at h1
  have h2 := norm_mono (star_mul_self_pos _) h1
  rw [CStarRing.norm_star_mul_self, norm_one] at h2
  nlinarith [norm_nonneg (root a * rinv b)]

/-- Step 3. The inverse reverses the order. -/
theorem inverse_le [Nontrivial A] {a b : A} (ha : Pos a) (h : Le a b) (u : Aˣ) (hu : (u : A) = a) :
    ∃ w : Aˣ, (w : A) = b ∧ Pos (↑w⁻¹ : A) ∧ Le (↑w⁻¹ : A) (↑u⁻¹ : A) := by
  obtain ⟨ε, hε, hεa⟩ := exists_eps ha (hu ▸ u.isUnit)
  have hsa := strict_of_real_le hε hεa
  have hsb := strict_of_real_le hε (hεa.trans h)
  refine ⟨hsb.unit, rfl, pos_mul_self (rinv_isSelfAdjoint b), ?_⟩
  have hx := norm_quotient_le ha h hsb
  set x := root a * rinv b with hxdef
  have hxx : ‖x * star x‖ ≤ 1 := by
    rw [CStarRing.norm_self_mul_star]
    nlinarith [norm_nonneg x]
  have e : x * star x = root a * (rinv b * rinv b) * root a := by
    rw [hxdef, star_mul, (root_pos ha).1.star_eq, (rinv_isSelfAdjoint b).star_eq]
    simp only [mul_assoc]
  have h1 := conj_le_self (le_one (.mul_star_self x) hxx) (rinv_isSelfAdjoint a)
  have e1 : rinv a * (x * star x) * rinv a = rinv b * rinv b := by
    calc _ = (rinv a * root a) * (rinv b * rinv b) * (root a * rinv a) := by
          rw [e]; simp only [mul_assoc]
      _ = _ := by rw [hsa.rinv_mul_root, hsa.root_mul_rinv, one_mul, mul_one]
  have e2 : (↑u⁻¹ : A) = rinv a * 1 * rinv a := by
    have : u = hsa.unit := Units.ext hu
    rw [this, mul_one]; rfl
  rw [e1, ← e2] at h1
  exact h1

/-- Step 4. The square root is monotone below an invertible element. -/
theorem root_le_of_strict [Nontrivial A] {a b : A} (ha : Pos a) (h : Le a b) (hb : Strict b) :
    Le (root a) (root b) := by
  have hbs := hb.1.1
  have hx := norm_quotient_le ha h hb
  have hr := (root_pos ha).1
  have cd : ContinuousOn (fun x : ℝ => √(√x)) (spectrum ℝ b) := by fun_prop
  have cc : ContinuousOn (fun x : ℝ => (√(√x))⁻¹) (spectrum ℝ b) :=
    cd.inv₀ fun x hx => (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hb.2 x hx))).ne'
  set c : A := cfc (fun x : ℝ => (√(√x))⁻¹) b with hc
  set d : A := cfc (fun x : ℝ => √(√x)) b with hd
  have hcs : IsSelfAdjoint c := cfc_predicate _ b
  have hds : IsSelfAdjoint d := cfc_predicate _ b
  have hcc : c * c = rinv b := by
    rw [hc, rinv, ← cfc_mul _ _ b cc cc]
    exact cfc_congr fun x _ => by
      change (√(√x))⁻¹ * (√(√x))⁻¹ = (√x)⁻¹
      rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg x)]
  have hdd : d * d = root b := by
    rw [hd, root, ← cfc_mul _ _ b cd cd]
    exact cfc_congr fun x _ => Real.mul_self_sqrt (Real.sqrt_nonneg x)
  have hdc : d * c = 1 := by
    rw [hd, hc, ← cfc_mul _ _ b cd cc, ← cfc_const_one ℝ b]
    exact cfc_congr fun x hx =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hb.2 x hx))).ne'
  have hcd : c * d = 1 := by rw [← hdc]; exact (cfc_commute_cfc _ _ b).eq
  have hy : IsSelfAdjoint (c * (root a * c)) := by
    rw [isSelfAdjoint_iff, star_mul, star_mul, hcs.star_eq, hr.star_eq, mul_assoc]
  have hy1 : Le (c * (root a * c)) 1 := by
    rw [← map_one (algebraMap ℝ A)]
    refine le_real hy fun t ht => ?_
    by_contra! hlt
    have h1 : (t : ℂ) ∈ spectrum ℂ (c * (root a * c)) \ {0} := by
      refine ⟨?_, by
        rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact (zero_lt_one.trans hlt).ne'⟩
      rw [← hy.spectrumRestricts.algebraMap_image]
      exact ⟨t, ht, rfl⟩
    rw [spectrum_swap, mul_assoc, hcc] at h1
    have h2 := (spectrum.norm_le_norm_of_mem h1.1).trans hx
    rw [Complex.norm_real] at h2
    exact absurd ((le_abs_self t).trans h2) (not_le.mpr hlt)
  have h1 := conj_le_self hy1 hds
  have e1 : d * (c * (root a * c)) * d = root a := by
    calc _ = (d * c) * root a * (c * d) := by simp only [mul_assoc]
      _ = _ := by rw [hdc, hcd, one_mul, mul_one]
  rwa [e1, mul_one, hdd] at h1

/-- `√(b + ε)` as a function of `b`. -/
theorem root_add {b : A} (hb : Pos b) {ε : ℝ} (hε : 0 ≤ ε) :
    root (b + algebraMap ℝ A ε) = cfc (fun x : ℝ => √(x + ε)) b := by
  have := hb.1
  have hc : ContinuousOn (fun x : ℝ => √(x + ε)) (spectrum ℝ b) := by fun_prop
  refine (root_unique (pos_function hb.1 hc fun _ _ => Real.sqrt_nonneg _) ?_).symm
  rw [← cfc_mul _ _ b hc hc]
  have : cfc (fun x : ℝ => x + ε) b = b + algebraMap ℝ A ε := by
    rw [cfc_add_const ε (fun x => x) b, cfc_id' ℝ b]
  rw [← this]
  exact cfc_congr fun x hx => Real.mul_self_sqrt (add_nonneg (hb.real x hx) hε)

/-- Step 5. The square root is monotone. -/
theorem root_le [Nontrivial A] {a b : A} (ha : Pos a) (h : Le a b) : Le (root a) (root b) := by
  have hb := pos_of_le ha h
  refine ⟨(root_pos ha).1, (root_pos hb).1, ?_⟩
  have step : ∀ ε : ℝ, 0 < ε → Pos (root (b + algebraMap ℝ A ε) - root a) := fun ε hε => by
    have hbe : Le b (b + algebraMap ℝ A ε) := by
      refine ⟨hb.1, hb.1.add (isSelfAdjoint_real ε), ?_⟩
      rw [add_sub_cancel_left]
      simpa using (real_le (isSelfAdjoint_real (A := A) ε) (t := 0) fun x hx => by
        rw [spectrum.scalar_eq] at hx; rw [Set.mem_singleton_iff.mp hx]; exact hε.le).2.2
    have hεb : Le (algebraMap ℝ A ε) (b + algebraMap ℝ A ε) :=
      ⟨isSelfAdjoint_real ε, hb.1.add (isSelfAdjoint_real ε), by simpa using hb⟩
    exact (root_le_of_strict ha (h.trans hbe) (strict_of_real_le hε hεb)).2.2
  have dist : ∀ ε : ℝ, 0 < ε → ‖root (b + algebraMap ℝ A ε) - root b‖ ≤ √ε := fun ε hε => by
    have := hb.1
    rw [root_add hb hε.le, root, ← cfc_sub (fun x : ℝ => √(x + ε)) Real.sqrt b (by fun_prop)
      Real.continuous_sqrt.continuousOn]
    refine norm_cfc_le (Real.sqrt_nonneg ε) fun x hx => ?_
    have h1 := Real.sqrt_le_sqrt (show x ≤ x + ε by linarith)
    have h2 : √(x + ε) ≤ √x + √ε := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (hb.real x hx), Real.sq_sqrt hε.le, Real.sqrt_nonneg x,
        Real.sqrt_nonneg ε, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg ε)]
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have lim : Tendsto (fun ε : ℝ => root (b + algebraMap ℝ A ε)) (𝓝[>] 0) (𝓝 (root b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      have := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun ε hε => dist ε hε) h0
  exact isClosed_pos.mem_of_tendsto (lim.sub_const (root a))
    (eventually_mem_nhdsWithin.mono fun ε hε => step ε hε)

/-- `ana.cstar.order.proof`, parts (a) to (d). `root a` is the only positive square root of `a` by
`Positive.positive`. -/
theorem order (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    (∀ a b x : A, Le a b → Le (star x * a * x) (star x * b * x)) ∧
    ((∀ a : A, IsSelfAdjoint a → Le (algebraMap ℝ A (-‖a‖)) a ∧ Le a (algebraMap ℝ A ‖a‖)) ∧
      ∀ a b : A, Pos a → Le a b → ‖a‖ ≤ ‖b‖) ∧
    (∀ a b : A, Pos a → Le a b → ∀ u : Aˣ, (u : A) = a →
      ∃ w : Aˣ, (w : A) = b ∧ Pos (↑w⁻¹ : A) ∧ Le (↑w⁻¹ : A) (↑u⁻¹ : A)) ∧
    (∀ a b r s : A, Pos a → Le a b → Pos r → r ^ 2 = a → Pos s → s ^ 2 = b → Le r s) := by
  refine ⟨fun a b x h => conj_le h x, ⟨fun a => le_norm, fun a b => norm_mono⟩,
    fun a b => inverse_le, fun a b r s ha h hr hra hs hsb => ?_⟩
  rw [root_unique hr (by rw [← sq, hra]), root_unique hs (by rw [← sq, hsb])]
  exact root_le ha h

end Arche.Lessons.CStarAlgebras.Order
