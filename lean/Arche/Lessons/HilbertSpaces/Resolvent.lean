import Mathlib
import Arche.Lessons.HilbertSpaces.Shared
import Arche.Lessons.Contractions.Perturbation
import Arche.Lessons.ComplexAnalysis.Liouville

/-!
The spectrum of a bounded operator on a complex Hilbert space and the function
`R(λ) = (T - λ)⁻¹` outside it: steps 1 and 2 of `ana.hilbert.spectrum.proof`.

The inner product of Mathlib is linear in the second place, so `⟨A x, y⟩` of the text is `⟪y, A x⟫`.
-/

noncomputable section
open scoped InnerProductSpace
open Filter Topology Metric Set
namespace Arche.Lessons.HilbertSpaces.Resolvent
open Arche.Lessons.Contractions.Perturbation Shared

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The spectrum: all `λ` for which `T - λ` has no bounded inverse. -/
def sigma (T : H →L[ℂ] H) : Set ℂ := {l | ¬ ∃ D : H →L[ℂ] H, Inverts (T - l • 1) D}

open Classical in
/-- `R(λ) = (T - λ)⁻¹` for `λ` outside the spectrum (and the value `0` on the spectrum). -/
def R (T : H →L[ℂ] H) (l : ℂ) : H →L[ℂ] H :=
  if h : ∃ D : H →L[ℂ] H, Inverts (T - l • 1) D then h.choose else 0

variable {T : H →L[ℂ] H} {l m : ℂ}

lemma inverts (h : l ∉ sigma T) : Inverts (T - l • 1) (R T l) := by
  have h' : ∃ D : H →L[ℂ] H, Inverts (T - l • 1) D := not_not.mp h
  unfold R
  rw [dite_eq_left h']
  exact h'.choose_spec

lemma unique {A D E : H →L[ℂ] H} (d : Inverts A D) (e : Inverts A E) : D = E := by
  ext y
  rw [← e.1 (D y), d.2]

lemma eqR {D : H →L[ℂ] H} (d : Inverts (T - l • 1) D) : l ∉ sigma T ∧ R T l = D := by
  have h : l ∉ sigma T := not_not.mpr ⟨D, d⟩
  exact ⟨h, unique (inverts h) d⟩

/-- Step 1: the powers of `T` are bounded by those of `‖T^m‖` along `n = km + j`. -/
lemma powers (T : H →L[ℂ] H) (m k j : ℕ) : ‖T ^ (k * m + j)‖ ≤ ‖T ^ m‖ ^ k * ‖T‖ ^ j := by
  rw [pow_add, mul_comm k m, pow_mul]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (normPow _ k) (normPow T j) (norm_nonneg _) (by positivity))

/-- Step 1: a sequence of numbers that is bounded along `n = km + j` in this way is summable. -/
lemma alongRemainders {m : ℕ} (hm : 1 ≤ m) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {a c : ℝ}
    (a0 : 0 ≤ a) (a1 : a < 1) (c0 : 0 ≤ c) (h : ∀ k j, b (k * m + j) ≤ a ^ k * c ^ j) :
    Summable b := by
  have : NeZero m := ⟨by omega⟩
  have two : Summable fun p : ℕ × Fin m => a ^ p.1 * c ^ (p.2 : ℕ) :=
    Summable.mul_of_nonneg (f := fun k : ℕ => a ^ k) (g := fun j : Fin m => c ^ (j : ℕ))
      (summable_geometric_of_lt_one a0 a1) .of_finite (fun k => pow_nonneg a0 k)
      fun j => pow_nonneg c0 j
  rw [← (Nat.divModEquiv m).symm.summable_iff]
  exact two.of_nonneg_of_le (fun _ => hb _) fun p => h p.1 p.2

/-- Step 1: the series `∑ T^n / λ^n` converges absolutely if `‖T^m‖^{1/m} < |λ|` for some
`m ≥ 1`. -/
lemma converges {m : ℕ} (hm : 1 ≤ m) (h : ‖T ^ m‖ ^ (1 / (m : ℝ)) < ‖l‖) :
    Summable fun n : ℕ => ‖(l⁻¹ • T) ^ n‖ := by
  have pos : 0 < ‖l‖ := (Real.rpow_nonneg (norm_nonneg _) _).trans_lt h
  have small : ‖T ^ m‖ < ‖l‖ ^ m := by
    have := pow_lt_pow_left₀ h (Real.rpow_nonneg (norm_nonneg _) _) (by omega : m ≠ 0)
    rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega : m ≠ 0)] at this
  refine alongRemainders hm (fun _ => norm_nonneg _) (a := ‖T ^ m‖ / ‖l‖ ^ m) (c := ‖T‖ / ‖l‖)
    (by positivity) ((div_lt_one (by positivity)).mpr small) (by positivity) fun k j => ?_
  rw [smul_pow, norm_smul, norm_pow, norm_inv, inv_pow]
  refine (mul_le_mul_of_nonneg_left (powers T m k j) (by positivity)).trans (le_of_eq ?_)
  rw [div_pow, div_pow, ← pow_mul, pow_add, mul_comm m k]
  field_simp

variable [CompleteSpace H]

/-- `ana.hilbert.spectrum.proof`, step 1: if `‖T^m‖^{1/m} < |λ|` for some `m ≥ 1`, then `λ` is
outside the spectrum and `R(λ) = - ∑ T^n / λ^{n+1}`. -/
theorem series {m : ℕ} (hm : 1 ≤ m) (h : ‖T ^ m‖ ^ (1 / (m : ℝ)) < ‖l‖) :
    l ∉ sigma T ∧ HasSum (fun n : ℕ => -((l ^ (n + 1))⁻¹ • T ^ n)) (R T l) := by
  have pos : 0 < ‖l‖ := (Real.rpow_nonneg (norm_nonneg _) _).trans_lt h
  have ne : l ≠ 0 := norm_pos_iff.mp pos
  have s : Summable fun n : ℕ => (l⁻¹ • T) ^ n := (converges hm h).of_norm
  let B := ∑' n : ℕ, (l⁻¹ • T) ^ n
  have b1 : B * (1 - l⁻¹ • T) = 1 := s.tsum_pow_mul_one_sub
  have b2 : (1 - l⁻¹ • T) * B = 1 := s.one_sub_mul_tsum_pow
  have e : T - l • 1 = (-l) • (1 - l⁻¹ • T) := by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ ne, neg_smul, neg_smul, one_smul]
    abel
  have scalars : -l * -l⁻¹ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ ne]
  have inv : Inverts (T - l • 1) ((-l⁻¹) • B) := by
    rw [e]
    constructor
    · intro x
      have : ((-l⁻¹) • B) * ((-l) • (1 - l⁻¹ • T)) = 1 := by
        rw [smul_mul_smul_comm, b1, mul_comm, scalars, one_smul]
      exact congrArg (fun S : H →L[ℂ] H => S x) this
    · intro x
      have : ((-l) • (1 - l⁻¹ • T)) * ((-l⁻¹) • B) = 1 := by
        rw [smul_mul_smul_comm, b2, scalars, one_smul]
      exact congrArg (fun S : H →L[ℂ] H => S x) this
  refine ⟨(eqR inv).1, ?_⟩
  rw [(eqR inv).2]
  refine (s.hasSum.const_smul (-l⁻¹)).congr_fun fun n => ?_
  rw [smul_pow, smul_smul, inv_pow, pow_succ', mul_inv, neg_mul, neg_smul]

lemma seriesNorm (h : ‖T‖ < ‖l‖) :
    l ∉ sigma T ∧ HasSum (fun n : ℕ => -((l ^ (n + 1))⁻¹ • T ^ n)) (R T l) :=
  series le_rfl (by simpa using h)

/-- Step 1: every `λ` in the spectrum satisfies `|λ| ≤ ‖T^m‖^{1/m}` for all `m ≥ 1`. -/
theorem below (h : l ∈ sigma T) {m : ℕ} (hm : 1 ≤ m) : ‖l‖ ≤ ‖T ^ m‖ ^ (1 / (m : ℝ)) :=
  not_lt.mp fun k => (series hm k).1 h

/-- Step 1: the spectrum lies in the disc `|λ| ≤ ‖T‖`. -/
theorem inDisc (T : H →L[ℂ] H) : sigma T ⊆ closedBall 0 ‖T‖ := fun l h => by
  simpa using below h le_rfl

omit [CompleteSpace H] in
lemma shiftContinuous (T : H →L[ℂ] H) : Continuous fun l : ℂ => T - l • (1 : H →L[ℂ] H) :=
  continuous_const.sub (continuous_id.smul continuous_const)

/-- Step 1: the spectrum is closed, since the invertible operators form an open set. -/
theorem closed (T : H →L[ℂ] H) : IsClosed (sigma T) := by
  have o := (openContinuous ℂ H).1.preimage (shiftContinuous T)
  have e : (sigma T)ᶜ = (fun l : ℂ => T - l • (1 : H →L[ℂ] H)) ⁻¹' domain ℂ H :=
    Set.ext fun l => not_not
  exact ⟨e ▸ o⟩

/-- Step 1: `R` is continuous outside the spectrum. -/
theorem continuousR (h : l ∉ sigma T) : ContinuousAt (R T) l := by
  refine ContinuousOn.continuousAt ?_ ((closed T).isOpen_compl.mem_nhds h)
  rw [continuousOn_iff_continuous_domRestrict]
  let f (z : ((sigma T)ᶜ : Set ℂ)) : domain ℂ H :=
    ⟨T - (z : ℂ) • 1, not_not.mp z.2⟩
  have c : Continuous f :=
    ((shiftContinuous T).comp continuous_subtypeVal).subtype_mk _
  convert (openContinuous ℂ H).2.comp c using 1
  funext z
  exact unique (inverts z.2) (Classical.choose_spec (f z).2)

omit [CompleteSpace H] in
/-- Step 2: `R(λ) - R(μ) = (λ - μ) R(λ) R(μ)`. -/
theorem identity (h : l ∉ sigma T) (k : m ∉ sigma T) :
    R T l - R T m = (l - m) • (R T l * R T m) := by
  ext x
  have a := (inverts k).2 x
  have b := (inverts h).1 (R T m x)
  change R T l x - R T m x = (l - m) • R T l (R T m x)
  change T (R T m x) - m • R T m x = x at a
  change R T l (T (R T m x) - l • R T m x) = R T m x at b
  have c : T (R T m x) - l • R T m x = x - (l - m) • R T m x := by
    rw [← sub_add_cancel (T (R T m x)) (m • R T m x), a, sub_smul]
    abel
  rw [c, map_sub, map_smul] at b
  rw [sub_eq_iff_eq_add] at b ⊢
  exact b.trans (add_comm _ _)

/-- `φ(λ) = ⟨R(λ)x, y⟩`. -/
def phi (T : H →L[ℂ] H) (x y : H) (l : ℂ) : ℂ := ⟪y, R T l x⟫_ℂ

/-- Step 2: `φ` has a complex derivative outside the spectrum. -/
theorem differentiable (h : l ∉ sigma T) (x y : H) : DifferentiableAt ℂ (phi T x y) l := by
  suffices HasDerivAt (phi T x y) ⟪y, R T l (R T l x)⟫_ℂ l from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  have c : Tendsto (fun z => ⟪y, R T z (R T l x)⟫_ℂ) (𝓝[≠] l) (𝓝 ⟪y, R T l (R T l x)⟫_ℂ) := by
    have := (continuousR h).clm_apply (continuousAt_const (y := R T l x))
    exact (((innerSL ℂ y).continuous.tendsto _).comp this.tendsto).mono_left nhdsWithin_le_nhds
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((closed T).isOpen_compl.mem_nhds h)] with z zl hz
  have d := congrArg (fun S : H →L[ℂ] H => ⟪y, S x⟫_ℂ) (identity hz h)
  change ⟪y, R T z x - R T l x⟫_ℂ = ⟪y, (z - l) • R T z (R T l x)⟫_ℂ at d
  rw [inner_sub_right, inner_smul_right] at d
  rw [slope_def_field]
  unfold phi
  rw [d, mul_div_cancel_left₀ _ (sub_ne_zero.mpr zl)]

/-- Step 1: the bound for `R` far away that the series gives. -/
lemma decay (h : ‖T‖ < ‖l‖) : ‖R T l‖ ≤ (‖l‖ - ‖T‖)⁻¹ := by
  have pos : 0 < ‖l‖ := (norm_nonneg _).trans_lt h
  have g := (hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg T) pos.le)
    ((div_lt_one pos).mpr h)).mul_left ‖l‖⁻¹
  have e : ‖l‖⁻¹ * (1 - ‖T‖ / ‖l‖)⁻¹ = (‖l‖ - ‖T‖)⁻¹ := by
    rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ pos.ne']
  rw [e] at g
  refine (seriesNorm h).2.norm_le_of_bounded g fun n => ?_
  rw [norm_neg, norm_smul, norm_inv, norm_pow, div_pow, pow_succ', mul_inv, mul_assoc,
    div_eq_inv_mul]
  gcongr
  exact normPow T n

/-- Step 1: `φ(λ) → 0` for `|λ| → ∞`. -/
lemma vanishes (x y : H) : Tendsto (phi T x y) (cocompact ℂ) (𝓝 0) := by
  have far : Tendsto (fun l : ℂ => ‖l‖ - ‖T‖) (cocompact ℂ) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop)
  have g : Tendsto (fun l : ℂ => ‖y‖ * ((‖l‖ - ‖T‖)⁻¹ * ‖x‖)) (cocompact ℂ) (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp far).mul_const ‖x‖).const_mul ‖y‖
  refine squeeze_zero_norm' ?_ g
  filter_upwards [far.eventually_gt_atTop 0] with l hl
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((R T l).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (decay (sub_pos.mp hl)) (norm_nonneg _))

/-- `ana.hilbert.spectrum.proof`, step 2: the spectrum is not empty. -/
theorem nonempty [Nontrivial H] (T : H →L[ℂ] H) : (sigma T).Nonempty := by
  by_contra! empty
  have out (l : ℂ) : l ∉ sigma T := by rw [empty]; exact notMem_empty l
  have zero (x y : H) (l : ℂ) : phi T x y l = 0 := by
    have d : Differentiable ℂ (phi T x y) := fun l => differentiable (out l) x y
    obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖phi T x y z‖ ≤ M := by
      obtain ⟨K, hK, far⟩ := (hasBasis_cocompact.eventually_iff).mp
        ((vanishes (T := T) x y).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)))
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn d.continuous.continuousOn
      refine ⟨max C 1, fun z => ?_⟩
      by_cases hz : z ∈ K
      · exact (hC z hz).trans (le_max_left _ _)
      · exact (far hz).le.trans (le_max_right _ _)
    have const := Arche.Lessons.ComplexAnalysis.Liouville.coefficients d hM
    have lim := vanishes (T := T) x y
    have e : phi T x y = fun _ => phi T x y 0 := funext const
    rw [e] at lim
    rw [const l]
    exact tendsto_nhds_unique tendsto_const_nhds lim
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have r0 : R T 0 x = 0 := inner_self_eq_zero.mp (zero x (R T 0 x) 0)
  refine hx ?_
  rw [← (inverts (out 0)).2 x, r0, map_zero]

end Arche.Lessons.HilbertSpaces.Resolvent
