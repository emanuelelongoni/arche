/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Mathlib
-- Cusp-disc estimates and low-coefficient calculations adapted from
-- Mathlib.NumberTheory.ModularForms.LevelOne.Basic and GradedRing.
open UpperHalfPlane ModularGroup SlashInvariantForm ModularForm Complex
  Function SlashInvariantFormClass ModularFormClass Filter EisensteinSeries
open scoped MatrixGroups Topology Real
noncomputable section
namespace Arche.Lessons.ModularForms.Structure
local notation "Δ" => ModularForm.discriminant
local notation "M" => ModularForm 𝒮ℒ

-- The closed q-disc compactifies the translates in the fundamental region.
open Function.Periodic in
/-- nt.modforms.structure.proof, step 1, the constant term determines weight zero. -/
lemma weightZero (f : M 0) : ∀ z, f z = (qExpansion 1 f).coeff 0 := by
  let g := fun q => cuspFunction 1 f q - cuspFunction 1 f 0
  have hc : Set.EqOn g (const ℂ (g 0)) (Metric.ball 0 1) := by
    refine eq_const_of_exists_le (fun q hq => ?_) (Real.exp_nonneg (-π)) ?_ (fun q hq => ?_)
    · exact ((ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL
        (mem_ball_zero_iff.mp hq)).sub_const _).differentiableWithinAt
    · simp [Real.pi_pos]
    · rcases eq_or_ne q 0 with rfl | hn
      · exact ⟨0, Metric.mem_closedBall_self (Real.exp_nonneg _), le_rfl⟩
      let z : ℍ := ⟨_, im_invQParam_pos_of_norm_lt_one Real.zero_lt_one
        (mem_ball_zero_iff.mp hq) hn⟩
      obtain ⟨A,hA⟩ := exists_one_half_le_im_smul z
      have hf : ⇑f ∣[(0 : ℤ)] A = ⇑f := f.slash_action_eq' _ ⟨A,rfl⟩
      have he : f (A • z) = f z := by simpa [SL_slash_apply] using congrFun hf z
      refine ⟨qParam 1 ↑(A • z : ℍ), mem_closedBall_zero_iff.mpr
        (norm_qParam_le_of_one_half_le_im hA), ?_⟩
      unfold g
      rw [SlashInvariantFormClass.eq_cuspFunction f _ one_mem_strictPeriods_SL one_ne_zero,
        he, ← SlashInvariantFormClass.eq_cuspFunction f z one_mem_strictPeriods_SL one_ne_zero]
      simp [z,qParam_right_inv one_ne_zero hn]
  intro z
  have h := hc (norm_qParam_lt_one one_pos z.im_pos |> mem_ball_zero_iff.mpr)
  simpa [g, ← SlashInvariantFormClass.eq_cuspFunction f _ one_mem_strictPeriods_SL one_ne_zero,
    qExpansion_coeff, sub_eq_zero] using h

/-- nt.modforms.structure.proof, step 1, vanishing in negative weight. -/
lemma negative {k : ℤ} (hk : k < 0) (f : M k) : ⇑f = 0 := by
  let n := (-k).toNat
  have hn : 0 < n := by omega
  let d : M 12 := CuspForm.discriminant
  let g : M 0 := ((f.pow 12).mul (d.pow n)).mcast (by omega)
  have he : ⇑g = fun z => f z ^ 12 * Δ z ^ n := by
    simp only [g, coe_mcast, ModularForm.coe_mul, coe_pow]; rfl
  have hl := ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL
  have hd : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have ht : Tendsto (⇑g) atImInfty (𝓝 0) := by
    rw [he]
    simpa [zero_pow hn.ne'] using (hl.pow 12).mul (hd.pow n)
  have hz := tendsto_nhds_unique
    (ModularFormClass.tendsto_atImInfty g one_pos one_mem_strictPeriods_SL) ht
  funext z
  have h := (weightZero g z).trans hz
  rw [he] at h
  simpa [discriminant_ne_zero] using h

def quotient {k : ℤ} (f : CuspForm 𝒮ℒ k) : M (k-12) where
  toFun z := f z / Δ z
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ CuspForm.divByDiscriminant_slash_eq f γ
  holo' := f.holo'.div CuspForm.discriminant.holo' discriminant_ne_zero
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [CuspForm.divByDiscriminant_slash_eq f γ, IsBoundedAtImInfty, BoundedAtFilter]
    exact (Asymptotics.div_isBoundedUnder_of_isBigO (CuspForm.exp_decay_isBigO_discriminant f)).isBigO_one ℝ

/-- nt.modforms.structure.proof, step 2, division of cusp forms. -/
lemma divide {k : ℤ} (f : CuspForm 𝒮ℒ k) : ⇑f = Δ * ⇑(quotient f) := by
  funext z
  exact (mul_div_cancel₀ (f z) (discriminant_ne_zero z)).symm

/-- The combination `E₄³ - E₆²` viewed as a level-1 modular form of weight 12. -/
private noncomputable def diff12 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

private lemma diff12_apply (z : ℍ) :
    diff12 z = E₄ z ^ 3 - E₆ z ^ 2 := by
  simp only [diff12, coe_mcast, coe_pow, sub_apply, Pi.pow_apply]

private lemma diff12_qExpansion_eq :
    qExpansion 1 diff12 = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ -
      qExpansion 1 E₆ * qExpansion 1 E₆ := by
  simp only [diff12, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  ring
private lemma diff12_qExpansion_coeff_one :
    (qExpansion 1 diff12).coeff 1 = 1728 := by
  rw [diff12_qExpansion_eq]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E₆_qExpansion_coeff_one, E_qExpansion_coeff_zero _ ⟨2, rfl⟩,
    E_qExpansion_coeff_zero _ ⟨3, rfl⟩]

/-- nt.modforms.structure.proof, step 2, the discriminant identity. -/
lemma identity (z : ℍ) : Δ z = (E₄ z ^ 3 - E₆ z ^ 2) / 1728 := by
  have h0 : (qExpansion 1 diff12).coeff 0 = 0 := by
    simp [diff12_qExpansion_eq, PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero _ ⟨2,rfl⟩, E_qExpansion_coeff_zero _ ⟨3,rfl⟩]
  let g := toCuspForm diff12 h0
  let c := (qExpansion 1 (quotient g)).coeff 0
  have he : ⇑diff12 = c • ⇑CuspForm.discriminant := by
    change ⇑g = _
    rw [divide g]
    funext w
    change Δ w * quotient g w = c * Δ w
    rw [weightZero (quotient g) w, mul_comm]
  have hc := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
  rw [← he] at hc
  have hv : c = 1728 := by
    simpa [PowerSeries.coeff_smul, discriminant_qExpansion_coeff_one,
      diff12_qExpansion_coeff_one] using congr($(hc).coeff 1).symm
  rw [← diff12_apply, he, hv]
  change Δ z = 1728 * Δ z / 1728
  ring

lemma small {k : ℤ} (hk : k < 12) (f g : M k) (hg : Tendsto (⇑g) atImInfty (𝓝 1)) :
    ⇑f = (qExpansion 1 f).coeff 0 • ⇑g := by
  let c := (qExpansion 1 f).coeff 0
  let h := f - c • g
  have ht := (ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL).sub
    (hg.const_mul c)
  have he : (qExpansion 1 h).coeff 0 = 0 := by
    refine tendsto_nhds_unique
      (ModularFormClass.tendsto_atImInfty h one_pos one_mem_strictPeriods_SL) ?_
    simpa only [c, mul_one, sub_self] using! ht
  have hz := divide (toCuspForm h he)
  rw [negative (by omega), mul_zero] at hz
  exact sub_eq_zero.mp (show ⇑f - c • ⇑g = 0 from hz)

lemma rho : E₄ ρ = 0 ∧ E₆ ρ ≠ 0 := by
  have hfix : (S * T) • ρ = ρ := by
    rw [mul_smul, ← SL_neg_smul S, ← S_inv, inv_smul_eq_iff, eq_comm, UpperHalfPlane.ext_iff,
      modular_S_smul, modular_T_smul, UpperHalfPlane.coe_mk, coe_vadd,
      ← mul_one (_ : ℂ)⁻¹, inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr ρ.ne_zero)]
    grind [ρ_sq, ofReal_one]
  have hs : ⇑E₄ ∣[(4 : ℤ)] (S*T) = ⇑E₄ := E₄.slash_action_eq' _ ⟨S*T,rfl⟩
  have h := congrFun hs ρ
  rw [SL_slash_apply, hfix, denom_apply] at h
  have hd : (S*T : SL(2, ℤ)) 1 0 = 1 := by decide
  have he : (S*T : SL(2, ℤ)) 1 1 = 1 := by decide
  have hp : ((ρ : ℂ)+1)^4 = -(ρ : ℂ)-1 := by
    linear_combination ((ρ : ℂ)^2 + 3*ρ + 2) * ρ_sq
  norm_num [hd,he,hp] at h
  have ha : E₄ ρ = 0 := by
    have hu : -(ρ : ℂ)-1 ≠ 1 := by
      intro e
      have hh : (ρ : ℂ) = -2 := by linear_combination -e
      have := ρ_sq
      rw [hh] at this
      norm_num at this
    apply (mul_eq_zero.mp (show E₄ ρ * ((-(ρ : ℂ)-1)⁻¹-1) = 0 by
      rw [mul_sub, mul_one, h, sub_self])).resolve_right
    simp [sub_eq_zero,hu]
  refine ⟨ha, fun hb => discriminant_ne_zero ρ ?_⟩
  rw [identity,ha,hb]
  norm_num

/-- nt.modforms.structure.proof, step 3, vanishing at weight two. -/
lemma two (f : M 2) : ⇑f = 0 := by
  have h4 := small (by decide : (4 : ℤ) < 12) (f.pow 2) E₄ tendsto_E_atImInfty
  have h6 := small (by decide : (6 : ℤ) < 12) (f.pow 3) E₆ tendsto_E_atImInfty
  rw [coe_pow] at h4 h6
  have h := congrFun h4 ρ
  simp [rho.1] at h
  have hb := congrFun h6 ρ
  simp [h,rho.2] at hb
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hb, zero_smul] at h6
  funext z
  simpa using congrFun h6 z

def count (k : ℕ) := if k % 12 = 2 then k / 12 else k / 12 + 1
def A (k i : ℕ) := k % 3 + 3*i
def B (k i : ℕ) := (k - 4*A k i) / 6

lemma indices {k : ℕ} (hk : Even k) (i : Fin (count k)) :
    4*A k i + 6*B k i = k := by
  obtain ⟨m,hm⟩ := hk
  have hi := i.isLt
  unfold count at hi
  unfold B A
  split at hi <;> omega

lemma enumerate {k a b : ℕ} (h : 4*a+6*b = k) :
    ∃ i : Fin (count k), A k i = a ∧ B k i = b := by
  have hi : a / 3 < count k := by unfold count; split <;> omega
  refine ⟨⟨a/3,hi⟩, ?_⟩
  simp only [B,A]
  omega

def mono (k : ℕ) (hk : Even k) (i : Fin (count k)) : M k :=
  ((E₄.pow (A k i)).mul (E₆.pow (B k i))).mcast (by have := indices hk i; omega)

lemma value {k : ℕ} (hk : Even k) (i : Fin (count k)) (z : ℍ) :
    mono k hk i z = E₄ z ^ A k i * E₆ z ^ B k i := by
  simp only [mono, coe_mcast, ModularForm.coe_mul, coe_pow, Pi.mul_apply, Pi.pow_apply]

def V (k : ℕ) (hk : Even k) :=
  Submodule.span ℂ (Set.range fun i => ⇑(mono k hk i))

lemma member {k a b : ℕ} (hk : Even k) (h : 4*a+6*b=k) :
    (fun z => E₄ z ^ a * E₆ z ^ b) ∈ V k hk := by
  obtain ⟨i,rfl,rfl⟩ := enumerate h
  exact Submodule.subset_span ⟨i,funext (value hk i)⟩

lemma liftDelta {k : ℕ} (hk : Even k) (hl : 12 ≤ k) (he : Even (k-12))
    {u : ℍ → ℂ} (hu : u ∈ V (k-12) he) : Δ * u ∈ V k hk := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    have hi := indices he i
    have h₁ := member (a := A (k-12) i + 3) (b := B (k-12) i) hk (by omega)
    have h₂ := member (a := A (k-12) i) (b := B (k-12) i + 2) hk (by omega)
    convert (V k hk).smul_mem (1728⁻¹ : ℂ) ((V k hk).sub_mem h₁ h₂) using 1
    funext z
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, value, identity, pow_add]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact (V k hk).add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact (V k hk).smul_mem a hx

/-- nt.modforms.structure.proof, step 4, spanning by induction. -/
lemma spans (k : ℕ) (hk : Even k) (f : M k) : ⇑f ∈ V k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h2 : k = 2
    · subst k
      rw [two f]
      exact Submodule.zero_mem _
    have hp : 0 < count k := by unfold count; split <;> omega
    let i : Fin (count k) := ⟨0,hp⟩
    let g := mono k hk i
    have hg : Tendsto (⇑g) atImInfty (𝓝 1) := by
      rw [show ⇑g = _ from funext (value hk i)]
      simpa only [one_pow, one_mul] using!
        ((tendsto_E_atImInfty (k := 4)).pow (A k i)).mul
          ((tendsto_E_atImInfty (k := 6)).pow (B k i))
    let c := (qExpansion 1 f).coeff 0
    have hm : c • ⇑g ∈ V k hk := (V k hk).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    by_cases hl : 12 ≤ k
    · let r := f - c • g
      have ht := (ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL).sub
        (hg.const_mul c)
      have hr : (qExpansion 1 r).coeff 0 = 0 := by
        refine tendsto_nhds_unique
          (ModularFormClass.tendsto_atImInfty r one_pos one_mem_strictPeriods_SL) ?_
        simpa only [c, mul_one, sub_self] using! ht
      let F := toCuspForm r hr
      have he : Even (k-12) := by have hke := Nat.even_iff.mp hk; rw [Nat.even_iff]; omega
      let q : M (↑(k-12 : ℕ)) := (quotient F).mcast (by omega)
      have hu := liftDelta hk hl he (ih (k-12) (by omega) he q)
      have hd : ⇑f - c • ⇑g = Δ * ⇑q := divide F
      rw [← hd] at hu
      simpa only [sub_add_cancel] using (V k hk).add_mem hu hm
    · rw [small (by omega) f g hg]
      exact hm

def forget (k : ℕ) : M k →ₗ[ℂ] (ℍ → ℂ) where
  toFun := DFunLike.coe
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- If the ratio is forced to be one near infinity, continue the
-- cross-multiplied equality to ρ, where its two sides differ.
lemma distinct (h : ∀ᶠ z in atImInfty, E₄ z ^ 3 = E₆ z ^ 2) : False := by
  obtain ⟨y,hy⟩ := (atImInfty_mem _).mp h
  let w : ℂ := ⟨0,max y 0 + 1⟩
  have hw : w ∈ upperHalfPlaneSet := by change 0 < max y 0 + 1; grind
  have hu : ∀ᶠ x in 𝓝 w, y < x.im := continuous_im.continuousAt.eventually
    (lt_mem_nhds (show y < w.im by change y < max y 0 + 1; grind))
  have he : (fun x => E₄ (ofComplex x) ^ 3) =ᶠ[𝓝 w] (fun x => E₆ (ofComplex x) ^ 2) := by
    filter_upwards [hu, isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx hx'
    rw [ofComplex_apply_of_im_pos hx']
    exact hy ⟨x,hx'⟩ hx.le
  have ha := ((UpperHalfPlane.mdifferentiable_iff.mp E₄.holo').pow 3).analyticOnNhd
    isOpen_upperHalfPlaneSet
  have hb := ((UpperHalfPlane.mdifferentiable_iff.mp E₆.holo').pow 2).analyticOnNhd
    isOpen_upperHalfPlaneSet
  have hv := ha.eqOn_of_preconnected_of_eventuallyEq hb
    (Convex.isPreconnected (convex_halfSpace_im_gt 0)) hw he ρ.coe_im_pos
  change E₄ (ofComplex ρ) ^ 3 = E₆ (ofComplex ρ) ^ 2 at hv
  simp [rho.1] at hv
  exact pow_ne_zero 2 rho.2 hv.symm

open Polynomial in
lemma independent (k : ℕ) (hk : Even k) : LinearIndependent ℂ (mono k hk) := by
  apply LinearIndependent.of_comp (forget k)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let p : ℂ[X] := ∑ j : Fin (count k), C (c j) * X^(j : ℕ)
  let r := fun z => E₄ z ^ 3 / E₆ z ^ 2
  have hr : Tendsto r atImInfty (𝓝 1) := by
    simpa only [one_pow, div_one] using! ((tendsto_E_atImInfty (k := 4)).pow 3).div
      ((tendsto_E_atImInfty (k := 6)).pow 2) (by simp)
  have root (z : ℍ) (h4 : E₄ z ≠ 0) (h6 : E₆ z ≠ 0) : p.IsRoot (r z) := by
    let a := k % 3
    let b := B k 0
    have hg : E₄ z ^ a * E₆ z ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ h4) (pow_ne_zero _ h6)
    unfold p
    rw [IsRoot.def, eval_finsetSum]
    apply mul_left_cancel₀ hg
    rw [mul_zero]
    rw [Finset.mul_sum]
    have hs := congrFun hc z
    rw [Finset.sum_apply, Pi.zero_apply] at hs
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs
    change _ = c j * mono k hk j z
    rw [value, eval_mul, eval_C, eval_pow, eval_X]
    have hb : b = B k j + 2*j.val := by
      have := indices hk j
      unfold b; unfold B A; unfold B A at this
      omega
    unfold r
    rw [hb, pow_add (E₆ z), div_pow, ← pow_mul, ← pow_mul]
    unfold A a
    rw [pow_add]
    field_simp
  have hp : p = 0 := by
    by_contra hn
    have hf : ({x | p.IsRoot x} \ {1} : Set ℂ).Finite := (Polynomial.finite_setOfPred_isRoot hn).sdiff
    have ho := hf.isClosed.isOpen_compl
    have hv := hr.eventually (ho.mem_nhds (show (1 : ℂ) ∈ ({x | p.IsRoot x} \ {1} : Set ℂ)ᶜ by simp))
    apply distinct
    filter_upwards [hv.and
      (((tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
        ((tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero))] with z hZ
    obtain ⟨hz,h4,h6⟩ := hZ
    have he : r z = 1 := by
      by_contra he
      exact hz ⟨root z h4 h6,he⟩
    exact (div_eq_one_iff_eq (pow_ne_zero 2 h6)).mp he
  have hi := congrArg (fun q : ℂ[X] => q.coeff i.val) hp
  simpa [p,finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hi

/-- nt.modforms.structure.proof. A basis indexed by all nonnegative solutions
of the weight equation (indices and enumerate), and its cardinality. -/
theorem basis (k : ℕ) (hk : Even k) :
    (∃ b : Module.Basis (Fin (count k)) ℂ (M k), ∀ i, b i = mono k hk i) ∧
    Module.finrank ℂ (M k) = count k := by
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range (mono k hk)) := by
    intro f _
    have h := spans k hk f
    have hm : V k hk = Submodule.map (forget k) (Submodule.span ℂ (Set.range (mono k hk))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hm] at h
    obtain ⟨g,hg,he⟩ := h
    exact (show g = f from DFunLike.coe_injective he) ▸ hg
  let b := Module.Basis.mk (independent k hk) hs
  exact ⟨⟨b,fun i => Module.Basis.mk_apply _ _ i⟩,
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)⟩

/-- nt.modforms.structure.proof, parts (a) and (c). -/
theorem lowAndCusp :
    (∀ k : ℤ, k < 0 → ∀ f : M k, ⇑f = 0) ∧ (∀ f : M 2, ⇑f = 0) ∧
    (∀ f : M 0, ∀ z, f z = (qExpansion 1 f).coeff 0) ∧
    (∀ z, Δ z = (E₄ z ^ 3 - E₆ z ^ 2) / 1728) ∧
    ∀ k : ℤ, Set.range (fun f : CuspForm 𝒮ℒ k => ⇑f) =
      Set.range (fun g : M (k-12) => Δ * ⇑g) := by
  refine ⟨fun _ => negative, two, weightZero, identity, fun k => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨quotient f, (divide f).symm⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨CuspForm.ofMulDiscriminant g,rfl⟩

end Arche.Lessons.ModularForms.Structure



