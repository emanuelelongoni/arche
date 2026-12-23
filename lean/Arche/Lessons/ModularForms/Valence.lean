import Mathlib

open UpperHalfPlane ModularForm EisensteinSeries Polynomial
open scoped MatrixGroups Manifold
noncomputable section
namespace Arche.Lessons.ModularForms.Valence
local notation "Δ" => ModularForm.discriminant

def j (z : ℍ) := E₄ z ^ 3 / Δ z

private lemma pole (n : ℕ) (g : ModularForm 𝒮ℒ (12 * n)) (hg : g ≠ 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ (qExpansion 1 g).order + P.natDegree = (n : ℕ∞) ∧
      ∀ z, g z / Δ z ^ n = P.eval (j z) := by
  induction n with
  | zero =>
    have h : (12 : ℤ) * ↑(0 : ℕ) = 0 := by simp
    obtain ⟨c,hc⟩ := ModularFormClass.levelOne_weight_zero_const (ModularForm.mcast h g)
    change ⇑g = Function.const _ c at hc
    have hn : c ≠ 0 := fun e => hg (by ext z; exact (congrFun hc z).trans e)
    refine ⟨C c, by simp [hn], ?_, fun z => by simp [hc]⟩
    have ht := ModularFormClass.tendsto_atImInfty g one_pos one_mem_strictPeriods_SL
    rw [hc] at ht
    have he := tendsto_nhds_unique tendsto_const_nhds ht
    rw [hc, natDegree_C, Nat.cast_zero, add_zero]
    exact PowerSeries.order_eq_nat.mpr ⟨by rw [← he]; exact hn, by simp⟩
  | succ n ih =>
    let a := (qExpansion 1 g).coeff 0
    let B : ModularForm 𝒮ℒ (12 * ↑(n+1)) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3*(n+1)))
    have hb (z : ℍ) : B z = E₄ z ^ (3*(n+1)) := by
      simp only [B, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    have hb0 : (qExpansion 1 B).coeff 0 = 1 := by
      unfold B
      rw [ModularForm.coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, E_qExpansion_coeff_zero _ (by norm_num), one_pow]
    let r := g - a • B
    have hr : (qExpansion 1 r).coeff 0 = 0 := by
      unfold r
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        map_sub, PowerSeries.coeff_smul, hb0, smul_eq_mul, mul_one]
      exact sub_self _
    let d : ModularForm 𝒮ℒ (12 * n) :=
      ModularForm.mcast (by push_cast; ring) (CuspForm.discriminantEquiv (toCuspForm r hr))
    have hd (z : ℍ) : d z = (g z - a * B z) / Δ z := rfl
    have eq (z : ℍ) : g z / Δ z^(n+1) = a * j z^(n+1) + d z / Δ z^n := by
      rw [hd, hb, j, div_pow, pow_mul, pow_succ (Δ z)]
      have := discriminant_ne_zero z
      field_simp
      ring
    by_cases ha : a = 0
    · have er : r = g := by simp [r,ha]
      have dn : d ≠ 0 := by
        intro e
        apply hg
        ext z
        have h := hd z
        rw [e, zero_apply, ha, zero_mul, sub_zero] at h
        exact (div_eq_zero_iff.mp h.symm).resolve_right (discriminant_ne_zero z)
      obtain ⟨P,hP,hord,hev⟩ := ih d dn
      refine ⟨P,hP,?_,fun z => by rw [eq,ha,zero_mul,zero_add,hev]⟩
      have hh := qExpansion_eq_qExpansion_discriminant_mul r hr
      change qExpansion 1 r = qExpansion 1 Δ * qExpansion 1 d at hh
      rw [er] at hh
      rw [hh, PowerSeries.order_mul, discriminant_qExpansion_order, add_assoc,
        Nat.cast_succ, add_comm 1]
      exact congrArg (· + 1) hord
    have ord : (qExpansion 1 g).order = 0 :=
      PowerSeries.order_eq_nat.mpr ⟨ha, by simp⟩
    obtain ⟨P,hP,hev⟩ : ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z, d z / Δ z^n = P.eval (j z) := by
      by_cases dn : d = 0
      · exact ⟨0, by simp, by simp [dn]⟩
      obtain ⟨P,_,ho,he⟩ := ih d dn
      exact ⟨P, by exact_mod_cast (show (P.natDegree : ℕ∞) ≤ n by rw [← ho]; exact le_add_self),he⟩
    have deg : (C a * X^(n+1) + P).natDegree = n+1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha, natDegree_X_pow]
      rw [natDegree_C_mul ha, natDegree_X_pow]
      exact Nat.lt_succ_of_le hP
    exact ⟨C a * X^(n+1) + P, fun e => by simp [e] at deg, by rw [ord, zero_add, deg],
      fun z => by simp [eq z, hev z]⟩

/-- nt.modforms.valence.proof, step 1. Remove successive powers of j from the quotient. -/
theorem reduction {k : ℕ} (f : ModularForm 𝒮ℒ k) (hf : f ≠ 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ 12 * (qExpansion 1 f).order + P.natDegree = (k : ℕ∞) ∧
      ∀ z, f z^12 / Δ z^k = P.eval (j z) := by
  let g : ModularForm 𝒮ℒ (12 * k) := ModularForm.mcast (by push_cast; ring) (f.pow 12)
  have he (z : ℍ) : g z = f z^12 := by
    simp only [g, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
  have hg : g ≠ 0 := by
    intro e
    apply hf
    ext z
    exact eq_zero_of_pow_eq_zero ((he z).symm.trans (by rw [e]; rfl))
  obtain ⟨P,hP,ho,hv⟩ := pole k g hg
  unfold g at ho
  rw [ModularForm.coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    PowerSeries.order_pow, nsmul_eq_mul] at ho
  exact ⟨P,hP,by simpa using ho,fun z => by rw [← he,hv]⟩

/-- nt.modforms.valence.proof, step 2. Sum multiplicities over the distinct complex roots. -/
theorem count (P : ℂ[X]) :
    ∑ c ∈ P.roots.toFinset, P.roots.count c = P.natDegree := by
  classical
  rw [Multiset.sum_count_eq_card (by simp)]
  exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

private lemma factors (u : ℂ → ℂ) (z : ℂ) (hu : AnalyticAt ℂ u z) (s : Multiset ℂ) :
    AnalyticAt ℂ (fun x => (s.map (u x - ·)).prod) z ∧
    analyticOrderAt (fun x => (s.map (u x - ·)).prod) z =
      s.count (u z) • analyticOrderAt (fun x => u x - u z) z := by
  induction s using Multiset.induction_on with
  | empty => simp; exact analyticAt_const
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha : AnalyticAt ℂ (fun x => u x - a) z := hu.sub analyticAt_const
    refine ⟨ha.mul ih.1, ?_⟩
    rw [analyticOrderAt_fun_mul ha ih.1, ih.2]
    by_cases h : u z = a
    · subst a
      simp [add_smul, add_comm]
    · rw [ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h)]
      simp [h]

private lemma analytic (g : ℍ → ℂ) (hg : MDiff g) (z : ℍ) :
    AnalyticAt ℂ (g ∘ ofComplex) (z : ℂ) := by
  exact (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticOnNhd isOpen_upperHalfPlaneSet _ z.im_pos

/-- nt.modforms.valence.proof, step 2 before evaluating the ramification index.
The multiplicity is counted in the same polynomial at every point. -/
theorem localOrders {k : ℕ} (f : ModularForm 𝒮ℒ k) (hf : f ≠ 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ 12 * (qExpansion 1 f).order + P.natDegree = (k : ℕ∞) ∧
      ∀ z : ℍ, 12 • analyticOrderAt (⇑f ∘ ofComplex) (z : ℂ) =
        P.roots.count (j z) • analyticOrderAt (fun x => j (ofComplex x) - j z) (z : ℂ) := by
  obtain ⟨P,hP,ho,hev⟩ := reduction f hf
  refine ⟨P,hP,ho,fun z => ?_⟩
  have hd := analytic Δ CuspForm.discriminant.holo' z
  have hn : (Δ ∘ ofComplex) z ≠ 0 := discriminant_ne_zero _
  have hu : AnalyticAt ℂ (j ∘ ofComplex) (z : ℂ) :=
    ((analytic _ E₄.holo' z).pow 3).div hd hn
  obtain ⟨ha,hb⟩ := factors _ _ hu P.roots
  have eq : (⇑f ∘ ofComplex)^12 = fun x =>
      P.leadingCoeff * (P.roots.map ((j ∘ ofComplex) x - ·)).prod *
      (Δ ∘ ofComplex) x ^ k := by
    funext x
    rw [← (IsAlgClosed.splits P).eval_eq_prod_roots]
    exact (div_eq_iff (pow_ne_zero _ (discriminant_ne_zero _))).mp (hev _)
  rw [← analyticOrderAt_pow (analytic (⇑f) f.holo' z) 12, eq,
    analyticOrderAt_fun_mul (show AnalyticAt ℂ (fun x => P.leadingCoeff * (P.roots.map ((j ∘ ofComplex) x - ·)).prod) (z : ℂ) from analyticAt_const.mul ha) (show AnalyticAt ℂ (fun x => (Δ ∘ ofComplex) x ^ k) (z : ℂ) from hd.pow k),
    analyticOrderAt_fun_mul analyticAt_const ha, hb,
    analyticOrderAt_eq_zero (f := fun _ : ℂ => P.leadingCoeff) |>.mpr (.inr (leadingCoeff_ne_zero.mpr hP)),
    analyticOrderAt_eq_zero (f := fun x => (Δ ∘ ofComplex) x ^ k) |>.mpr (.inr (pow_ne_zero _ hn)), zero_add, add_zero]
  simp

end Arche.Lessons.ModularForms.Valence
