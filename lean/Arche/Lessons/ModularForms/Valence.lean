import Arche.Lessons.ModularForms.J

open UpperHalfPlane ModularForm EisensteinSeries Polynomial Filter Function.Periodic
open scoped MatrixGroups Manifold Topology
noncomputable section
namespace Arche.Lessons.ModularForms.Valence
open JValues JCount
open JPolynomial hiding analytic
local notation "Δ" => ModularForm.discriminant
local notation "𝕢" => qParam 1

/-- At q = 0 the expansion of f begins with the power v∞(f): the function of q that belongs
to f is qᵛg(q) with g holomorphic at 0 and g(0) ≠ 0. -/
private lemma atInfinity {k : ℤ} (f : ModularForm 𝒮ℒ k) (hf : f ≠ 0) :
    ∃ (v : ℕ) (g : ℂ → ℂ), (qExpansion 1 f).order = v ∧ AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z : ℍ in atImInfty, f z = 𝕢 z ^ v * g (𝕢 z) := by
  have hq : qExpansion 1 f ≠ 0 := fun h => hf
    ((ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL f).mp h)
  obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr hq)
  have ha : AnalyticAt ℂ (cuspFunction 1 f) 0 := JPolynomial.analytic (cusp_diff f) zero_mem
  have hc (n : ℕ) : (qExpansion 1 f).coeff n = 0 ↔ iteratedDeriv n (cuspFunction 1 f) 0 = 0 := by
    rw [qExpansion_coeff]
    simp [Nat.factorial_ne_zero]
  obtain ⟨h1, h2⟩ := PowerSeries.order_eq_nat.mp hv.symm
  have ho : analyticOrderAt (cuspFunction 1 f) 0 = v := by
    apply le_antisymm
    · by_contra! hl
      have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha (n := v + 1)).mp
        (by exact_mod_cast Order.add_one_le_of_lt hl) v (Nat.lt_succ_self v)
      exact h1 ((hc v).mpr this)
    · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
        fun i hi => (hc i).mp (h2 i hi)
  obtain ⟨g, hg, hg0, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  refine ⟨v, g, hv.symm, hg, hg0, ?_⟩
  filter_upwards [q_tendsto.eventually he] with z hz
  rw [← cusp_eq f z, hz, sub_zero, smul_eq_mul]

/-- nt.modforms.valence.proof, step 1. The quotient has a pole of the order k - 12v∞(f) at
q = 0; this number is not negative; by nt.modforms.j (b) the quotient is a polynomial in j,
and the degree is the order of the pole. -/
theorem reduction {k : ℕ} (f : ModularForm 𝒮ℒ k) (hf : f ≠ 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ 12 * (qExpansion 1 f).order + P.natDegree = (k : ℕ∞) ∧
      ∀ z, f z^12 / Δ z^k = P.eval (j z) := by
  obtain ⟨v, g, hv, hg, hg0, he⟩ := atInfinity f hf
  let F : ℍ → ℂ := fun z => f z ^ 12 / Δ z ^ k
  have hF : MDiff F := (f.holo'.pow 12).div (CuspForm.discriminant.holo'.pow k)
    fun z => pow_ne_zero _ (discriminant_ne_zero z)
  -- the quotient has weight zero
  have hi (γ : SL(2, ℤ)) (z : ℍ) : F (γ • z) = F z := by
    have h4 := SlashInvariantForm.slash_action_eqn'' f
      (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ, rfl⟩) z
    have hd := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
      (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ, rfl⟩) z
    change Δ (γ • z) = _ * Δ z at hd
    change f (γ • z) = _ at h4
    have hn := denom_ne_zero (γ : GL (Fin 2) ℝ) z
    have hz := discriminant_ne_zero z
    simp only [F]
    rw [h4, hd, mul_pow, mul_pow, zpow_natCast, ← pow_mul, mul_comm k 12, pow_mul,
      show ((denom (γ : GL (Fin 2) ℝ) z : ℂ) ^ (12 : ℤ)) = _ ^ 12 from zpow_natCast _ 12]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hn))
  let Φ : ℂ → ℂ := fun q => g q ^ 12 / R q ^ k
  have hΦ : AnalyticAt ℂ Φ 0 :=
    (hg.pow 12).div ((JPolynomial.analytic R_diff zero_mem).pow k) (pow_ne_zero _ (R_ne zero_mem))
  have hΦ0 : Φ 0 ≠ 0 := div_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ (R_ne zero_mem))
  have key : ∀ᶠ z : ℍ in atImInfty, 𝕢 (z : ℂ) ^ k * F z = 𝕢 z ^ (12 * v) * Φ (𝕢 z) := by
    filter_upwards [he] with z hz
    have hr := R_ne (q_mem z)
    have hq : 𝕢 (z : ℂ) ≠ 0 := qParam_ne_zero _
    simp only [F, Φ]
    rw [hz, ← D_eq, R_mul]
    field_simp
    ring
  -- a zero at q = 0 is impossible
  have hle : 12 * v ≤ k := by
    by_contra! hlt
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    have hz : Tendsto F atImInfty (𝓝 0) := by
      have : Tendsto (fun z : ℍ => 𝕢 (z : ℂ) ^ (m + 1) * Φ (𝕢 z)) atImInfty (𝓝 0) := by
        simpa using (q_tendsto.pow (m + 1)).mul (hΦ.continuousAt.tendsto.comp q_tendsto)
      refine this.congr' ?_
      filter_upwards [key] with z hz
      apply mul_left_cancel₀ (pow_ne_zero k (qParam_ne_zero (h := 1) (z : ℂ)))
      rw [hz, hm]
      ring
    have h0 := constant F hF hi 0 hz
    apply hf
    ext z
    have := (div_eq_zero_iff.mp (h0 z)).resolve_right (pow_ne_zero _ (discriminant_ne_zero z))
    exact eq_zero_of_pow_eq_zero this
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hle
  have hp : ∀ᶠ z : ℍ in atImInfty, 𝕢 (z : ℂ) ^ N * F z = Φ (𝕢 z) := by
    filter_upwards [key] with z hz
    apply mul_left_cancel₀ (pow_ne_zero (12 * v) (qParam_ne_zero (h := 1) (z : ℂ)))
    rw [← hz, hN, pow_add, mul_assoc]
  obtain ⟨P, hP, hev⟩ := polynomial N F hF hi ⟨Φ, hΦ, hp⟩
  -- the coefficient of jᴺ is the value of qᴺP(j) at q = 0
  have hc : P.coeff N = Φ 0 := by
    let Ψ : ℂ → ℂ := fun q => ∑ i ∈ Finset.range (N + 1), P.coeff i * q ^ (N - i) * Js q ^ i
    have hΨ : ContinuousAt Ψ 0 := by
      have := (JPolynomial.analytic Js_diff zero_mem).continuousAt
      fun_prop
    have hΨ0 : Ψ 0 = P.coeff N := by
      simp only [Ψ]
      rw [Finset.sum_eq_single N]
      · simp [Js_start.1]
      · intro i hi hne
        have := Finset.mem_range.mp hi
        rw [zero_pow (by omega)]
        simp
      · simp
    rw [← hΨ0]
    refine tendsto_nhds_unique (hΨ.tendsto.comp q_tendsto)
      ((hΦ.continuousAt.tendsto.comp q_tendsto).congr' ?_)
    filter_upwards [hp] with z hz
    simp only [Function.comp_apply, Ψ]
    rw [← hz, hev, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Js_eq, mul_pow]
    nth_rw 1 [← Nat.sub_add_cancel hi']
    rw [pow_add]
    ring
  have hdeg : P.natDegree = N :=
    le_antisymm hP (le_natDegree_of_ne_zero (by rw [hc]; exact hΦ0))
  refine ⟨P, fun h => hΦ0 (by rw [← hc, h, coeff_zero]), ?_, hev⟩
  rw [hv, hdeg, hN]
  push_cast
  rfl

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

/-- nt.modforms.valence.proof, step 2, before the order of j - j(z) is inserted.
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

/-- nt.modforms.valence.proof, step 2. For each point, 12 v_z(f) is e_z times the number of
the roots c of P with c = j(z). -/
theorem pointwise {k : ℕ} (f : ModularForm 𝒮ℒ k) (hf : f ≠ 0) :
    ∃ P : ℂ[X], P ≠ 0 ∧ 12 * (qExpansion 1 f).order + P.natDegree = (k : ℕ∞) ∧
      ∀ z : ℍ, analyticOrderAt (⇑f ∘ ofComplex) (z : ℂ) ≠ ⊤ ∧
        12 * analyticOrderNatAt (⇑f ∘ ofComplex) (z : ℂ) = e z * P.roots.count (j z) := by
  obtain ⟨P, hP, ho, hl⟩ := localOrders f hf
  refine ⟨P, hP, ho, fun z => ?_⟩
  have h := hl z
  rw [JOrder.order z, nsmul_eq_mul, nsmul_eq_mul] at h
  have ht : analyticOrderAt (⇑f ∘ ofComplex) (z : ℂ) ≠ ⊤ := by
    intro ht
    rw [ht, ENat.mul_top (by norm_num)] at h
    exact ENat.natCast_ne_top (P.roots.count (j z) * e z) (by rw [h]; push_cast; rfl)
  refine ⟨ht, ?_⟩
  rw [← Nat.cast_analyticOrderNatAt ht] at h
  rw [mul_comm (e z)]
  exact_mod_cast h

/-- nt.modforms.valence.proof. The formula for every nonzero form of integer weight k and
every set S that contains exactly one point of each orbit; v∞(f) is the order of the
expansion and v_z(f) the order of the zero at z. All orders are finite, and only
finitely many members of the sum are not zero. -/
theorem valence {k : ℤ} (f : ModularForm 𝒮ℒ k) (hf : f ≠ 0) (S : Set ℍ)
    (hS : ∀ z : ℍ, ∃! w, w ∈ S ∧ ∃ γ : SL(2, ℤ), w = γ • z) :
    (qExpansion 1 f).order ≠ ⊤ ∧
    (∀ z : ℍ, analyticOrderAt (⇑f ∘ ofComplex) (z : ℂ) ≠ ⊤) ∧
    {z ∈ S | analyticOrderNatAt (⇑f ∘ ofComplex) (z : ℂ) ≠ 0}.Finite ∧
    ((qExpansion 1 f).order.toNat : ℚ) +
      ∑ᶠ z ∈ S, (analyticOrderNatAt (⇑f ∘ ofComplex) (z : ℂ) : ℚ) / e z = k / 12 := by
  -- there are no forms of negative weight
  obtain ⟨k, rfl⟩ : ∃ n : ℕ, k = n := by
    refine Int.eq_ofNat_of_zero_le (not_lt.mp fun hk => hf ?_)
    exact DFunLike.coe_injective (Structure.negative hk f)
  obtain ⟨P, hP, ho, hl⟩ := pointwise f hf
  have hv : (qExpansion 1 f).order ≠ ⊤ := by
    intro h
    rw [h, ENat.mul_top (by norm_num), top_add] at ho
    exact ENat.top_ne_natCast k ho
  have epos (z : ℍ) : (e z : ℚ) ≠ 0 := by unfold e; split_ifs <;> norm_num
  have term (z : ℍ) : (analyticOrderNatAt (⇑f ∘ ofComplex) (z : ℂ) : ℚ) / e z =
      (P.roots.count (j z) : ℚ) / 12 := by
    have h : (12 : ℚ) * analyticOrderNatAt (⇑f ∘ ofComplex) (z : ℂ) =
        e z * P.roots.count (j z) := by exact_mod_cast (hl z).2
    rw [div_eq_div_iff (epos z) (by norm_num)]
    linear_combination h
  -- each number is the value of j on exactly one orbit
  have hbij : Set.BijOn j S Set.univ := by
    refine ⟨fun _ _ => trivial, fun z hz w hw h => ?_, fun c _ => ?_⟩
    · obtain ⟨γ, hγ⟩ := separation z w h
      exact (hS z).unique ⟨hz, 1, (one_smul _ z).symm⟩ ⟨hw, γ, hγ⟩
    · obtain ⟨z, rfl⟩ := onto c
      obtain ⟨w, ⟨hw, γ, rfl⟩, -⟩ := hS z
      exact ⟨_, hw, invariant γ z⟩
  refine ⟨hv, fun z => (hl z).1, ?_, ?_⟩
  · refine Set.Finite.of_finite_image (f := j) (P.roots.toFinset.finite_toSet.subset ?_)
      (hbij.injOn.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
    have h := (hl z).2
    rw [Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.count_ne_zero]
    intro h0
    rw [h0, mul_zero] at h
    omega
  · simp_rw [term]
    rw [finsum_mem_eq_of_bijOn (g := fun c => (P.roots.count c : ℚ) / 12) j hbij
      (fun _ _ => rfl), finsum_mem_univ, finsum_eq_sum_of_support_subset (s := P.roots.toFinset),
      ← Finset.sum_div, ← Nat.cast_sum, count]
    · obtain ⟨v, hv'⟩ := ENat.ne_top_iff_exists.mp hv
      rw [← hv'] at ho ⊢
      have : (12 : ℚ) * v + P.natDegree = k := by exact_mod_cast ho
      rw [ENat.toNat_natCast, Int.cast_natCast, ← this]
      ring
    · intro c hc
      rw [Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.count_ne_zero]
      intro h0
      exact hc (by beta_reduce; rw [h0, Nat.cast_zero, zero_div])

end Arche.Lessons.ModularForms.Valence
