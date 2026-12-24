import Mathlib

open UpperHalfPlane ModularForm SlashInvariantForm EisensteinSeries Filter OnePoint
open scoped MatrixGroups Topology
noncomputable section
namespace Arche.Lessons.ModularForms.J
local notation "Δ" => ModularForm.discriminant

def j (z : ℍ) := E₄ z ^ 3 / Δ z

/-- nt.modforms.j.proof, step 1. An omitted value gives a vanishing weight-zero form. -/
theorem onto : Function.Surjective j := by
  intro c
  by_contra h
  let D : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hd (z : ℍ) : D z = E₄ z ^ 3 - c * Δ z := by
    simp only [D, ModularForm.coe_mcast, ModularForm.coe_pow, sub_apply, Pi.pow_apply]
    rfl
  have hn (z : ℍ) : D z ≠ 0 := by
    rw [hd, sub_ne_zero]
    exact fun e => h ⟨z, (div_eq_iff (discriminant_ne_zero z)).mpr e⟩
  have ht : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have he : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_E_atImInfty
  have hdlim : Tendsto (⇑D) atImInfty (𝓝 1) := by
    rw [show ⇑D = _ from funext hd]
    simpa using (he.pow 3).sub (ht.const_mul c)
  let R := fun z => Δ z / D z
  have hr : Tendsto R atImInfty (𝓝 0) := by
    simpa only [zero_div] using! ht.div hdlim one_ne_zero
  have hs (γ : SL(2, ℤ)) : R ∣[(0 : ℤ)] γ = R := by
    have hg : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    change (⇑CuspForm.discriminant / ⇑D) ∣[(12 : ℤ) - 12] γ = ⇑CuspForm.discriminant / ⇑D
    simp_rw [div_slash_SL2, SL_slash, slash_action_eqn _ _ hg]
  let g : ModularForm 𝒮ℒ 0 :=
    { toFun := R
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hs γ
      holo' := CuspForm.discriminant.holo'.div D.holo' hn
      bdd_at_cusps' := by
        intro a ha
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [isBoundedAt_iff_forall_SL2Z ha]
        intro γ _
        rw [hs γ]
        exact IsZeroAtImInfty.isBoundedAtImInfty hr }
  obtain ⟨b,hb⟩ := ModularFormClass.levelOne_weight_zero_const g
  change R = Function.const _ b at hb
  rw [hb] at hr
  have hz : b = 0 := tendsto_nhds_unique tendsto_const_nhds hr
  let z : ℍ := ⟨Complex.I, by simp⟩
  exact div_ne_zero (discriminant_ne_zero z) (hn z) ((congrFun hb z).trans hz)

private lemma adjust (x y : ℂ) (n : ℕ) (hn : 0 < n) (h : x^n = y^n) :
    ∃ a : ℂ, a^n = 1 ∧ a*x = y := by
  by_cases hx : x = 0
  · rw [hx, zero_pow hn.ne'] at h
    have hy := eq_zero_of_pow_eq_zero h.symm
    exact ⟨1, one_pow _, by simp [hx,hy]⟩
  exact ⟨y/x, by rw [div_pow, ← h, div_self (pow_ne_zero _ hx)], div_mul_cancel₀ _ hx⟩

/-- nt.modforms.j.proof, step 2 through simultaneous normalisation.
Here u is the reciprocal of the lattice dilation. -/
theorem normalize (z w : ℍ) (h : j z = j w) :
    ∃ u : ℂ, u ≠ 0 ∧ u^12 = Δ w / Δ z ∧
      u^4 * E₄ z = E₄ w ∧ u^6 * E₆ z = E₆ w := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (Δ w / Δ z) (show 0 < 12 by decide)
  have hz := discriminant_ne_zero z
  have hw := discriminant_ne_zero w
  have h4 : v^12 * E₄ z^3 = E₄ w^3 := by
    rw [hv, div_mul_eq_mul_div, div_eq_iff hz, mul_comm]
    exact (div_eq_div_iff hz hw).mp h
  have h6 : v^12 * E₆ z^2 = E₆ w^2 := by
    have d (x : ℍ) : E₆ x^2 = E₄ x^3 - 1728 * Δ x := by
      linear_combination 1728 * discriminant_eq_E₄_cube_sub_E₆_sq x
    rw [d, d w, mul_sub, h4, mul_left_comm, hv, div_mul_cancel₀ _ hz]
  obtain ⟨a,ha,ha'⟩ := adjust (v^4 * E₄ z) (E₄ w) 3 (by decide)
    (by rw [mul_pow, ← pow_mul]; exact h4)
  obtain ⟨b,hb,hb'⟩ := adjust (v^6 * E₆ z) (E₆ w) 2 (by decide)
    (by rw [mul_pow, ← pow_mul]; exact h6)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (b*a^2) (show 0 < 2 by decide)
  have t4 : t^4 = a := by
    calc
      _ = (t^2)^2 := by ring
      _ = a := by rw [ht, mul_pow, hb, one_mul, show (a^2)^2 = a^3*a by ring, ha, one_mul]
  have t6 : t^6 = b := by
    rw [show t^6 = t^2*t^4 by ring, t4, ht, mul_assoc, ← pow_succ, ha, mul_one]
  have tv : (t*v)^12 = Δ w / Δ z := by
    rw [mul_pow, show t^12 = (t^6)^2 by ring, t6, hb, one_mul, hv]
  refine ⟨t*v, ?_, tv, ?_, ?_⟩
  · intro e
    exact div_ne_zero hw hz (by rw [← tv, e]; norm_num)
  · rw [mul_pow, t4, mul_assoc, ha']
  · rw [mul_pow, t6, mul_assoc, hb']

end Arche.Lessons.ModularForms.J
