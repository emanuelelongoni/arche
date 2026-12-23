import Arche.Lessons.ModularForms.JPolynomial
import Arche.Lessons.ModularForms.JCount
import Arche.Lessons.ComplexAnalysis.Zeros

open UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
noncomputable section
namespace Arche.Lessons.ModularForms.JOrder
open JValues JCount

/-- The difference j - j(z₀) as a function on an open set of ℂ. -/
def diff (z₀ : ℍ) (x : ℂ) : ℂ := j (ofComplex x) - j z₀

lemma diff_on (z₀ : ℍ) : DifferentiableOn ℂ (diff z₀) {x | 0 < x.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp JPolynomial.j_holomorphic).sub_const _

lemma isOpen_im : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im

/-- The function j is not constant near a point, because it takes every value. -/
lemma not_locally_zero (z₀ : ℍ) : ¬ ∀ᶠ x in 𝓝 (z₀ : ℂ), diff z₀ x = 0 := by
  intro h
  have hc : IsPreconnected {x : ℂ | 0 < x.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have he := ((diff_on z₀).analyticOnNhd isOpen_im).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc z₀.im_pos h
  obtain ⟨w, hw⟩ := onto (j z₀ + 1)
  have := he (show (w : ℂ) ∈ {x : ℂ | 0 < x.im} from w.im_pos)
  simp [diff, hw] at this

/-- nt.modforms.j.proof, step 4. Near z₀ we have j = j(z₀) + hʳ with a function h that is
injective near z₀ and maps the neighbourhoods of z₀ to those of 0; r is the order of the zero. -/
lemma localPower (z₀ : ℍ) : ∃ (r : ℕ) (h : ℍ → ℂ), 0 < r ∧
    analyticOrderAt (diff z₀) z₀ = r ∧ h z₀ = 0 ∧ map h (𝓝 z₀) = 𝓝 0 ∧
    (∃ V ∈ 𝓝 z₀, Set.InjOn h V) ∧ ∀ᶠ y in 𝓝 z₀, j y = j z₀ + h y ^ r := by
  have hU := isOpen_im.mem_nhds z₀.im_pos
  have ha : AnalyticAt ℂ (diff z₀) z₀ := (diff_on z₀).analyticAt hU
  rcases ComplexAnalysis.Zeros.localForm isOpen_im z₀.im_pos (diff_on z₀) with
    hz | ⟨r, g, hg, hg0, hf, -, -⟩
  · exact absurd hz (not_locally_zero z₀)
  have ag : AnalyticAt ℂ g z₀ := hg.analyticAt hU
  have ho : analyticOrderAt (diff z₀) z₀ = r :=
    ha.analyticOrderAt_eq_natCast.mpr ⟨g, ag, hg0, by
      filter_upwards [hU] with x hx
      rw [hf x hx, smul_eq_mul]⟩
  have hr : 0 < r := by
    rw [Nat.pos_iff_ne_zero]
    rintro rfl
    have := hf z₀ z₀.im_pos
    simp only [diff, ofComplex_apply, sub_self, pow_zero, one_mul] at this
    exact hg0 this.symm
  -- a holomorphic r-th root k of g near z₀
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g z₀) hr
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hr.ne'] at hc; exact hg0 hc.symm
  let k : ℂ → ℂ := fun x => c * Complex.exp (Complex.log (g x / g z₀) / r)
  have ak : AnalyticAt ℂ k z₀ := by
    have h1 : AnalyticAt ℂ (fun x => g x / g z₀) z₀ := ag.div_const
    have h2 : g z₀ / g z₀ ∈ Complex.slitPlane := by rw [div_self hg0]; exact Complex.one_mem_slitPlane
    exact analyticAt_const.mul ((h1.clog h2).div_const).cexp
  have k0 : k z₀ = c := by simp [k, hg0]
  have hkr : ∀ᶠ x in 𝓝 (z₀ : ℂ), k x ^ r = g x := by
    filter_upwards [ag.continuousAt.eventually_ne hg0] with x hx
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [k]
    rw [mul_pow, hc, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hrc,
      Complex.exp_log (div_ne_zero hx hg0), mul_div_cancel₀ _ hg0]
  let h : ℂ → ℂ := fun x => (x - z₀) * k x
  have h0 : h z₀ = 0 := by simp [h]
  -- its derivative at z₀ is k(z₀) ≠ 0
  have hd : HasStrictDerivAt h c z₀ := by
    have a : AnalyticAt ℂ h z₀ := (analyticAt_id.sub analyticAt_const).mul ak
    have b := ((hasDerivAt_id (z₀ : ℂ)).sub_const (z₀ : ℂ)).fun_mul ak.differentiableAt.hasDerivAt
    simp only [id, sub_self, zero_mul, add_zero, one_mul, k0] at b
    have := a.hasStrictDerivAt
    rwa [show deriv h z₀ = c from b.deriv] at this
  have emb := UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z₀
  have pull {p : ℂ → Prop} (hp : ∀ᶠ x in 𝓝 (z₀ : ℂ), p x) : ∀ᶠ y : ℍ in 𝓝 z₀, p y := by
    rwa [← emb, eventually_map] at hp
  refine ⟨r, fun y => h y, hr, ho, h0, ?_, ?_, ?_⟩
  · rw [show (fun y : ℍ => h y) = h ∘ (↑) from rfl, ← map_map, emb,
      hd.map_nhds_eq hc0, h0]
  · have := (hd.hasStrictFDerivAt_equiv hc0).eventually_left_inverse
    refine ⟨_, pull this, fun x hx y hy e => UpperHalfPlane.ext ?_⟩
    have e' : h x = h y := e
    rw [← show _ = (x : ℂ) from hx, ← show _ = (y : ℂ) from hy, e']
  · filter_upwards [pull hkr] with y hy
    have := hf y y.im_pos
    simp only [diff, ofComplex_apply] at this
    rw [mul_pow, hy, ← this]
    ring

/-- nt.modforms.j.proof, step 4. Only finitely many γ move a point of a small neighbourhood
to a point of it, and for a small neighbourhood they fix z₀. -/
lemma discontinuous (z₀ : ℍ) : ∃ W ∈ 𝓝 z₀, ∀ γ : SL(2, ℤ), ∀ y ∈ W, γ • y ∈ W → γ • z₀ = z₀ := by
  obtain ⟨W, hW, h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self 𝒮ℒ z₀
  exact ⟨W, hW, fun γ y hy hy' => h ⟨(γ : GL (Fin 2) ℝ), ⟨γ, rfl⟩⟩ ⟨γ • y, ⟨y, hy, rfl⟩, hy'⟩⟩

/-- nt.modforms.j.proof, step 4. The order r is the number of the maps that fix z₀. -/
theorem order_eq (z₀ : ℍ) : analyticOrderAt (diff z₀) z₀ = (fixing z₀).encard := by
  obtain ⟨r, h, hr, ho, h0, hm, ⟨V, hV, hinj⟩, hj⟩ := localPower z₀
  obtain ⟨W, hW, hfix⟩ := discontinuous z₀
  rw [ho]
  have hN : V ∩ W ∩ {y | j y = j z₀ + h y ^ r} ∈ 𝓝 z₀ := inter_mem (inter_mem hV hW) hj
  have hfin : (fixing z₀).Finite := Set.encard_ne_top_iff.mp (by rw [card]; exact ENat.natCast_ne_top _)
  apply le_antisymm
  · -- A value near j(z₀) is taken at r points, and they lie in one orbit.
    have himg : h '' (V ∩ W ∩ {y | j y = j z₀ + h y ^ r}) ∈ 𝓝 (0 : ℂ) := by
      rw [← hm]; exact image_mem_map hN
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
    let t : ℂ := (ε / 2 : ℝ)
    have ht : t ≠ 0 := by simp [t, hε.ne']
    let ζ := Complex.exp (2 * Real.pi * Complex.I / r)
    have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne'
    have hp (i : ℕ) : t * ζ ^ i ∈ Metric.ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hζ.norm'_eq_one hr.ne', one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    choose y hy hhy using fun i => hball (hp i)
    have val (i : ℕ) : j (y i) = j z₀ + t ^ r := by
      rw [(hy i).2, hhy, mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    choose γ hγ using fun i => separation (y 0) (y i) ((val 0).trans (val i).symm)
    have : ((Finset.range r : Finset ℕ) : Set ℕ).encard ≤ (fixing z₀).encard := by
      apply Set.encard_le_encard_of_injOn (f := fun i w => γ i • w)
      · intro i _
        exact ⟨⟨γ i, rfl⟩, hfix (γ i) (y 0) (hy 0).1.2 (hγ i ▸ (hy i).1.2)⟩
      · intro a ha b hb hab
        have e : y a = y b := by rw [hγ a, hγ b]; exact congrFun hab (y 0)
        have e' : t * ζ ^ a = t * ζ ^ b := by rw [← hhy, ← hhy, e]
        exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) (mul_left_cancel₀ ht e')
    rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this
  · -- The points γz₁ are near z₀, different, and have the same value of j.
    have near : ∀ᶠ y in 𝓝 z₀, ∀ g ∈ fixing z₀, g y ∈ V ∩ W ∩ {y | j y = j z₀ + h y ^ r} := by
      rw [hfin.eventually_all]
      rintro g ⟨⟨γ, rfl⟩, hg⟩
      have hc : ContinuousAt (fun w : ℍ => γ • w) z₀ :=
        (continuous_const_smul (γ : GL (Fin 2) ℝ)).continuousAt
      apply hc.eventually
      beta_reduce at hg ⊢
      rw [hg]
      exact hN
    have : (𝓝[≠] z₀).NeBot := by
      refine ⟨fun hb => not_isOpen_singleton (z₀ : ℂ) ?_⟩
      have := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
        ((isOpen_singleton_iff_punctured_nhds z₀).mpr hb)
      rwa [Set.image_singleton] at this
    obtain ⟨y, hy, hne⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {z₀}ᶜ ∈ 𝓝[≠] z₀)).exists
    have hle : (fixing z₀).encard ≤
        ((Polynomial.nthRoots r (h y ^ r)).toFinset : Set ℂ).encard := by
      apply Set.encard_le_encard_of_injOn (f := fun g => h (g y))
      · intro g hg
        have h1 := (hy g hg).2
        have h2 := (hy id ⟨⟨1, by simp; rfl⟩, rfl⟩).2
        simp only [Set.mem_ofPred_eq, id] at h1 h2
        obtain ⟨⟨γ, rfl⟩, -⟩ := hg
        beta_reduce at h1 ⊢
        rw [invariant, h2] at h1
        simpa [Polynomial.mem_nthRoots hr] using (add_left_cancel h1).symm
      · intro g hg g' hg' e
        have e' := hinj (hy g hg).1.1 (hy g' hg').1.1 e
        obtain ⟨⟨γ, rfl⟩, h1⟩ := hg
        obtain ⟨⟨δ, rfl⟩, h2⟩ := hg'
        beta_reduce at e' h1 h2
        funext w
        have := two_fixed (γ := δ⁻¹ * γ) (z := z₀) (y := y)
          (by rw [mul_smul, h1, inv_smul_eq_iff, h2]) (by rw [mul_smul, e', inv_smul_smul]) hne w
        rw [mul_smul, inv_smul_eq_iff] at this
        exact this
    refine hle.trans ?_
    have hcard := (Multiset.toFinset_card_le (Polynomial.nthRoots r (h y ^ r))).trans
      (Polynomial.card_nthRoots r _)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hcard

/-- nt.modforms.j.proof, step 4: part (c). -/
theorem order (z₀ : ℍ) : analyticOrderAt (fun x => j (ofComplex x) - j z₀) z₀ = e z₀ :=
  (order_eq z₀).trans (card z₀)

end Arche.Lessons.ModularForms.JOrder
