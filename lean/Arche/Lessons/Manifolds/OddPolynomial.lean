import Arche.Lessons.Manifolds.DegreeTwo
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The degree modulo two of a complex polynomial, and roots of polynomials of odd degree. -/

open Set Filter Topology TauCeti Metric Polynomial Bornology
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.OddPolynomial
open DegreeTwo

/-- The family that joins the pure power (`t = 0`) to the polynomial `z ^ d + q z` (`t = 1`). -/
def family (d : ℕ) (q : ℂ[X]) (t : ℝ) (z : ℂ) : ℂ := z ^ d + t * q.eval z

variable {d : ℕ} {q : ℂ[X]}

/-- The quotient of `q z` by `z ^ d` tends to `0` for `|z| → ∞`. -/
theorem small (hq : q.degree < d) :
    (fun z : ℂ => q.eval z) =o[cobounded ℂ] fun z => z ^ d := by
  have e : (fun z : ℂ => q.eval z) = fun z => ∑ i ∈ Finset.range d, q.coeff i * z ^ i := by
    funext z
    rw [Polynomial.eval_eq_sum_range' (n := d.succ)
      (Nat.lt_succ_of_le (natDegree_le_of_degree_le hq.le)), Finset.sum_range_succ,
      coeff_eq_zero_of_degree_lt hq, zero_mul, add_zero]
  rw [e]
  refine Asymptotics.IsLittleO.fun_sum fun i hi => ?_
  exact (Asymptotics.isLittleO_pow_pow_cobounded_of_lt (Finset.mem_range.mp hi)).const_mul_left _

theorem family_continuous : Continuous (total (family d q)) := by
  unfold total family
  exact continuous_fst.prodMk ((continuous_snd.pow d).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (q.continuous.comp continuous_snd)))

theorem family_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
    (total (family d q)) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℂ => z.2 ^ d + (z.1 : ℂ) * q.eval z.2 := by
    have hq : ContDiff ℝ ∞ fun z : ℂ => q.eval z := by
      have : ContDiff ℂ ∞ fun z : ℂ => q.eval z := by simpa using q.contDiff_aeval (𝕜 := ℂ) ∞
      exact this.restrict_scalars ℝ
    exact (contDiff_snd.pow d).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hq.comp contDiff_snd))
  refine contMDiff_fst.prodMk ?_
  have := h.contMDiff
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this

/-- Step 1: the family is proper. -/
theorem family_proper (hd : 1 ≤ d) (hq : q.degree < d) : Proper (total (family d q)) := by
  intro K hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR, hR1⟩ : ∃ R, R₀ ≤ R ∧ 1 ≤ R := ⟨max R₀ 1, le_max_left _ _, le_max_right _ _⟩
  have ev : ∀ᶠ z in cobounded ℂ, ‖q.eval z‖ ≤ (2 * R)⁻¹ * ‖z ^ d‖ :=
    (small hq).bound (by positivity)
  obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp ev
  have sub : total (family d q) ⁻¹' K ⊆ closedBall 0 (max R (max r (2 * R))) := by
    rintro ⟨t, z⟩ hz
    have n := (hR₀ _ hz).trans hR
    have n1 : ‖t‖ ≤ R := (norm_fst_le (total (family d q) (t, z))).trans n
    have n2 : ‖z ^ d + t * q.eval z‖ ≤ R := (norm_snd_le (total (family d q) (t, z))).trans n
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le (n1.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    rcases le_total r ‖z‖ with h | h
    · refine le_trans ?_ (le_max_right _ _)
      have a : ‖z‖ ^ d ≤ R + R * ‖q.eval z‖ := by
        rw [← norm_pow]
        calc ‖z ^ d‖ = ‖(z ^ d + t * q.eval z) - t * q.eval z‖ := by ring_nf
          _ ≤ ‖z ^ d + t * q.eval z‖ + ‖(t : ℂ) * q.eval z‖ := norm_sub_le _ _
          _ ≤ R + R * ‖q.eval z‖ := by
            rw [norm_mul, Complex.norm_real]
            gcongr
      have b : R * ‖q.eval z‖ ≤ ‖z‖ ^ d / 2 := by
        have := mul_le_mul_of_nonneg_left (hr (show z ∈ {x | r ≤ ‖x‖} from h)) (by positivity : 0 ≤ R)
        rw [norm_pow] at this
        refine this.trans_eq ?_
        field_simp
      by_contra! c
      have : ‖z‖ ≤ ‖z‖ ^ d := le_self_pow₀ (by linarith) (by omega)
      linarith
    · exact h.trans (le_max_left _ _)
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (hK.isClosed.preimage family_continuous) sub

/-- `1` is a regular value of `z ↦ z ^ d`. -/
theorem power_regular (hd : 1 ≤ d) :
    IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ d) 1 := by
  intro z hz
  have z0 : z ≠ 0 := by
    rintro rfl
    simp [show d ≠ 0 by omega] at hz
  rw [isRegularPoint_iff_surjective_fderiv]
  have h := ((hasDerivAt_pow d z).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  intro w
  refine ⟨w / (d * z ^ (d - 1)), ?_⟩
  have : (d : ℂ) * z ^ (d - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ z0)
  change w / (d * z ^ (d - 1)) * (d * z ^ (d - 1)) = w
  exact div_mul_cancel₀ _ this

/-- The preimages of `1` are the `d` roots of unity. -/
theorem power_count (hd : 1 ≤ d) : ((fun z : ℂ => z ^ d) ⁻¹' {1}).ncard = d := by
  have e : (fun z : ℂ => z ^ d) ⁻¹' {1} = (nthRootsFinset d (1 : ℂ) : Set ℂ) := by
    ext z
    simp [mem_nthRootsFinset (show 0 < d by omega)]
  rw [e, ncard_coe_finset]
  exact (Complex.isPrimitiveRoot_exp d (by omega)).card_nthRootsFinset

/-- Steps 1 and 2: the polynomial is smooth and proper, of degree `d` modulo two. -/
theorem degree (hd : 1 ≤ d) (hq : q.degree < d) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (X ^ d + q).eval z) ∧
    Proper (fun z : ℂ => (X ^ d + q).eval z) ∧
    deg₂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (X ^ d + q).eval z) = d % 2 := by
  have sm := family_smooth (d := d) (q := q)
  have pr := family_proper hd hq
  have e1 : family d q 1 = fun z : ℂ => (X ^ d + q).eval z := by
    funext z; simp [family]
  have e0 : family d q 0 = fun z : ℂ => z ^ d := by
    funext z; simp [family]
  have s0 := slice_smooth sm 0
  have p0 := slice_proper pr 0
  have c := (deg₂_slice rfl sm pr 1).trans (deg₂_slice rfl sm pr 0).symm
  rw [e0] at s0 p0 c
  rw [e1] at c
  refine ⟨e1 ▸ slice_smooth sm 1, e1 ▸ slice_proper pr 1, ?_⟩
  rw [c, deg₂_eq rfl s0 p0 (power_regular hd), power_count hd]

/-- x.geo.manifolds.odd-polynomial.solution. For `p = X ^ d + q` with `d ≥ 1` and `deg q < d`
(which includes `q = 0`): `p` is smooth and proper, its degree modulo two is `1` for odd `d` and `0`
for even `d`, and for odd `d` it has a root. The degree of `z ^ 2 + 1` is `0`. Its value `1` has the
single preimage `0` but is not regular, and the values `2` and `0` have two preimages. -/
theorem oddPolynomial :
    (∀ (d : ℕ) (q : ℂ[X]), 1 ≤ d → q.degree < d →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (X ^ d + q).eval z) ∧
      Proper (fun z : ℂ => (X ^ d + q).eval z) ∧
      (Odd d → deg₂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (X ^ d + q).eval z) = 1) ∧
      (Even d → deg₂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (X ^ d + q).eval z) = 0) ∧
      (Odd d → Function.Surjective (fun z : ℂ => (X ^ d + q).eval z) ∧
        ∃ z, (X ^ d + q).eval z = 0)) ∧
    deg₂ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ 2 + 1) = 0 ∧
    (fun z : ℂ => z ^ 2 + 1) ⁻¹' {1} = {0} ∧
    ¬ IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z ^ 2 + 1) 1 ∧
    (fun z : ℂ => z ^ 2 + 1) ⁻¹' {2} = {1, -1} ∧
    (fun z : ℂ => z ^ 2 + 1) ⁻¹' {0} = {Complex.I, -Complex.I} := by
  refine ⟨fun d q hd hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, p, h⟩ := degree hd hq
    have o (ho : Odd d) := h.trans (Nat.odd_iff.mp ho)
    exact ⟨s, p, o, fun he => h.trans (Nat.even_iff.mp he), fun ho =>
      ⟨surjective rfl s p (o ho), surjective rfl s p (o ho) 0⟩⟩
  · have := (degree (d := 2) (q := 1) (by norm_num) (by
      rw [degree_one]; norm_num)).2.2
    simpa using this
  · ext z
    simp
  · intro h
    have := h 0 (by simp)
    rw [isRegularPoint_iff_surjective_fderiv] at this
    have e : HasDerivAt (fun z : ℂ => z ^ 2 + 1) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).add_const 1
    rw [(e.hasFDerivAt.restrictScalars ℝ).fderiv] at this
    obtain ⟨w, hw⟩ := this 1
    have : w * (0 : ℂ) = 1 := hw
    simp at this
  · ext z
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    rw [← sq_eq_sq_iff_eq_or_eq_neg, one_pow, ← eq_sub_iff_add_eq]
    norm_num
  · ext z
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    rw [← sq_eq_sq_iff_eq_or_eq_neg, Complex.I_sq, eq_neg_iff_add_eq_zero]

end Arche.Lessons.Manifolds.OddPolynomial
