import Arche.Lessons.Next.N1Circle.Lists

/-!
# Which functions on the circle are prime?
-/

namespace Arche.Lessons.Next.N1Circle.Primes

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial Multiset
open Degree (line deg_line cos_eq_line sin_eq_line)

noncomputable section

theorem ne_zero_of_deg {q : Trig} (h : deg q ≠ 0) : q ≠ 0 := by
  rintro rfl
  exact h (by simp [deg])

/-! ## Step 1: the irreducible elements are those of degree `1` -/

theorem deg_of_irreducible {f : Trig} (h : Irreducible f) : deg f = 1 := by
  have h0 := h.ne_zero
  have h1 : deg f ≠ 0 := fun e => h.not_isUnit ((isUnit_iff_deg h0).mpr e)
  by_contra h2
  -- two zeros that are a pair `a, 1/conj a` or both lie on the circle
  obtain ⟨a, b, hle, hs⟩ := exists_two (zeros_symm h0)
    (fun e => h.not_isUnit ((isUnit_iff h0).mpr e)) (even_zeros h0)
  obtain ⟨q, hq, hz⟩ := exists_of_symm hs (by simp)
  have hdq : deg q = 1 := by
    have := card_zeros hq
    rw [hz] at this
    simp at this
    omega
  obtain ⟨g, rfl⟩ : q ∣ f := (dvd_iff hq h0).mpr (hz ▸ hle)
  have hg : g ≠ 0 := right_ne_zero_of_mul h0
  rw [deg_mul hq hg] at h1 h2
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · rw [isUnit_iff_deg hq] at hu
    omega
  · rw [isUnit_iff_deg hg] at hu
    omega

theorem irreducible_iff (q : Trig) : Irreducible q ↔ deg q = 1 :=
  ⟨deg_of_irreducible, Degree.irreducible⟩

/-- The two zeros of an element of degree `1`: two points of the circle, or a pair. -/
theorem two_zeros {q : Trig} (h : deg q = 1) :
    (∃ a b, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ zeros q = {a, b}) ∨
      ∃ a, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ zeros q = {a, refl a} := by
  have h0 : q ≠ 0 := ne_zero_of_deg (by omega)
  have hc : card (zeros q) = 2 := by rw [card_zeros h0, h]
  obtain ⟨a, b, hle, -⟩ := exists_two (zeros_symm h0) (by rintro e; simp [e] at hc) (even_zeros h0)
  have he : zeros q = {a, b} := (eq_of_le_of_card_le hle (by simp [hc])).symm
  by_cases h1 : ∃ c ∈ zeros q, ‖c‖ ≠ 1
  · obtain ⟨c, hcm, hn⟩ := h1
    refine Or.inr ⟨c, fun e => (zeros_symm h0).zero (e ▸ hcm), hn, ?_⟩
    have := small_le (zeros_symm h0) hcm
    rw [small_pair hn] at this
    exact (eq_of_le_of_card_le this (by simp [hc])).symm
  · push Not at h1
    exact Or.inl ⟨a, b, h1 a (by simp [he]), h1 b (by simp [he]), he⟩

/-! ## Step 2: an element of degree `1` with a zero on the circle is not prime -/

theorem exists_third (a b : ℂ) : ∃ r : ℂ, ‖r‖ = 1 ∧ r ≠ a ∧ r ≠ b := by
  obtain ⟨r, ⟨t, rfl⟩, hr⟩ := circle_infinite.exists_notMem_finset {a, b}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  exact ⟨_, Complex.norm_exp_ofReal_mul_I t, hr⟩

theorem not_prime {q : Trig} (h : deg q = 1) {p₁ p₂ : ℂ} (h₁ : ‖p₁‖ = 1) (h₂ : ‖p₂‖ = 1)
    (hz : zeros q = {p₁, p₂}) : ¬ Prime q := by
  have h0 : q ≠ 0 := ne_zero_of_deg (by omega)
  have key : ∀ p r : ℂ, ‖p‖ = 1 → ‖r‖ = 1 → ∃ f : Trig, f ≠ 0 ∧ zeros f = {p, r} :=
    fun p r hp hr => exists_of_symm (Symm.of_circle (by simp [hp, hr])) (by simp)
  obtain ⟨r₁, hr, hr1, hr2⟩ := exists_third p₁ p₂
  obtain ⟨r₂, hs, hs1, hs2⟩ := exists_third p₁ p₂
  obtain ⟨f₁, hf₁, hz₁⟩ := key p₁ r₁ h₁ hr
  obtain ⟨f₂, hf₂, hz₂⟩ := key p₂ r₂ h₂ hs
  -- `q` divides the product
  have hdvd : q ∣ f₁ * f₂ := by
    rw [dvd_iff h0 (mul_ne_zero hf₁ hf₂), zeros_mul hf₁ hf₂, hz, hz₁, hz₂]
    refine Multiset.le_iff_exists_add.mpr ⟨{r₁, r₂}, ?_⟩
    ext x
    simp only [insert_eq_cons, count_add, count_cons, count_singleton]
    ring
  -- but it divides neither factor: the quotient would be a constant
  have hno : ∀ (f : Trig) (p r : ℂ), f ≠ 0 → zeros f = {p, r} → r ≠ p₁ → r ≠ p₂ → ¬ q ∣ f := by
    rintro f p r hf hzf h3 h4 ⟨g, rfl⟩
    have hg : g ≠ 0 := right_ne_zero_of_mul hf
    have hc := congrArg Multiset.card hzf
    rw [card_zeros hf, deg_mul h0 hg, h] at hc
    have hg0 : zeros g = 0 := by
      rw [← Multiset.card_eq_zero, card_zeros hg]
      simp at hc
      omega
    have hm : r ∈ zeros (q * g) := by simp [hzf]
    rw [zeros_mul h0 hg, hg0, add_zero, hz] at hm
    simp [h3, h4] at hm
  intro hp
  rcases hp.dvd_or_dvd hdvd with hd | hd
  · exact hno f₁ p₁ r₁ hf₁ hz₁ hr1 hr2 hd
  · exact hno f₂ p₂ r₂ hf₂ hz₂ hs1 hs2 hd

/-! ## Step 3: without a zero on the circle the quotient is `ℂ` -/

/-- The map `f ↦ f(a)` from `T` to `ℂ`; it keeps the real numbers fixed. -/
def evT (a : ℂ) (ha : a ≠ 0) : Trig →ₐ[ℝ] ℂ :=
  { (ev a ha).comp Trig.val.toRingHom with
    commutes' := fun r => ev_C a ha r }

theorem evT_apply (a : ℂ) (ha : a ≠ 0) (f : Trig) : evT a ha f = ev a ha f := rfl

theorem evT_surjective {a : ℂ} (ha : a ≠ 0) (hn : ‖a‖ ≠ 1) : Function.Surjective (evT a ha) := by
  -- a value that is not real gives all of `ℂ`
  have key : ∀ f : Trig, (evT a ha f).im ≠ 0 → Function.Surjective (evT a ha) := by
    intro f hf z
    refine ⟨algebraMap ℝ Trig (z.re - z.im / (evT a ha f).im * (evT a ha f).re) +
      (z.im / (evT a ha f).im) • f, ?_⟩
    rw [_root_.map_add, map_smul, AlgHom.commutes]
    apply Complex.ext
    · simp
    · simp [hf]
  by_contra hs
  have hx : (evT a ha (cos 1)).im = 0 := by_contra fun h => hs (key _ h)
  have hy : (evT a ha (sin 1)).im = 0 := by_contra fun h => hs (key _ h)
  set x := evT a ha (cos 1) with hxd
  set y := evT a ha (sin 1) with hyd
  have hx1 : x = 1 / 2 * (a + a⁻¹) := by simp [hxd, evT_apply, cos_coe]
  have hy1 : y = 1 / (2 * Complex.I) * (a - a⁻¹) := by
    simp only [hyd, evT_apply, sin_coe, map_mul, map_sub, ev_C, ev_T, zpow_one, zpow_neg]
  have hxy : a = x + y * Complex.I := by
    rw [hx1, hy1]
    field_simp
    ring
  have hone : x ^ 2 + y ^ 2 = 1 := by
    rw [hx1, hy1]
    have := Complex.I_sq
    field_simp
    rw [this]
    ring
  have hxr : x = (x.re : ℂ) := Complex.ext rfl (by simpa using hx)
  have hyr : y = (y.re : ℂ) := Complex.ext rfl (by simpa using hy)
  apply hn
  have h2 : x.re ^ 2 + y.re ^ 2 = 1 := by
    rw [hxr, hyr] at hone
    exact_mod_cast hone
  have h3 : ‖a‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hxy]
    simp [hx, hy]
    linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).mp h3

/-- The kernel of `f ↦ f(a)` consists of the multiples of `q`. -/
theorem ker_evT {q : Trig} (h0 : q ≠ 0) {a : ℂ} (ha : a ≠ 0) (hn : ‖a‖ ≠ 1)
    (hz : zeros q = {a, refl a}) : RingHom.ker (evT a ha : Trig →+* ℂ) = Ideal.span {q} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change ev a ha f = 0 ↔ _
  by_cases hf : f = 0
  · simp [hf]
  · rw [← mem_zeros hf ha, dvd_iff h0 hf, hz, ← small_pair hn]
    refine ⟨small_le (zeros_symm hf), fun h => mem_of_le h ?_⟩
    simp [small_pair hn]

/-- `T/(q) ≅ ℂ` by `f ↦ f(a)`. -/
theorem quotient_iso {q : Trig} (h0 : q ≠ 0) {a : ℂ} (ha : a ≠ 0) (hn : ‖a‖ ≠ 1)
    (hz : zeros q = {a, refl a}) :
    ∃ e : (Trig ⧸ Ideal.span {q}) ≃ₐ[ℝ] ℂ, ∀ f : Trig, e (Ideal.Quotient.mk _ f) = ev a ha f :=
  ⟨(Ideal.quotientEquivAlgOfEq ℝ (ker_evT h0 ha hn hz).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evT_surjective ha hn)), fun _ => rfl⟩

theorem prime_of_iso {q : Trig} (h0 : q ≠ 0) (e : (Trig ⧸ Ideal.span {q}) ≃ₐ[ℝ] ℂ) : Prime q := by
  have : IsDomain (Trig ⧸ Ideal.span {q}) := e.toMulEquiv.isDomain ℂ
  rw [← Ideal.span_singleton_prime h0]
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

/-! ## The theorem -/

theorem no_zero_iff {q : Trig} (h0 : q ≠ 0) :
    (∀ t : ℝ, val t q ≠ 0) ↔ ∀ a ∈ zeros q, ‖a‖ ≠ 1 := by
  constructor
  · intro h a ha hn
    obtain ⟨t, rfl⟩ := exists_angle hn
    exact h t ((mem_circ_zeros h0 t).mp (mem_circ.mpr ⟨ha, hn⟩))
  · intro h t ht
    have := mem_circ.mp ((mem_circ_zeros h0 t).mpr ht)
    exact h _ this.1 this.2

theorem prime_iff {q : Trig} (h : deg q = 1) : Prime q ↔ ∀ t : ℝ, val t q ≠ 0 := by
  have h0 : q ≠ 0 := ne_zero_of_deg (by omega)
  rw [no_zero_iff h0]
  rcases two_zeros h with ⟨a, b, ha, hb, hz⟩ | ⟨a, ha, hn, hz⟩
  · exact iff_of_false (not_prime h ha hb hz) fun h' => h' a (by simp [hz]) ha
  · obtain ⟨e, -⟩ := quotient_iso h0 ha hn hz
    refine iff_of_true (prime_of_iso h0 e) fun b hb => ?_
    rw [hz] at hb
    simp at hb
    rcases hb with rfl | rfl
    · exact hn
    · rwa [norm_refl, ne_eq, inv_eq_one]

/-- **`ring.circle.primes`**, with the proof `ring.circle.primes.proof`. (a) The irreducible
elements of `T` are those of degree `1`. (b) An element of degree `1` is prime exactly if it has no
zero on the circle; then its zeros are `a ≠ 1/conj a`, and `f ↦ f(a)` gives `T/(q) ≅ ℂ`. The
examples are `2 - cos t`, `cos t`, `1 - cos t` and `sin t`. -/
theorem primes :
    (∀ q : Trig, Irreducible q ↔ deg q = 1) ∧
    (∀ q : Trig, deg q = 1 → (Prime q ↔ ∀ t : ℝ, val t q ≠ 0)) ∧
    (∀ q : Trig, deg q = 1 → (∀ t : ℝ, val t q ≠ 0) →
      ∃ (a : ℂ) (ha : a ≠ 0), a ≠ 1 / conj a ∧ IsZeros q {a, 1 / conj a} ∧
        ∃ e : (Trig ⧸ Ideal.span {q}) ≃ₐ[ℝ] ℂ,
          ∀ f : Trig, e (Ideal.Quotient.mk _ f) = ev a ha f) ∧
    Prime (2 - cos 1 : Trig) ∧
    (∀ q ∈ ({cos 1, 1 - cos 1, sin 1} : Set Trig), Irreducible q ∧ ¬ Prime q) := by
  have e1 : (2 - cos 1 : Trig) = line 2 (-1) 0 := by
    simp [line, sub_eq_add_neg, map_ofNat (algebraMap ℝ Trig) 2]
  have e2 : (1 - cos 1 : Trig) = line 1 (-1) 0 := by simp [line, sub_eq_add_neg]
  refine ⟨irreducible_iff, fun q => prime_iff, fun q h hn => ?_, ?_, ?_⟩
  · have h0 : q ≠ 0 := ne_zero_of_deg (by omega)
    rw [no_zero_iff h0] at hn
    rcases two_zeros h with ⟨a, b, ha, hb, hz⟩ | ⟨a, ha, hn, hz⟩
    · exact absurd ha (hn a (by simp [hz]))
    · refine ⟨a, ha, fun e => hn ((refl_eq_iff ha).mp e.symm), ?_, quotient_iso h0 ha hn hz⟩
      have := isZeros h0
      rwa [hz] at this
  · have hd : deg (2 - cos 1 : Trig) = 1 := by rw [e1]; exact deg_line (by simp)
    rw [prime_iff hd]
    intro t ht
    rw [Subalgebra.coe_sub, map_sub, val_cos] at ht
    have h2 : val t ((2 : Trig) : A) = 2 := map_ofNat ((val t).comp Trig.val.toRingHom) 2
    rw [h2] at ht
    have h3 : (2 : ℝ) - Real.cos (((1 : ℤ) : ℝ) * t) = 0 := by exact_mod_cast ht
    linarith [Real.cos_le_one (((1 : ℤ) : ℝ) * t)]
  · have key : ∀ q : Trig, deg q = 1 → (∃ t : ℝ, val t q = 0) → Irreducible q ∧ ¬ Prime q :=
      fun q hd ⟨t, ht⟩ => ⟨Degree.irreducible hd, fun hp => (prime_iff hd).mp hp t ht⟩
    rintro q (rfl | rfl | rfl)
    · exact key _ (by rw [cos_eq_line]; exact deg_line (by simp)) ⟨Real.pi / 2, by simp⟩
    · exact key _ (by rw [e2]; exact deg_line (by simp)) ⟨0, by
        rw [Subalgebra.coe_sub, map_sub, val_cos]; simp⟩
    · exact key _ (by rw [sin_eq_line]; exact deg_line (by simp)) ⟨0, by simp⟩

end

end Arche.Lessons.Next.N1Circle.Primes
