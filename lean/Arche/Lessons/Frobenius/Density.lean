import Arche.Lessons.AnalyticPrimes.Dirichlet
import Arche.Lessons.Frobenius.Quadratic

/-!
# Every element of the group is a Frobenius element

The first section completes the steps of `Arche.Lessons.AnalyticPrimes.Dirichlet` to the cited
theorem of Dirichlet: for `a` prime to `q` the sum of `p ^ (-s)` over the primes `p ≡ a` is
`log (1 / (s - 1)) / φ(q)` up to a bounded error.
-/

namespace Arche.Lessons.Frobenius.Density

open Filter Topology

section dirichlet
open Complex Arche.Lessons.AnalyticPrimes.Dirichlet

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma norm_z_le (χ : DirichletCharacter ℂ q) {s t : ℝ} (h : t ≤ s) (p : Nat.Primes) :
    ‖z χ s p‖ ≤ (p : ℝ) ^ (-t) := by
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  rw [z, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re, ofReal_re]
  calc _ ≤ 1 * (p : ℝ) ^ (-s) := by
        gcongr; exact χ.norm_le_one _
    _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le p1 (neg_le_neg h)

omit [NeZero q] in
lemma ell_continuous (χ : DirichletCharacter ℂ q) : ContinuousOn (ell χ) (Set.Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (Set.mem_Ioi.mp hs)
  have half (s : ℝ) (hs : s ∈ Set.Ici t) (p : Nat.Primes) : ‖-z χ s p‖ ≤ 1 / 2 := by
    rw [norm_neg]
    refine (norm_z_le χ (le_trans ht.le hs) p).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast p.prop.two_le)
  have c : ContinuousOn (ell χ) (Set.Ici t) := by
    refine continuousOn_tsum (u := fun p : Nat.Primes => 3 / 2 * (p : ℝ) ^ (-t)) ?_ ?_ ?_
    · intro p
      have pn : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
      refine ContinuousOn.neg (ContinuousOn.clog ?_ fun s hs => ?_)
      · unfold z
        refine continuousOn_const.sub (continuousOn_const.mul (Continuous.continuousOn ?_))
        exact (continuous_ofReal.neg).const_cpow (Or.inl pn)
      · rw [sub_eq_add_neg]
        exact mem_slitPlane_of_norm_lt_one ((half s hs p).trans_lt (by norm_num))
    · exact (Nat.Primes.summable_rpow.mpr (neg_lt_neg ht)).mul_left _
    · intro p s hs
      rw [norm_neg, sub_eq_add_neg]
      refine (norm_log_one_add_half_le_self (half s hs p)).trans ?_
      rw [norm_neg]
      gcongr
      exact norm_z_le χ hs p
  exact (c.continuousAt (Ici_mem_nhds hts)).continuousWithinAt

lemma exp_ell (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    exp (ell χ s) = χ.LFunction s := by
  rw [exponential χ hs, DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hs)]

/-- For a nonprincipal character the prime sum stays bounded, as `L(1, χ) ≠ 0`. -/
lemma nonprincipal (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ‖P χ s‖ ≤ C := by
  let l := χ.LFunction 1
  have l0 : l ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have cont : Continuous fun s : ℝ => χ.LFunction s / l :=
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp continuous_ofReal).div_const _
  have near : ∀ᶠ s : ℝ in 𝓝 1, ‖χ.LFunction s / l - 1‖ < 1 / 2 := by
    have t : Tendsto (fun s : ℝ => ‖χ.LFunction s / l - 1‖) (𝓝 1) (𝓝 0) := by
      have := ((cont.sub continuous_const).norm (E := ℂ)).tendsto (f := fun s : ℝ =>
        ‖χ.LFunction s / l - 1‖) 1
      simpa [l, div_self l0] using this
    exact t.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp near
  have near (s : ℝ) (hs : s ∈ Set.Ioo 1 (1 + δ)) : ‖χ.LFunction s / l - 1‖ < 1 / 2 :=
    near (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  let g := fun s : ℝ => log (χ.LFunction s / l)
  have slit (s : ℝ) (hs : s ∈ Set.Ioo 1 (1 + δ)) : χ.LFunction s / l ∈ slitPlane := by
    have := mem_slitPlane_of_norm_lt_one ((near s hs).trans (by norm_num : (1 / 2 : ℝ) < 1))
    simpa using this
  have hc : ContinuousOn (fun s => ell χ s - g s) (Set.Ioo 1 (1 + δ)) :=
    ((ell_continuous χ).mono fun s (hs : s ∈ Set.Ioo 1 (1 + δ)) => hs.1).sub (cont.continuousOn.clog slit)
  -- the difference is a logarithm of the constant `l`, so it is constant
  have he (s : ℝ) (hs : s ∈ Set.Ioo 1 (1 + δ)) : exp (ell χ s - g s) = l := by
    have ne := slitPlane_ne_zero (slit s hs)
    rw [exp_sub, exp_ell χ hs.1, exp_log ne]
    have : χ.LFunction s ≠ 0 := fun h => ne (by rw [h, zero_div])
    field_simp
  let m := 1 + δ / 2
  have hm : m ∈ Set.Ioo 1 (1 + δ) := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have const (s : ℝ) (hs : s ∈ Set.Ioo 1 (1 + δ)) : ell χ s - g s = ell χ m - g m :=
    isCoveringMap_exp.isSeparatedMap.constOn_of_comp
      isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective isPreconnected_Ioo hc
      (fun a ha b hb => Subtype.ext ((he a ha).trans (he b hb).symm)) hs hm
  refine ⟨1 + ‖ell χ m - g m‖ + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + δ)] with s hs
  have b1 := errorBound χ hs.1
  have b2 : ‖g s‖ ≤ 1 := by
    have := norm_log_one_add_half_le_self (near s hs).le
    rw [add_sub_cancel] at this
    exact this.trans (by linarith [near s hs])
  have : P χ s = -(ell χ s - P χ s) + (ell χ m - g m) + g s := by rw [← const s hs]; ring
  rw [this]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  gcongr

/-- For the principal character the prime sum has the size of `log (1 / (s - 1))`. -/
lemma principal : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
    |(P (1 : DirichletCharacter ℂ q) s).re - Real.log (1 / (s - 1))| ≤ C := by
  let r : ℂ := ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
  have r0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
    exact_mod_cast h1.ne'
  have map : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : s ≠ 1 := ne_of_gt (Set.mem_Ioi.mp hs)
      exact fun h => this (by exact_mod_cast Set.mem_singleton_iff.mp h)
  have t := ((DirichletCharacter.LFunctionTrivChar_residue_one (N := q)).comp map).norm
  have t := (Real.continuousAt_log (norm_ne_zero_iff.mpr r0)).tendsto.comp t
  have ev := (t.sub_const (Real.log ‖r‖)).norm
  rw [sub_self, norm_zero] at ev
  refine ⟨1 + (|Real.log ‖r‖| + 1), ?_⟩
  filter_upwards [ev.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with s h1 hs
  have hs : 1 < s := hs
  have spos : 0 < s - 1 := by linarith
  have e := congrArg norm (exp_ell (1 : DirichletCharacter ℂ q) hs)
  rw [norm_exp] at e
  have e2 : Real.log ‖((s : ℂ) - 1) * DirichletCharacter.LFunctionTrivChar q s‖ =
      Real.log (s - 1) + (ell (1 : DirichletCharacter ℂ q) s).re := by
    rw [norm_mul, DirichletCharacter.LFunctionTrivChar, ← e, Real.log_mul _ (Real.exp_pos _).ne',
      Real.log_exp]
    · congr 2
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg spos.le]
    · rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg spos.le]; exact spos.ne'
  simp only [Function.comp_apply, e2, Real.norm_eq_abs] at h1
  have h2 := (abs_re_le_norm _).trans (errorBound (1 : DirichletCharacter ℂ q) hs)
  rw [sub_re] at h2
  rw [one_div, Real.log_inv]
  have h3 := neg_abs_le (Real.log ‖r‖)
  have h4 := le_abs_self (Real.log ‖r‖)
  rw [abs_lt] at h1
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The theorem of Dirichlet in the form that the proof cites. -/
theorem dirichlet {a : ZMod q} (ha : IsUnit a) : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
    |(∑' p : Nat.Primes, if a = (p : ZMod q) then (p : ℝ) ^ (-s) else 0) -
      (q.totient : ℝ)⁻¹ * Real.log (1 / (s - 1))| ≤ C := by
  classical
  have all : ∀ ψ : DirichletCharacter ℂ q, ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |(ψ a⁻¹ * P ψ s).re - if ψ = 1 then Real.log (1 / (s - 1)) else 0| ≤ C := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      have : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 := by
        obtain ⟨u, rfl⟩ := ha
        rw [ZMod.inv_coe_unit]; exact MulChar.one_apply_coe _
      simpa [this] using principal (q := q)
    · obtain ⟨C, hC⟩ := nonprincipal ψ h
      refine ⟨C, hC.mono fun s hs => ?_⟩
      rw [ite_eq_right h, sub_zero]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans hs
  choose C hC using all
  refine ⟨(q.totient : ℝ)⁻¹ * ∑ ψ, C ψ, ?_⟩
  filter_upwards [eventually_all.mpr hC, self_mem_nhdsWithin] with s h hs
  have f := congrArg re (filterPrimes ha (Set.mem_Ioi.mp hs))
  have left : (∑' p : Nat.Primes, if a = (p : ZMod q) then (p : ℂ) ^ (-(s : ℂ)) else 0) =
      ((∑' p : Nat.Primes, if a = (p : ZMod q) then (p : ℝ) ^ (-s) else 0 : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    refine tsum_congr fun p => ?_
    split
    · rw [ofReal_cpow (by positivity)]; simp
    · simp
  rw [left, ofReal_re, show (q.totient : ℂ)⁻¹ = ((q.totient : ℝ)⁻¹ : ℝ) by push_cast; rfl,
    re_ofReal_mul, re_sum] at f
  rw [f, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q.totient : ℝ)⁻¹)]
  gcongr
  have : ∑ ψ : DirichletCharacter ℂ q, (ψ a⁻¹ * P ψ s).re - Real.log (1 / (s - 1)) =
      ∑ ψ : DirichletCharacter ℂ q,
        ((ψ a⁻¹ * P ψ s).re - if ψ = 1 then Real.log (1 / (s - 1)) else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  rw [this]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ψ _ => h ψ)

end dirichlet

/-- The sum of `p ^ (-s)` over the primes in `A`. -/
noncomputable def primeSum (A : Set ℕ) (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, A.indicator (fun n => (n : ℝ) ^ (-s)) p

/-- `A` has the density `δ`: for real `s → 1`, `s > 1`, the quotient of the sum of `p ^ (-s)` over
the primes in `A` and `log (1 / (s - 1))` tends to `δ`. -/
def HasDensity (A : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ => primeSum A s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 δ)

lemma summable (A : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable fun p : Nat.Primes => A.indicator (fun n => (n : ℝ) ^ (-s)) p := by
  refine (Nat.Primes.summable_rpow.mpr (neg_lt_neg hs)).of_nonneg_of_le (fun p => ?_) fun p => ?_
  · exact Set.indicator_nonneg (fun n _ => by positivity) _
  · exact Set.indicator_le_self' (fun n _ => by positivity) _

/-- Finitely many primes do not matter. -/
lemma finite_change {A B : Set ℕ} (F : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ F → (p ∈ A ↔ p ∈ B)) {s : ℝ} (hs : 1 < s) :
    |primeSum A s - primeSum B s| ≤ F.card := by
  classical
  rw [primeSum, primeSum, ← (summable A hs).tsum_sub (summable B hs)]
  let F' : Finset Nat.Primes := F.preimage (fun p => (p : ℕ)) Subtype.val_injective.injOn
  rw [tsum_eq_sum (s := F') fun p hp => ?_]
  · calc _ ≤ ∑ p ∈ F', (1 : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          have b0 : (0 : ℝ) ≤ (p : ℝ) ^ (-s) := by positivity
          have b1 : (p : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast p.prop.one_lt.le) (by linarith)
          by_cases ha : (p : ℕ) ∈ A <;> by_cases hb : (p : ℕ) ∈ B <;>
            simp [ha, hb, abs_of_nonneg b0, b1]
      _ = F'.card := by simp
      _ ≤ F.card := by
          have : F'.card ≤ F.card := Finset.card_le_card_of_injOn (fun p : Nat.Primes => (p : ℕ))
            (fun p hp => Finset.mem_preimage.mp hp) Subtype.val_injective.injOn
          exact_mod_cast this
  · have := h p p.prop fun hF => hp (Finset.mem_preimage.mpr hF)
    by_cases ha : (p : ℕ) ∈ A
    · simp [ha, this.mp ha]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem fun hb => ha (this.mpr hb), sub_self]

lemma log_atTop : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  simp_rw [one_div]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (sub_self 1)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (Set.mem_Ioi.mp hs)

/-- A sum of the size `δ log (1 / (s - 1)) + O(1)` gives the density `δ`. -/
lemma hasDensity_of_bounded {A : Set ℕ} {δ C : ℝ}
    (h : ∀ᶠ s : ℝ in 𝓝[>] 1, |primeSum A s - δ * Real.log (1 / (s - 1))| ≤ C) :
    HasDensity A δ := by
  have t : Tendsto (fun s : ℝ => C / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  rw [HasDensity, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [h, log_atTop.eventually_gt_atTop 0] with s h pos
  rw [Real.norm_eq_abs, div_sub' pos.ne', abs_div, abs_of_pos pos, mul_comm]
  gcongr

lemma HasDensity.congr {A B : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) (F : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ F → (p ∈ A ↔ p ∈ B)) : HasDensity B δ := by
  have t : Tendsto (fun s : ℝ => (F.card : ℝ) / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  have d : Tendsto (fun s : ℝ => primeSum B s / Real.log (1 / (s - 1)) -
      primeSum A s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t
    filter_upwards [log_atTop.eventually_gt_atTop 0, self_mem_nhdsWithin] with s pos hs
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
    gcongr
    exact finite_change F h hs
  simpa [HasDensity] using d.add hA

/-- A set of positive density has infinitely many primes. -/
lemma HasDensity.infinite {A : Set ℕ} {δ : ℝ} (hA : HasDensity A δ) (pos : 0 < δ) :
    {p : ℕ | p.Prime ∧ p ∈ A}.Infinite := by
  intro fin
  have h0 : HasDensity ∅ δ := hA.congr fin.toFinset fun p hp hn => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and] at hn
    simpa using hn hp
  have : HasDensity ∅ 0 := by simp [HasDensity, primeSum]
  exact pos.ne' (tendsto_nhds_unique h0 this)

/-- A union of `k` residue classes prime to `n` has the density `k / φ(n)`. -/
lemma classes (n : ℕ) [NeZero n] (R : Finset (ZMod n)ˣ) :
    HasDensity {p | ∃ a ∈ R, ((a : (ZMod n)ˣ) : ZMod n) = (p : ZMod n)}
      (R.card * (n.totient : ℝ)⁻¹) := by
  classical
  choose C hC using fun a : (ZMod n)ˣ => dirichlet a.isUnit
  refine hasDensity_of_bounded (C := ∑ a ∈ R, C a) ?_
  filter_upwards [(eventually_all (ι := (ZMod n)ˣ)).mpr hC, self_mem_nhdsWithin] with s h hs
  have sum : primeSum {p | ∃ a ∈ R, ((a : (ZMod n)ˣ) : ZMod n) = (p : ZMod n)} s =
      ∑ a ∈ R, ∑' p : Nat.Primes, if (a : ZMod n) = (p : ZMod n) then (p : ℝ) ^ (-s) else 0 := by
    have ind (a : (ZMod n)ˣ) (p : Nat.Primes) :
        (if (a : ZMod n) = (p : ZMod n) then (p : ℝ) ^ (-s) else 0) =
          Set.indicator {m : ℕ | (a : ZMod n) = (m : ZMod n)} (fun m => (m : ℝ) ^ (-s)) p := by
      simp [Set.indicator_apply]
    simp_rw [ind]
    rw [← Summable.tsum_finsetSum fun a _ => summable _ hs, primeSum]
    refine tsum_congr fun p => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hp : ∃ a ∈ R, ((a : (ZMod n)ˣ) : ZMod n) = (p : ZMod n)
    · obtain ⟨a, ha, e⟩ := hp
      rw [ite_eq_left ⟨a, ha, e⟩, Finset.sum_eq_single_of_mem a ha, ite_eq_left e]
      intro b _ hb
      exact ite_eq_right fun e' => hb (Units.ext (e'.trans e.symm))
    · rw [ite_eq_right hp, Finset.sum_eq_zero]
      exact fun a ha => ite_eq_right fun e => hp ⟨a, ha, e⟩
  rw [sum, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h a)

section frobenius
open NumberField Module Arche.Lessons.Frobenius
open Ideal (span)

variable {L : Type*} [Field L] [NumberField L]

/-- The set `M_σ` of the unramified primes `p` with `Fr_p = σ`. (The group is abelian in the
theorem, so the prime ideal above `p` does not matter.) -/
def M (σ : Gal(L/ℚ)) : Set ℕ :=
  {p | p.Prime ∧ ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ (p : 𝓞 L) ∈ Q ∧
    Q.inertia Gal(L/ℚ) = ⊥ ∧ IsArithFrobAt ℤ σ Q}

variable {E : Type*} [Field E] [NumberField E] [Algebra L E] {n : ℕ} [NeZero n]

/-- Step 1. For `p ∤ n` the Frobenius element of `p` in `L` is `σ_p` restricted to `L`. -/
theorem step1 [IsGalois ℚ L] [IsCyclotomicExtension {n} ℚ E] {ζ : 𝓞 E} (hζ : IsPrimitiveRoot ζ n)
    {p : ℕ} [hp : Fact p.Prime] (hn : ¬ p ∣ n) {τ : Gal(E/ℚ)} (hτ : τ • ζ = ζ ^ p)
    (σ : Gal(L/ℚ)) : p ∈ M σ ↔ τ.restrictNormal L = σ := by
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  constructor
  · rintro ⟨-, Q, _, hQ, unr, fro⟩
    -- a prime ideal of the large field above `Q`
    have := Element.maximal Q hQ
    obtain ⟨Q', _, o⟩ := (inferInstance : Nonempty (Ideal.primesOver Q (𝓞 E)))
    have e : Q'.under (𝓞 L) = Q := o.over.symm
    have hQ' : (p : 𝓞 E) ∈ Q' := by
      have : (p : 𝓞 L) ∈ Q'.under (𝓞 L) := e ▸ hQ
      rw [Ideal.under_def, Ideal.mem_comap] at this
      simpa using this
    have h := (Element.restrict (K := L) Q' hQ' (((Cyclotomic.partA hζ hn Q' hQ').2 τ).mpr hτ)).2
    rw [e] at h
    exact (Element.partA Q hQ unr).1.unique h fro
  · rintro rfl
    obtain ⟨Q, _, hQ⟩ := Element.exists_prime E p
    obtain ⟨unr, fro⟩ := Cyclotomic.partA hζ hn Q hQ
    obtain ⟨h1, h2⟩ := Element.restrict (K := L) Q hQ ((fro τ).mpr hτ)
    exact ⟨hp.out, Q.under (𝓞 L), inferInstance, h1, Element.unramified_below Q hQ unr, h2⟩

/-- Step 2. Exactly `φ(n) / |G|` residues restrict to `σ`, so the density is `1 / |G|`. -/
theorem step2 [IsGalois ℚ L] [IsCyclotomicExtension {n} ℚ E] (σ : Gal(L/ℚ)) :
    HasDensity (M σ) (1 / Nat.card Gal(L/ℚ)) := by
  classical
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  obtain ⟨ζ, hζ⟩ : ∃ ζ : 𝓞 E, IsPrimitiveRoot ζ n :=
    ⟨_, (IsCyclotomicExtension.zeta_spec n ℚ E).toInteger_isPrimitiveRoot⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod n E
  let r : (ZMod n)ˣ →* Gal(L/ℚ) := (AlgEquiv.restrictNormalHom L).comp e.symm.toMonoidHom
  have rs : Function.Surjective r :=
    (AlgEquiv.restrictNormalHom_surjective E).comp e.symm.surjective
  let R : Finset (ZMod n)ˣ := Finset.univ.filter fun a => r a = σ
  have card : R.card * Nat.card Gal(L/ℚ) = n.totient := by
    have fib (τ : Gal(L/ℚ)) : (Finset.univ.filter fun a => r a = τ).card = R.card :=
      MonoidHom.card_fiber_eq_of_mem_range r (rs τ) (rs σ)
    have := Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _
    rw [Finset.sum_congr rfl fun τ _ => fib τ, Finset.sum_const, Finset.card_univ,
      Finset.card_univ, ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, smul_eq_mul] at this
    rw [this, mul_comm]
  have tot : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have dens : (R.card : ℝ) * (n.totient : ℝ)⁻¹ = 1 / Nat.card Gal(L/ℚ) := by
    have g0 : (Nat.card Gal(L/ℚ) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [← card] at tot ⊢
    push_cast at tot ⊢
    have := left_ne_zero_of_mul tot
    field_simp
  rw [← dens]
  refine (classes n R).congr n.primeFactors fun p hp hpn => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ n := fun h => hpn (Nat.mem_primeFactors.mpr ⟨hp, h, NeZero.ne n⟩)
  let u := ZMod.unitOfCoprime p ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
  have act : e.symm u • ζ = ζ ^ p := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n E _ hζ.pow_eq_one]
    change ζ ^ (e (e.symm u) : ZMod n).val = _
    rw [MulEquiv.apply_symm_apply, Cyclotomic.pow_eq_iff hζ, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast]
    exact Nat.mod_modEq p n
  rw [step1 hζ hn act σ]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = u := Units.ext (by rw [h, ZMod.coe_unitOfCoprime])
    exact this ▸ (Finset.mem_filter.mp ha).2
  · exact fun h => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ZMod.coe_unitOfCoprime _ _⟩

/-- The group of a subfield of a cyclotomic field is abelian. -/
lemma abelian [IsGalois ℚ L] [IsCyclotomicExtension {n} ℚ E] (a b : Gal(L/ℚ)) :
    a * b = b * a := by
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  let e := IsCyclotomicExtension.Rat.galEquivZMod n E
  let r : (ZMod n)ˣ →* Gal(L/ℚ) := (AlgEquiv.restrictNormalHom L).comp e.symm.toMonoidHom
  have rs : Function.Surjective r :=
    (AlgEquiv.restrictNormalHom_surjective E).comp e.symm.surjective
  obtain ⟨u, rfl⟩ := rs a
  obtain ⟨v, rfl⟩ := rs b
  rw [← map_mul, mul_comm, map_mul]

open Polynomial IntermediateField in
/-- Step 3 for a square root `y` of `d` in a cyclotomic field, with the group of `ℚ(y)`. -/
theorem step3 (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ E] {d : ℤ} (hd : ¬ IsSquare d)
    {y : E} (hy : y ^ 2 = d) : HasDensity {p | IsSquare (d : ZMod p)} (1 / 2) := by
  have d0 : d ≠ 0 := by rintro rfl; exact hd IsSquare.zero
  have galE : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  let L : IntermediateField ℚ E := ℚ⟮y⟯
  have ab : ∀ a b : Gal(E/ℚ), a * b = b * a := abelian (n := n) (E := E)
  have nor : L.fixingSubgroup.Normal := ⟨fun a ha b => by
    rwa [ab b a, mul_inv_cancel_right]⟩
  have gal : IsGalois ℚ L := (InfiniteGalois.normal_iff_isGalois L).mp nor
  have int : IsIntegral ℚ y := IsIntegral.of_finite ℚ y
  -- the field has degree `2`
  have notin : y ∉ (algebraMap ℚ E).range := by
    rintro ⟨r, rfl⟩
    have : r ^ 2 = (d : ℚ) := by
      apply (algebraMap ℚ E).injective
      rw [map_pow, hy, map_intCast]
    exact hd (Rat.isSquare_intCast_iff.mp ⟨r, by rw [← this, sq]⟩)
  have deg : Nat.card Gal(L/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, adjoin.finrank int]
    refine le_antisymm ?_ ((minpoly.two_le_natDegree_iff int).mpr notin)
    have dv : minpoly ℚ y ∣ X ^ 2 - C (d : ℚ) := minpoly.dvd ℚ y (by simp [hy])
    have := natDegree_le_of_dvd dv (X_pow_sub_C_ne_zero two_pos _)
    rwa [natDegree_X_pow_sub_C] at this
  have dens := step2 (n := n) (E := E) (1 : Gal(L/ℚ))
  rw [deg] at dens
  obtain ⟨x, hx, hx2⟩ := Quadratic.integral (L := L) (y := AdjoinSimple.gen ℚ y) (d := d)
    (Subtype.ext (by simpa using hy))
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, Int.cast_eq_zero] at hx2
    exact d0 hx2
  have gen (σ : Gal(L/ℚ)) (h : σ • x = x) : σ = 1 := by
    have : σ.toAlgHom = (1 : Gal(L/ℚ)).toAlgHom := by
      apply (adjoin.powerBasis int).algHom_ext
      rw [adjoin.powerBasis_gen, ← hx]
      exact congrArg (algebraMap (𝓞 L) L) h
    exact AlgEquiv.coe_toAlgHom_injective this
  obtain ⟨ζ, hζ⟩ : ∃ ζ : 𝓞 E, IsPrimitiveRoot ζ n :=
    ⟨_, (IsCyclotomicExtension.zeta_spec n ℚ E).toInteger_isPrimitiveRoot⟩
  refine (by simpa using dens : HasDensity (M (1 : Gal(L/ℚ))) (1 / 2)).congr
    (n.primeFactors ∪ {2} ∪ d.natAbs.primeFactors) fun p hp hF => ?_
  have : Fact p.Prime := ⟨hp⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or, Nat.mem_primeFactors, not_and] at hF
  have hn : ¬ p ∣ n := fun h => hF.1.1 hp h (NeZero.ne n)
  have hpd : ¬ (p : ℤ) ∣ d := fun h =>
    hF.2 hp (Int.natCast_dvd.mp h) (Int.natAbs_ne_zero.mpr d0)
  obtain ⟨τ, hτ⟩ := Cyclotomic.exists_sigma hζ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
  obtain ⟨-, Q, _, hQ, unr, fro⟩ := (step1 (L := L) hζ hn hτ _).mpr rfl
  have act := Shared.frob_sqrt hF.1.2 hx2 hpd Q hQ fro
  have cast : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [step1 (L := L) hζ hn hτ]
  change _ ↔ IsSquare (d : ZMod p)
  rw [← legendreSym.eq_one_iff p cast]
  constructor
  · intro h
    rw [h, one_smul] at act
    have : ((1 : ℤ) : 𝓞 L) * x = (legendreSym p d : 𝓞 L) * x := by simpa using act
    exact_mod_cast (mul_right_cancel₀ x0 this).symm
  · intro h
    rw [h, Int.cast_one, one_mul] at act
    exact gen _ act

end frobenius

open IntermediateField in
/-- Step 3. An integer `d` that is not a square is a square modulo `p` for half of the primes:
write `d = d' k ^ 2` with a squarefree `d'`. -/
theorem squares (d : ℤ) (hd : ¬ IsSquare d) : HasDensity {p | IsSquare (d : ZMod p)} (1 / 2) := by
  have d0 : d ≠ 0 := by rintro rfl; exact hd IsSquare.zero
  obtain ⟨k, a, hak, sf⟩ := exists_sq_mul_squarefree d.natAbs
  let d' : ℤ := d.sign * a
  have dd : d = k ^ 2 * d' := by
    rw [← Int.sign_mul_natAbs d, ← hak]
    simp only [d']
    push_cast; ring
  have k0 : k ≠ 0 := by rintro rfl; simp at dd; exact d0 dd
  have sf' : Squarefree d' := by
    rw [← Int.squarefree_natAbs]
    simpa [d', Int.natAbs_mul, Int.natAbs_sign_of_ne_zero d0] using sf
  have : NeZero (Quadratic.level d') := ⟨by
    unfold Quadratic.level; split <;> simp [sf'.ne_zero]⟩
  obtain ⟨y, hy, hy2⟩ := Quadratic.step1 _ sf' rfl
    (Complex.isPrimitiveRoot_exp (Quadratic.level d') (NeZero.ne _)) (mem_adjoin_simple_self ℚ _)
  obtain ⟨_, _⟩ := Cyclotomic.complex (Quadratic.level d')
  have ns : ¬ IsSquare d' := by
    rintro ⟨m, hm⟩
    exact hd ⟨k * m, by rw [dd, hm]; ring⟩
  refine (step3 (Quadratic.level d')
    (E := ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (Quadratic.level d' : ℕ))⟯) ns
    (y := ⟨y, hy⟩) (Subtype.ext (by push_cast; exact hy2))).congr k.primeFactors fun p hp hF => ?_
  have : Fact p.Prime := ⟨hp⟩
  have kp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hF (Nat.mem_primeFactors.mpr ⟨hp, h, k0⟩)
  change IsSquare (d' : ZMod p) ↔ IsSquare (d : ZMod p)
  rw [dd]
  push_cast
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨k * r, by rw [hr]; ring⟩
  · rintro ⟨r, hr⟩
    refine ⟨r / k, ?_⟩
    field_simp
    linear_combination hr

open NumberField Module in
/-- nt.frobenius.density.proof. `L` is Galois over `ℚ` and contained in the field `E` of the
`n`-th roots of unity. -/
theorem density (L E : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
    [Algebra L E] (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ E] :
    -- the group is abelian, so an unramified prime has one Frobenius element
    ((∀ (σ : Gal(L/ℚ)), ∀ p ∈ M σ, ∀ Q : Ideal (𝓞 L), Q.IsPrime → (p : 𝓞 L) ∈ Q →
      Q.inertia Gal(L/ℚ) = ⊥ ∧ IsArithFrobAt ℤ σ Q)) ∧
    (∀ σ : Gal(L/ℚ), HasDensity (M σ) (1 / Nat.card Gal(L/ℚ))) ∧
    {p : ℕ | p.Prime ∧ ∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧ (∀ P ∈ T, P.IsPrime) ∧
      Ideal.span {(p : 𝓞 L)} = ∏ P ∈ T, P}.Infinite ∧
    ∀ d : ℤ, ¬ IsSquare d → HasDensity {p | IsSquare (d : ZMod p)} (1 / 2) := by
  refine ⟨?_, step2 (n := n) (E := E), ?_, squares⟩
  · rintro σ p ⟨hp, Q, _, hQ, unr, fro⟩ Q' _ hQ'
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨?_, (Element.frobeniusElement.{_, 0} Q hQ unr).2.1.2.2.2 (abelian (n := n) (E := E)) σ fro Q' hQ'⟩
    obtain ⟨τ, rfl⟩ := Element.transitive Q Q' hQ hQ'
    exact Element.inertia_smul Q unr τ
  · have pos : (0 : ℝ) < 1 / Nat.card Gal(L/ℚ) := by
      have : 0 < Nat.card Gal(L/ℚ) := Nat.card_pos
      positivity
    refine ((step2 (n := n) (E := E) (1 : Gal(L/ℚ))).infinite pos).mono ?_
    rintro p ⟨hp, -, Q, _, hQ, unr, fro⟩
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨hp, (Element.partD Q hQ unr fro).mpr rfl⟩

end Arche.Lessons.Frobenius.Density
