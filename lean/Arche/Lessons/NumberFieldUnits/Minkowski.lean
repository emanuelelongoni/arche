import Arche.Lessons.NumberFieldUnits.BodyVolume
import Arche.Lessons.NumberFieldUnits.Integers

/-!
Minkowski's bound for ideal classes. The lattice of an ideal and `N(I) = |𝓞/I|` are those of
`Integers.lean`. Step 1, the volume of the body, is in `BodyVolume.lean`.
-/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped nonZeroDivisors

namespace Arche.Lessons.NumberFieldUnits.Minkowski

open Integers

variable {K : Type*} [Field K] [NumberField K]

/-- Minkowski's constant `(4/π)^{r₂} n!/nⁿ √|d|`. -/
noncomputable def M (K : Type*) [Field K] [NumberField K] : ℝ :=
  (4/Real.pi)^nrComplexPlaces K * ((finrank ℚ K).factorial/(finrank ℚ K)^(finrank ℚ K)) *
    √|(discr K : ℝ)|

/-! ### Step 1. The volume of the body -/

open scoped Classical in
/-- The body `C_t` of all `(x,z)` with `∑ |x_i| + 2 ∑ |z_j| ≤ t`. -/
def body (K : Type*) [Field K] [NumberField K] (t : ℝ) : Set (mixedSpace K) :=
  {w | ∑ i, |w.1 i| + 2*∑ j, ‖w.2 j‖ ≤ t}

lemma signature (K : Type*) [Field K] [NumberField K] :
    nrRealPlaces K + 2*nrComplexPlaces K = finrank ℚ K := card_add_two_mul_card_eq_rank K

open scoped Classical in
/-- Step 1. `vol(C_t) = 2^{r₁} (π/2)^{r₂} tⁿ/n!`. -/
theorem bodyVolume {t : ℝ} (ht : 0 ≤ t) : volume (body K t) =
    ENNReal.ofReal (2^nrRealPlaces K*(Real.pi/2)^nrComplexPlaces K*
      t^finrank ℚ K/(finrank ℚ K).factorial) := by
  rw [← signature K]
  exact BodyVolume.volumeBody ht

/-- The sum of the absolute values of all `n` conjugates. -/
lemma body_eq (K : Type*) [Field K] [NumberField K] (t : ℝ) : body K t = convexBodySum K t := by
  classical
  ext w
  change _ ↔ convexBodySumFun w ≤ t
  rw [convexBodySumFun_apply']
  rfl

/-! ### Step 2. Small elements -/

/-- On `C_t` the norm is at most `(t/n)ⁿ`, by the inequality of the means for the `n` numbers
`|x_i|`, `|z_j|`, `|z_j|`. -/
lemma normOnBody {t : ℝ} {α : K} (h : mixedEmbedding K α ∈ body K t) :
    |(Algebra.norm ℚ α : ℝ)| ≤ (t/finrank ℚ K)^finrank ℚ K := by
  rw [body_eq, convexBodySum_mem] at h
  have n0 : (0:ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have S : ∑ w : InfinitePlace K, (w.mult:ℝ)/finrank ℚ K = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_mult_eq, div_self n0.ne']
  have G := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun w : InfinitePlace K => (w.mult:ℝ)/finrank ℚ K) (fun w => w α)
    (fun w _ => by positivity) S (fun w _ => apply_nonneg w α)
  have A : ∑ w : InfinitePlace K, (w.mult:ℝ)/finrank ℚ K * w α ≤ t/finrank ℚ K := by
    rw [le_div_iff₀ n0, Finset.sum_mul]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) h
    field_simp; rfl
  have P : (∏ w : InfinitePlace K, (w α)^((w.mult:ℝ)/finrank ℚ K))^finrank ℚ K =
      |(Algebra.norm ℚ α : ℝ)| := by
    have N := prod_eq_abs_norm α
    rw [Rat.cast_abs] at N
    rw [← N, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w α), div_mul_cancel₀ _ n0.ne',
      Real.rpow_natCast]
  rw [← P]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun w _ => Real.rpow_nonneg (apply_nonneg w α) _)
    (G.trans A) _

open scoped Classical in
/-- A compact convex symmetric body whose volume is `2ⁿ` times the covolume of the image of `I`
contains the image of a nonzero element of `I`. -/
lemma latticePoint {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {C : Set (mixedSpace K)} (hc : IsCompact C)
    (hv : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C)
    (vol : ENNReal.ofReal (2⁻¹^nrComplexPlaces K*√|(discr K : ℝ)| * N I*2^finrank ℚ K) ≤ volume C) :
    ∃ α ∈ I, α ≠ 0 ∧ mixedEmbedding K (α : K) ∈ C := by
  obtain ⟨v, sp, cov⟩ := idealCovolume hI
  have fund := ZSpan.isAddFundamentalDomain' (E := mixedSpace K) v volume
  have : Countable (Submodule.span ℤ (Set.range v)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range v)))
  have : DiscreteTopology (Submodule.span ℤ (Set.range v)).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range v)))
  obtain ⟨x, x0, xC⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure fund hs hv hc
    (by
      refine le_trans (le_of_eq ?_) vol
      rw [mixedEmbedding.finrank, ENNReal.ofReal_mul (by positivity), ← cov,
        ofReal_measureReal (h := (ZSpan.fundamentalDomain_isBounded
          (E := mixedSpace K) v).measure_lt_top.ne),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat])
  have xL : (x : mixedSpace K) ∈ lattice I := by rw [← sp]; exact x.2
  obtain ⟨α, hα, e⟩ := mem_lattice.mp xL
  refine ⟨α, hα, ?_, e ▸ xC⟩
  rintro rfl
  exact x0 (Subtype.ext (by rw [← e]; simp))

/-- Step 2. Every ideal `I ≠ 0` contains `α ≠ 0` with `|N(α)| ≤ M N(I)`. -/
theorem smallElement {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℚ (α : K) : ℝ)| ≤ M K * N I := by
  set n := finrank ℚ K with hn
  have n0 : n ≠ 0 := finrank_pos.ne'
  set c : ℝ := n.factorial*(4/Real.pi)^nrComplexPlaces K*√|(discr K : ℝ)| * N I with hc
  have c0 : 0 ≤ c := by positivity
  -- choose `t` with `tⁿ = c`
  let t : ℝ := c^((n:ℝ)⁻¹)
  have t0 : 0 ≤ t := Real.rpow_nonneg c0 _
  have tn : t^n = c := Real.rpow_inv_natCast_pow c0 n0
  obtain ⟨α, hα, α0, hC⟩ := latticePoint hI (C := body K t)
    (by rw [body_eq]; exact convexBodySum_compact K t)
    (by rw [body_eq]; exact convexBodySum_convex K t)
    (fun x hx => by rw [body_eq] at hx ⊢; exact convexBodySum_neg_mem K t hx)
    (by
      rw [bodyVolume t0, ← hn, tn, hc]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have F : (n.factorial : ℝ) ≠ 0 := by positivity
      have s : (2:ℝ)^n = 2^nrRealPlaces K*(2^nrComplexPlaces K*2^nrComplexPlaces K) := by
        rw [hn, ← signature K, pow_add, two_mul, pow_add]
      have q : (Real.pi/2)^nrComplexPlaces K*(4/Real.pi)^nrComplexPlaces K =
          2^nrComplexPlaces K := by
        rw [← mul_pow]; congr 1; field_simp; norm_num
      have u : (2⁻¹:ℝ)^nrComplexPlaces K*2^nrComplexPlaces K = 1 := by
        rw [← mul_pow]; norm_num
      rw [s, show 2^nrRealPlaces K*(Real.pi/2)^nrComplexPlaces K*
          (n.factorial*(4/Real.pi)^nrComplexPlaces K*√|(discr K : ℝ)| * N I)/n.factorial =
          2^nrRealPlaces K*((Real.pi/2)^nrComplexPlaces K*(4/Real.pi)^nrComplexPlaces K)*
          √|(discr K : ℝ)| * N I by field_simp, q]
      linear_combination (√|(discr K : ℝ)| * N I*2^nrRealPlaces K*2^nrComplexPlaces K)*u)
  refine ⟨α, hα, α0, (normOnBody hC).trans (le_of_eq ?_)⟩
  rw [← hn, div_pow, tn, hc, M, ← hn]
  ring

/-! ### Step 3. Classes -/

/-- Step 3. Every class contains an ideal of norm at most `M`: take `I` in the inverse class, `α` in
`I` as in Step 2, and `J` with `(α) = IJ`. -/
theorem smallIdeal (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = c ∧ (N (J : Ideal (𝓞 K)) : ℝ) ≤ M K := by
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective c⁻¹
  have I0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  obtain ⟨α, hα, α0, bound⟩ := smallElement I0
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hα)
  have a0 : Ideal.span {α} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have J0 : J ≠ ⊥ := by rintro rfl; exact a0 (by rw [hJ, Ideal.mul_bot])
  let J' : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero J0⟩
  refine ⟨J', ?_, ?_⟩
  · have : ClassGroup.mk0 I * ClassGroup.mk0 J' = 1 := by
      rw [← map_mul, ClassGroup.mk0_eq_one_iff]
      exact ⟨⟨α, hJ.symm⟩⟩
    rw [hI, inv_mul_eq_one] at this
    exact this.symm
  · have P := principalIndex α0
    rw [hJ, N_mul I0 J0, Nat.cast_mul] at P
    rw [← P, mul_comm] at bound
    exact le_of_mul_le_mul_right bound (by exact_mod_cast N_pos I0)

/-- There are finitely many classes, since there are finitely many ideals of bounded norm. -/
theorem finiteClasses : Finite (ClassGroup (𝓞 K)) := by
  let S : Set (Ideal (𝓞 K)) := ⋃ m ∈ Finset.range (⌊M K⌋₊+1), {I | I ≠ ⊥ ∧ N I = m}
  have fS : S.Finite := (Finset.finite_toSet _).biUnion fun m _ => finitelyMany m
  have := fS.to_subtype
  have inS (c : ClassGroup (𝓞 K)) : ∃ J : S, ∃ h : (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 ⟨J, h⟩ = c := by
    obtain ⟨J, e, b⟩ := smallIdeal c
    refine ⟨⟨J, ?_⟩, J.2, e⟩
    simp only [S, Set.mem_iUnion]
    exact ⟨N (J : Ideal (𝓞 K)), Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor b)),
      nonZeroDivisors.coe_ne_zero J, rfl⟩
  choose f hf e using inS
  refine Finite.of_injective f fun c d h => ?_
  rw [← e c, ← e d]
  congr 2
  rw [h]

/-! ### Step 4. The discriminant -/

/-- `c_n = (π/4)^{n/2} nⁿ/n!`. -/
noncomputable def c (n : ℕ) : ℝ := √(Real.pi/4)^n*(n^n/n.factorial)

/-- `c_n > 1` for `n ≥ 2`. -/
lemma cLarge {n : ℕ} (h : 2 ≤ n) : 1 < c n := by
  have sq := Real.sq_sqrt (by positivity : 0 ≤ Real.pi/4)
  have s0 : 0 < √(Real.pi/4) := by positivity
  have s1 : 1 < 2*√(Real.pi/4) := by nlinarith [Real.pi_gt_three]
  induction n, h using Nat.le_induction with
  | base =>
    rw [c, sq]
    norm_num [Nat.factorial]
    linarith [Real.pi_gt_three]
  | succ n hn ih =>
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have B : 2 ≤ (1+1/(n:ℝ))^n := by
      have := one_add_mul_le_pow (by have : 0 ≤ 1/(n:ℝ) := by positivity
                                     linarith : (-2:ℝ) ≤ 1/n) n
      rw [mul_one_div_cancel n0.ne'] at this
      linarith
    have R : c (n+1) = c n*(√(Real.pi/4)*(1+1/(n:ℝ))^n) := by
      have F : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [c, c, Nat.factorial_succ, show 1+1/(n:ℝ) = (n+1)/n by field_simp, div_pow]
      push_cast
      rw [pow_succ, pow_succ ((n:ℝ)+1)]
      field_simp
    rw [R]
    have : 1 < √(Real.pi/4)*(1+1/(n:ℝ))^n := by nlinarith
    nlinarith

/-- Step 4. If `n > 1`, then `|d| > 1`. -/
theorem discriminantLarge (h : 1 < finrank ℚ K) : 1 < |discr K| := by
  obtain ⟨α, -, α0, bound⟩ := smallElement (K := K) (I := ⊤) top_ne_bot
  have L : 1 ≤ M K := by
    rw [N_top, Nat.cast_one, mul_one, ← principalIndex α0] at bound
    refine le_trans ?_ bound
    exact_mod_cast N_pos (by rwa [Ne, Ideal.span_singleton_eq_bot])
  set n := finrank ℚ K with hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set r := nrComplexPlaces K
  have rn : 2*r ≤ n := by have := signature K; omega
  have p1 : Real.pi/4 ≤ 1 := by linarith [Real.pi_lt_four]
  -- `√|d| ≥ (π/4)^{r₂} nⁿ/n! ≥ c_n`
  have A : (Real.pi/4)^r*(n^n/n.factorial) ≤ √|(discr K : ℝ)| := by
    have : (Real.pi/4)^r*((n:ℝ)^n/n.factorial)*M K = √|(discr K : ℝ)| := by
      have q : (Real.pi/4)^r*(4/Real.pi)^r = 1 := by
        rw [← mul_pow, show Real.pi/4*(4/Real.pi) = 1 by field_simp, one_pow]
      have F : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [M, ← hn, show (Real.pi/4)^r*((n:ℝ)^n/n.factorial)*
        ((4/Real.pi)^r*(n.factorial/n^n)*√|(discr K : ℝ)|) =
        ((Real.pi/4)^r*(4/Real.pi)^r)*√|(discr K : ℝ)| by field_simp, q, one_mul]
    rw [← this]
    exact le_mul_of_one_le_right (by positivity) L
  have B : c n ≤ (Real.pi/4)^r*(n^n/n.factorial) := by
    rw [c]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc √(Real.pi/4)^n ≤ √(Real.pi/4)^(2*r) :=
          pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr p1) rn
      _ = _ := by rw [pow_mul, Real.sq_sqrt (by positivity)]
  have C := (cLarge h).trans_le (B.trans A)
  have : (1:ℝ) < |(discr K : ℝ)| := by
    rwa [Real.lt_sqrt zero_le_one, one_pow] at C
  exact_mod_cast this

/-- nt.units.minkowski.proof. (a) small elements; (b) two ideals have the same image in the group
`ClassGroup (𝓞 K)` exactly if `αI = βJ` with `α, β ≠ 0`, every element is the class of an ideal,
the product is the class of the product, the group is finite, and every class contains an ideal of
norm at most `M`; (c) the discriminant. -/
theorem certificate (K : Type*) [Field K] [NumberField K] :
    let n := finrank ℚ K
    let M : ℝ := (4/Real.pi)^nrComplexPlaces K*(n.factorial/n^n)*√|(discr K : ℝ)|
    (∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℚ (α : K) : ℝ)| ≤ M*Nat.card (𝓞 K ⧸ I)) ∧
    ((∀ I J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = ClassGroup.mk0 J ↔
        ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧
          Ideal.span {α}*(I : Ideal (𝓞 K)) = Ideal.span {β}*(J : Ideal (𝓞 K))) ∧
      (∀ I J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 (I*J) = ClassGroup.mk0 I*ClassGroup.mk0 J) ∧
      Finite (ClassGroup (𝓞 K)) ∧
      ∀ c : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧
        (Nat.card (𝓞 K ⧸ (I : Ideal (𝓞 K))) : ℝ) ≤ M) ∧
    (1 < n → 1 < |discr K|) := by
  refine ⟨fun I => smallElement, ⟨fun I J => ?_, map_mul _, finiteClasses, smallIdeal⟩,
    discriminantLarge⟩
  rw [ClassGroup.mk0_eq_mk0_iff]
  simp only [exists_prop]

end Arche.Lessons.NumberFieldUnits.Minkowski
