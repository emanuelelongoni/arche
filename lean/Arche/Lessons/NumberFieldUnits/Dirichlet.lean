import Arche.Lessons.NumberFieldUnits.Minkowski
import Arche.Lessons.LatticePoints.Discrete

/-!
Dirichlet's unit theorem. An infinite place `w` of Mathlib is a real homomorphism or a pair of
conjugate other ones, `w x = |σ(x)|`, and `w.mult` is the number `e_i ∈ {1, 2}` of the prose.
-/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory

set_option linter.unusedSectionVars false

namespace Arche.Lessons.NumberFieldUnits.Dirichlet

open Integers Minkowski

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute value of the norm is the product of `|σ_i(α)|^{e_i}`. -/
lemma normPlaces (α : 𝓞 K) :
    ∏ w : InfinitePlace K, w (α : K)^w.mult = |((Algebra.norm ℤ α : ℤ) : ℝ)| := by
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]

/-! ### Step 1. Units and norms -/

/-- Step 1. `u` is a unit exactly if `N(u) = ±1`. -/
theorem unitIff (u : 𝓞 K) : IsUnit u ↔ Algebra.norm ℤ u = 1 ∨ Algebra.norm ℤ u = -1 := by
  constructor
  · intro h
    obtain ⟨v, e⟩ := h.exists_right_inv
    have := congrArg (Algebra.norm ℤ) e
    rw [map_mul, map_one] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one this
  · intro h
    obtain ⟨β, e⟩ := SharedA.normMultiple u
    rcases h with h | h
    · exact IsUnit.of_mul_eq_one β (by rw [e, h, map_one])
    · exact IsUnit.of_mul_eq_one (-β) (by rw [mul_neg, e, h]; simp)

lemma unitNorm (u : (𝓞 K)ˣ) : |((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ)| = 1 := by
  rcases (unitIff (u : 𝓞 K)).mp u.isUnit with h | h <;> rw [h] <;> simp

/-! ### Step 2. The logarithms -/

omit [NumberField K] in
lemma placePos (u : (𝓞 K)ˣ) (w : InfinitePlace K) : 0 < w ((u : 𝓞 K) : K) :=
  pos_iff.mpr (by simp)

variable {m : ℕ} (e : Fin m ≃ InfinitePlace K)

/-- `L(u) = (e_i ln |σ_i(u)|)_i`. -/
noncomputable def L : Additive (𝓞 K)ˣ →+ (Fin m → ℝ) where
  toFun u i := (e i).mult * Real.log (e i ((u.toMul : 𝓞 K) : K))
  map_zero' := by ext i; simp
  map_add' u v := by
    ext i
    simp only [toMul_add, Units.val_mul, map_mul, Pi.add_apply]
    rw [Real.log_mul (placePos _ _).ne' (placePos _ _).ne', mul_add]

lemma L_apply (u : (𝓞 K)ˣ) (i : Fin m) :
    L e (.ofMul u) i = (e i).mult * Real.log (e i ((u : 𝓞 K) : K)) := rfl

/-- `𝓞` is a lattice, so finitely many of its elements have bounded absolute values. -/
lemma finitelyBounded (B : ℝ) : {x : 𝓞 K | ∀ w : InfinitePlace K, w (x : K) ≤ B}.Finite := by
  classical
  obtain ⟨v, sp, -⟩ := idealCovolume (K := K) (I := ⊤) top_ne_bot
  have F := ZSpan.setFinite_inter (E := mixedSpace K) v
    (convexBodySum_isBounded K (∑ w : InfinitePlace K, w.mult*B))
  refine Set.Finite.of_finite_image (f := image K) (F.subset ?_)
    ((mixedEmbedding_injective K).comp RingOfIntegers.coe_injective).injOn
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(convexBodySum_mem K _).mpr (Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (hx w) (by positivity)), ?_⟩
  rw [sp]
  exact mem_lattice.mpr ⟨x, trivial, rfl⟩

/-- A bounded set of vectors `L(u)` comes from finitely many units. -/
lemma finitelyUnits (B : ℝ) : {u : (𝓞 K)ˣ | ∀ i, L e (.ofMul u) i ≤ B}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u : (𝓞 K)ˣ => (u : 𝓞 K))
    ((finitelyBounded (K := K) (Real.exp |B|)).subset ?_) Units.val_injective.injOn
  rintro _ ⟨u, hu, rfl⟩ w
  have h := hu (e.symm w)
  rw [L_apply, e.apply_symm_apply] at h
  rw [← Real.log_le_iff_le_exp (placePos u w)]
  have m1 : (1:ℝ) ≤ w.mult := by exact_mod_cast one_le_mult
  rcases le_or_gt (Real.log (w ((u : 𝓞 K) : K))) 0 with h0 | h0
  · exact h0.trans (abs_nonneg B)
  · have := le_abs_self B
    nlinarith

/-- The kernel of `L` is the group of roots of unity. -/
theorem kernel (u : (𝓞 K)ˣ) : L e (.ofMul u) = 0 ↔ ∃ k : ℕ, 0 < k ∧ u^k = 1 := by
  constructor
  · intro h
    have fin : {v : (𝓞 K)ˣ | L e (.ofMul v) = 0}.Finite :=
      (finitelyUnits e 0).subset fun v hv i => by rw [show L e (.ofMul v) = 0 from hv]; rfl
    -- two powers of `u` agree
    have ninj : ¬ Function.Injective fun k : ℕ => u^k := fun inj =>
      Set.infinite_range_of_injective inj (fin.subset (by
        rintro _ ⟨k, rfl⟩
        change L e (.ofMul (u^k)) = 0
        rw [ofMul_pow, map_nsmul, h, smul_zero]))
    exact isOfFinOrder_iff_pow_eq_one.mp
      (by by_contra H; exact ninj (injective_pow_iff_not_isOfFinOrder.mpr H))
  · rintro ⟨k, k0, h⟩
    have := congrArg (fun v => L e (.ofMul v)) h
    simp only [ofMul_pow, map_nsmul, ofMul_one, map_zero] at this
    exact (smul_eq_zero.mp this).resolve_left k0.ne'

/-- The roots of unity of `K`, as units of `𝓞`. -/
def μ (K : Type*) [Field K] [NumberField K] : Subgroup (𝓞 K)ˣ where
  carrier := {u | ∃ k : ℕ, 0 < k ∧ u^k = 1}
  one_mem' := ⟨1, one_pos, one_pow 1⟩
  mul_mem' := by
    rintro u v ⟨k, k0, hu⟩ ⟨l, l0, hv⟩
    refine ⟨k*l, Nat.mul_pos k0 l0, ?_⟩
    rw [mul_pow, pow_mul, hu, one_pow, one_mul, mul_comm k l, pow_mul, hv, one_pow]
  inv_mem' := by
    rintro u ⟨k, k0, hu⟩
    exact ⟨k, k0, by rw [inv_pow, hu, inv_one]⟩

/-- A root of unity of `K` is integral, so it belongs to `μ`. -/
lemma rootsOfUnity (ζ : K) : (∃ k : ℕ, 0 < k ∧ ζ^k = 1) ↔ ∃ u ∈ μ K, ((u : 𝓞 K) : K) = ζ := by
  constructor
  · rintro ⟨k, k0, h⟩
    have int : IsIntegral ℤ ζ := IsIntegral.of_pow k0 (by rw [h]; exact isIntegral_one)
    let z : 𝓞 K := ⟨ζ, int⟩
    have hz : z^k = 1 := RingOfIntegers.ext h
    let u := Units.ofPowEqOne z k hz k0.ne'
    exact ⟨u, ⟨k, k0, Units.ext (by simp [u])⟩, rfl⟩
  · rintro ⟨u, ⟨k, k0, h⟩, rfl⟩
    refine ⟨k, k0, ?_⟩
    have := congrArg (fun v : (𝓞 K)ˣ => ((v : 𝓞 K) : K)) h
    simpa using this

include e in
lemma μ_finite : Finite (μ K) := by
  have : (μ K : Set (𝓞 K)ˣ).Finite := (finitelyUnits e 0).subset fun u hu i => by
    rw [(kernel e u).mpr hu]; rfl
  exact this.to_subtype

include e in
/-- A finite subgroup of `K^×` is cyclic. -/
lemma μ_cyclic : IsCyclic (μ K) := by
  have := μ_finite e
  let f : μ K →* K := ((algebraMap (𝓞 K) K : 𝓞 K →* K).comp (Units.coeHom (𝓞 K))).comp (μ K).subtype
  exact isCyclic_of_injective_ringHom f
    ((RingOfIntegers.coe_injective.comp Units.val_injective).comp Subtype.val_injective)

/-- The image of `L` lies in the hyperplane `∑ x_i = 0`. -/
lemma sumZero (u : (𝓞 K)ˣ) : ∑ i, L e (.ofMul u) i = 0 := by
  simp_rw [L_apply]
  rw [e.sum_comp (fun w : InfinitePlace K => (w.mult:ℝ)*Real.log (w ((u : 𝓞 K) : K)))]
  have := congrArg Real.log ((normPlaces (u : 𝓞 K)).trans (unitNorm u))
  rw [Real.log_one, Real.log_prod fun w _ => (pow_pos (placePos u w) _).ne'] at this
  simpa only [Real.log_pow] using this

/-- The image of `L` as a group of vectors. -/
noncomputable def units : Submodule ℤ (Fin m → ℝ) := LinearMap.range (L e).toIntLinearMap

lemma mem_units {x : Fin m → ℝ} : x ∈ units e ↔ ∃ u : (𝓞 K)ˣ, L e (.ofMul u) = x := Iff.rfl

/-- The image of `L` consists of the integer combinations of linearly independent vectors. -/
theorem unitsLattice : ∃ s : ℕ, ∃ v : Fin s → Fin m → ℝ, LinearIndependent ℝ v ∧
    Submodule.span ℤ (Set.range v) = units e := by
  refine (LatticePoints.Discrete.cert (units e)).mp fun S hS => ?_
  obtain ⟨B, hB⟩ := hS.exists_norm_le
  refine ((finitelyUnits e B).image fun u => L e (.ofMul u)).subset ?_
  rintro _ ⟨hx, u, rfl⟩
  exact ⟨u.toMul, fun i => (le_abs_self _).trans ((norm_le_pi_norm _ i).trans (hB _ hx)), rfl⟩

/-! ### Step 3. Special units -/

/-- The constant `c = (2/π)^{r₂} √|d|`. -/
noncomputable def bound (K : Type*) [Field K] [NumberField K] : ℝ :=
  (2/Real.pi)^nrComplexPlaces K*√|(discr K : ℝ)|

lemma bound_pos : 0 < bound K := by
  have b := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  obtain ⟨e⟩ := numbering K
  have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discrNonzero b (e.trans (indexEquiv K))
  unfold bound; positivity

/-- The body `|y_i| ≤ c_i`. -/
noncomputable def box (c : InfinitePlace K → ℝ) : Set (mixedSpace K) :=
  (Set.univ.pi fun w => Metric.closedBall 0 (c w.1)) ×ˢ
    (Set.univ.pi fun w => Metric.closedBall 0 (c w.1))

open scoped Classical in
/-- The body has the volume `2^{r₁} π^{r₂} ∏ c_i^{e_i}`. -/
lemma boxVolume {c : InfinitePlace K → ℝ} (hc : ∀ w, 0 < c w) : volume (box c) =
    ENNReal.ofReal (2^nrRealPlaces K*Real.pi^nrComplexPlaces K*∏ w, c w^w.mult) := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, volume_pi, Measure.pi_pi,
    Measure.pi_pi]
  simp_rw [Real.volume_closedBall, Complex.volume_closedBall]
  have C {r : ℝ} (h : 0 < r) : ENNReal.ofReal r^2*NNReal.pi = ENNReal.ofReal (Real.pi*r^2) := by
    rw [mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp_rw [C (hc _)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun w _ => by have := hc w.1; positivity,
    ← ENNReal.ofReal_prod_of_nonneg fun w _ => by have := hc w.1; positivity,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ => by have := hc w.1; positivity),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    prod_eq_prod_mul_prod (fun w : InfinitePlace K => c w^w.mult)]
  simp_rw [mult_isReal, mult_isComplex, pow_one]
  congr 1
  rw [Finset.card_univ, Finset.card_univ]
  change 2^nrRealPlaces K*_*(Real.pi^nrComplexPlaces K*_) = _
  ring

/-- For positive bounds `c_i` with `∏ c_i^{e_i} = c` there is `α ≠ 0` with `|σ_i(α)| ≤ c_i`. -/
lemma inBox {c : InfinitePlace K → ℝ} (hc : ∀ w, 0 < c w) (hp : ∏ w, c w^w.mult = bound K) :
    ∃ α : 𝓞 K, α ≠ 0 ∧ ∀ w : InfinitePlace K, w (α : K) ≤ c w := by
  classical
  obtain ⟨α, -, α0, hα⟩ := latticePoint (K := K) (I := ⊤) top_ne_bot (C := box c)
    ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _))
    ((convex_pi fun _ _ => convex_closedBall _ _).prod
      (convex_pi fun _ _ => convex_closedBall _ _))
    (fun x hx => by
      simp only [box, Set.mem_prod, Set.mem_univ_pi, mem_closedBall_zero_iff, Prod.fst_neg,
        Prod.snd_neg, Pi.neg_apply, norm_neg] at hx ⊢
      exact hx)
    (by
      rw [boxVolume hc, hp, N_top, bound]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have s : (2:ℝ)^finrank ℚ K = 2^nrRealPlaces K*(2^nrComplexPlaces K*2^nrComplexPlaces K) := by
        rw [← signature K, pow_add, two_mul, pow_add]
      have q : Real.pi^nrComplexPlaces K*(2/Real.pi)^nrComplexPlaces K = 2^nrComplexPlaces K := by
        rw [← mul_pow]; congr 1; field_simp
      have u : (2⁻¹:ℝ)^nrComplexPlaces K*2^nrComplexPlaces K = 1 := by
        rw [← mul_pow]; norm_num
      rw [s, Nat.cast_one]
      linear_combination (√|(discr K : ℝ)| * 2^nrRealPlaces K*2^nrComplexPlaces K)*u
        - (√|(discr K : ℝ)| * 2^nrRealPlaces K)*q)
  refine ⟨α, α0, fun w => ?_⟩
  simp only [box, Set.mem_prod, Set.mem_univ_pi, mem_closedBall_zero_iff] at hα
  rcases w.isReal_or_isComplex with h | h
  · have := hα.1 ⟨w, h⟩
    rwa [mixedEmbedding_apply_isReal, norm_embedding_of_isReal h] at this
  · have := hα.2 ⟨w, h⟩
    rwa [mixedEmbedding_apply_isComplex, norm_embedding_eq] at this

/-- Prescribe the bounds `c_i` for `i ≠ k` and then choose `c_k`. -/
lemma prescribed (k : InfinitePlace K) {c : InfinitePlace K → ℝ} (hc : ∀ w, 0 < c w) :
    ∃ α : 𝓞 K, α ≠ 0 ∧ (∀ w ≠ k, w (α : K) ≤ c w) ∧ |((Algebra.norm ℤ α : ℤ) : ℝ)| ≤ bound K := by
  classical
  have P : 0 < ∏ w ∈ Finset.univ.erase k, c w^w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hc w) _
  let a := bound K/∏ w ∈ Finset.univ.erase k, c w^w.mult
  have a0 : 0 < a := div_pos bound_pos P
  let c' := Function.update c k (a^((k.mult:ℝ)⁻¹))
  have hc' : ∀ w, 0 < c' w := by
    intro w
    by_cases h : w = k
    · subst h; simpa [c'] using Real.rpow_pos_of_pos a0 _
    · simpa [c', h] using hc w
  have hp : ∏ w, c' w^w.mult = bound K := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have : ∏ w ∈ Finset.univ.erase k, c' w^w.mult = ∏ w ∈ Finset.univ.erase k, c w^w.mult :=
      Finset.prod_congr rfl fun w hw => by simp [c', Finset.ne_of_mem_erase hw]
    rw [this]
    simp only [c', Function.update_self]
    rw [Real.rpow_inv_natCast_pow a0.le mult_ne_zero]
    exact div_mul_cancel₀ _ P.ne'
  obtain ⟨α, α0, hα⟩ := inBox hc' hp
  refine ⟨α, α0, fun w hw => by simpa [c', hw] using hα w, ?_⟩
  rw [← normPlaces, ← hp]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg w _) (hα w) _

/-- Step 3. For each `k` there is a unit `u` with `|σ_i(u)| < 1` for all `i ≠ k`. -/
theorem specialUnit (k : InfinitePlace K) :
    ∃ u : (𝓞 K)ˣ, ∀ w ≠ k, w ((u : 𝓞 K) : K) < 1 := by
  -- the next element of the sequence
  have next (α : {α : 𝓞 K // α ≠ 0 ∧ |((Algebra.norm ℤ α : ℤ) : ℝ)| ≤ bound K}) :
      ∃ β : {α : 𝓞 K // α ≠ 0 ∧ |((Algebra.norm ℤ α : ℤ) : ℝ)| ≤ bound K},
        ∀ w ≠ k, w ((β : 𝓞 K) : K) < w ((α : 𝓞 K) : K) := by
    have pos (w : InfinitePlace K) : 0 < w ((α : 𝓞 K) : K) := pos_iff.mpr (by simpa using α.2.1)
    obtain ⟨β, β0, hβ, nβ⟩ := prescribed k (c := fun w => w ((α : 𝓞 K) : K)/2)
      fun w => half_pos (pos w)
    exact ⟨⟨β, β0, nβ⟩, fun w hw => (hβ w hw).trans_lt (half_lt_self (pos w))⟩
  choose g hg using next
  obtain ⟨α₁, h1, -, h2⟩ := prescribed k (c := fun _ => 1) fun _ => one_pos
  let α (j : ℕ) := g^[j] ⟨α₁, h1, h2⟩
  have dec (w : InfinitePlace K) (hw : w ≠ k) : StrictAnti fun j => w ((α j : 𝓞 K) : K) :=
    strictAnti_nat_of_succ_lt fun j => by
      simp only [α, Function.iterate_succ_apply']
      exact hg _ w hw
  -- two members generate the same ideal
  let S : Set (Ideal (𝓞 K)) := ⋃ m ∈ Finset.range (⌊bound K⌋₊+1), {I | I ≠ ⊥ ∧ N I = m}
  have fS : S.Finite := (Finset.finite_toSet _).biUnion fun m _ => finitelyMany m
  have inS (j : ℕ) : Ideal.span {(α j : 𝓞 K)} ∈ S := by
    have I := principalIndex (α j).2.1
    rw [← Algebra.coe_norm_int, Rat.cast_intCast] at I
    simp only [S, Set.mem_iUnion]
    exact ⟨N (Ideal.span {(α j : 𝓞 K)}), Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (by rw [I]; exact (α j).2.2))), by simpa using (α j).2.1, rfl⟩
  have ninj : ¬ Function.Injective fun j => Ideal.span {(α j : 𝓞 K)} := fun inj =>
    Set.infinite_range_of_injective inj (fS.subset (Set.range_subset_iff.mpr inS))
  obtain ⟨j, l, lt, E⟩ : ∃ j l, j < l ∧ Ideal.span {(α j : 𝓞 K)} = Ideal.span {(α l : 𝓞 K)} := by
    simp only [Function.Injective, not_forall] at ninj
    obtain ⟨j, l, E, ne⟩ := ninj
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨j, l, h, E⟩
    · exact ⟨l, j, h, E.symm⟩
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp E
  refine ⟨u, fun w hw => ?_⟩
  have H := dec w hw lt
  simp only [← hu, map_mul] at H
  have pos : 0 < w ((α j : 𝓞 K) : K) := pos_iff.mpr (by simpa using (α j).2.1)
  exact (mul_lt_iff_lt_one_right pos).mp H

/-! ### Step 4. The rank -/

/-- A square matrix with negative entries outside of the diagonal and positive sums of the rows is
invertible. -/
lemma invertible {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (neg : ∀ k i, i ≠ k → A k i < 0)
    (sum : ∀ k, 0 < ∑ i, A k i) : A.det ≠ 0 := by
  intro H
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr H
  -- the coordinate of largest absolute value, which may be assumed positive
  have main (x : Fin r → ℝ) (hx : A.mulVec x = 0) (k : Fin r) (hk : ∀ i, |x i| ≤ |x k|)
      (pos : 0 < x k) : False := by
    have h0 : ∑ i, A k i*x i = 0 := congrFun hx k
    have : ∑ i, A k i*x k ≤ ∑ i, A k i*x i := Finset.sum_le_sum fun i _ => by
      by_cases h : i = k
      · rw [h]
      · have : x i ≤ x k := (le_abs_self _).trans ((hk i).trans (abs_of_pos pos).le)
        exact mul_le_mul_of_nonpos_left this (neg k i h).le
    rw [← Finset.sum_mul, h0] at this
    exact absurd this (not_le.mpr (mul_pos (sum k) pos))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x0
  have : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => |x i|
  have xk : x k ≠ 0 := abs_pos.mp ((abs_pos.mpr hi).trans_le (hk i))
  rcases lt_or_gt_of_ne xk with h | h
  · exact main (-x) (by rw [Matrix.mulVec_neg, hx, neg_zero]) k (by simpa using hk) (by simpa using h)
  · exact main x hx k hk h

/-- The vectors `L(u_1), …, L(u_{m-1})` are linearly independent. -/
lemma independent {r : ℕ} (e : Fin (r+1) ≃ InfinitePlace K) :
    ∃ u : Fin r → (𝓞 K)ˣ, LinearIndependent ℝ fun k => L e (.ofMul (u k)) := by
  choose u hu using fun k : InfinitePlace K => specialUnit k
  refine ⟨fun k => u (e k.castSucc), ?_⟩
  have small (k : Fin r) (i : Fin (r+1)) (h : i ≠ k.castSucc) :
      L e (.ofMul (u (e k.castSucc))) i < 0 := by
    rw [L_apply]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast mult_pos)
      (Real.log_neg (placePos _ _) (hu _ _ (e.injective.ne h)))
  -- the matrix without the last column
  let A : Matrix (Fin r) (Fin r) ℝ := .of fun k i => L e (.ofMul (u (e k.castSucc))) i.castSucc
  have hA : A.det ≠ 0 := by
    refine invertible A (fun k i h => small k _ fun E => h (Fin.castSucc_injective r E)) fun k => ?_
    have S := sumZero e (u (e k.castSucc))
    rw [Fin.sum_univ_castSucc] at S
    have := small k (Fin.last r) (Fin.castSucc_lt_last k).ne'
    change 0 < ∑ i : Fin r, L e (.ofMul (u (e k.castSucc))) i.castSucc
    linarith
  have li := Matrix.linearIndependent_rows_of_det_ne_zero hA
  exact LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin r → Fin (r+1))) li

/-- Step 4, first half. The number of the vectors `v_i` is `m - 1`. -/
theorem rankEq {r s : ℕ} (e : Fin (r+1) ≃ InfinitePlace K) {v : Fin s → Fin (r+1) → ℝ}
    (li : LinearIndependent ℝ v) (sp : Submodule.span ℤ (Set.range v) = units e) : s = r := by
  have inU (i) : v i ∈ units e := by rw [← sp]; exact Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · -- the hyperplane has the dimension `m - 1`
    let S : (Fin (r+1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hS (x) : S x = ∑ i, x i := by simp [S]
    have le : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker S := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨u, hu⟩ := (mem_units e).mp (inU i)
      change S (v i) = 0
      rw [hS, ← hu, sumZero]
    have lt : Submodule.span ℝ (Set.range v) < ⊤ := by
      refine lt_of_le_of_lt le (lt_top_iff_ne_top.mpr fun h => ?_)
      have : S (Pi.single 0 1) = 0 := by
        change _ ∈ LinearMap.ker S; rw [h]; trivial
      rw [hS] at this
      simp at this
    have := Submodule.finrank_lt lt.ne
    rw [finrank_span_eq_card li, Fintype.card_fin, finrank_fintype_fun_eq_card,
      Fintype.card_fin] at this
    omega
  · obtain ⟨u, hu⟩ := independent e
    have le : Submodule.span ℝ (Set.range fun k => L e (.ofMul (u k))) ≤
        Submodule.span ℝ (Set.range v) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have : L e (.ofMul (u k)) ∈ Submodule.span ℤ (Set.range v) := by
        rw [sp]; exact (mem_units e).mpr ⟨_, rfl⟩
      exact Submodule.span_subset_span ℤ ℝ _ this
    have := Submodule.finrank_mono le
    rwa [finrank_span_eq_card hu, finrank_span_eq_card li, Fintype.card_fin,
      Fintype.card_fin] at this

lemma L_prod {r : ℕ} (ε : Fin r → (𝓞 K)ˣ) (k : Fin r → ℤ) :
    L e (.ofMul (∏ i, ε i^k i)) = ∑ i, k i • L e (.ofMul (ε i)) := by
  rw [ofMul_prod, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ofMul_zpow, map_zsmul]

/-- nt.units.dirichlet.proof. Units have the norm `±1`; the roots of unity of `K` form a finite cyclic
group `μ`; there are `r = r₁ + r₂ - 1` units such that every unit is `ζ ∏ ε_i^{k_i}` with exactly one
`ζ ∈ μ` and exactly one family of integers `k_i`. -/
theorem certificate (K : Type*) [Field K] [NumberField K] :
    (∀ u : 𝓞 K, IsUnit u ↔ Algebra.norm ℤ u = 1 ∨ Algebra.norm ℤ u = -1) ∧
    ∃ μ : Subgroup (𝓞 K)ˣ,
      (∀ ζ : K, (∃ k : ℕ, 0 < k ∧ ζ^k = 1) ↔ ∃ u ∈ μ, ((u : 𝓞 K) : K) = ζ) ∧
      Finite μ ∧ IsCyclic μ ∧
      ∃ ε : Fin (nrRealPlaces K + nrComplexPlaces K - 1) → (𝓞 K)ˣ,
        ∀ u : (𝓞 K)ˣ, ∃! p : μ × (Fin (nrRealPlaces K + nrComplexPlaces K - 1) → ℤ),
          u = p.1*∏ i, ε i^p.2 i := by
  classical
  have card : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
    card_eq_nrRealPlaces_add_nrComplexPlaces K
  have pos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  obtain ⟨r, hr⟩ : ∃ r, nrRealPlaces K + nrComplexPlaces K = r+1 :=
    ⟨nrRealPlaces K + nrComplexPlaces K - 1, by omega⟩
  let e : Fin (r+1) ≃ InfinitePlace K := (Fintype.equivFinOfCardEq (card.trans hr)).symm
  refine ⟨unitIff, μ K, rootsOfUnity, μ_finite e, μ_cyclic e, ?_⟩
  rw [hr, Nat.add_sub_cancel]
  obtain ⟨s, v, li, sp⟩ := unitsLattice e
  obtain rfl := rankEq e li sp
  have inU (i) : ∃ u : (𝓞 K)ˣ, L e (.ofMul u) = v i :=
    (mem_units e).mp (by rw [← sp]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose ε hε using inU
  refine ⟨ε, fun u => ?_⟩
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (show L e (.ofMul u) ∈ Submodule.span ℤ (Set.range v) by
      rw [sp]; exact (mem_units e).mpr ⟨u, rfl⟩)
  have ker : u*(∏ i, ε i^k i)⁻¹ ∈ μ K := by
    refine (kernel e _).mp ?_
    rw [ofMul_mul, map_add, ofMul_inv, map_neg, L_prod, ← hk]
    simp_rw [hε]
    exact add_neg_cancel _
  refine ⟨(⟨_, ker⟩, k), by simp, ?_⟩
  rintro ⟨⟨ζ, hζ⟩, l⟩ h
  have hl : l = k := by
    have E := congrArg (fun u => L e (.ofMul u)) h
    simp only [ofMul_mul, map_add, L_prod, (kernel e ζ).mpr hζ, zero_add, hε] at E
    rw [← hk] at E
    have liZ : LinearIndependent ℤ v := li.restrict_scalars (by
      intro a b h; simpa using h)
    have Z := Fintype.linearIndependent_iff.mp liZ (fun i => k i - l i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr E)
    exact funext fun i => (sub_eq_zero.mp (Z i)).symm
  subst hl
  refine Prod.ext (Subtype.ext ?_) rfl
  exact eq_mul_inv_of_mul_eq h.symm

end Arche.Lessons.NumberFieldUnits.Dirichlet
