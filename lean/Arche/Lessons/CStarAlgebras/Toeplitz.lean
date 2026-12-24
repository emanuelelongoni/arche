import Arche.Lessons.CStarAlgebras.ToeplitzOperators
import Arche.Lessons.HilbertSpaces.CompactOperators
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-! The Toeplitz algebra `C*(S)`, its compact operators and the symbol. -/

namespace Arche.Lessons.CStarAlgebras.Toeplitz

open Coburn IsometryPolynomials ToeplitzOperators StarAlgebra Filter Topology
open ContinuousLinearMap InnerProductSpace

noncomputable section

/-- The Toeplitz algebra `𝒯 = C*(S)`. -/
abbrev Algebra := Generated shift

/-- The compact operators `𝒦`. -/
abbrev compact : Submodule ℂ (Seq →L[ℂ] Seq) := compactOperator (RingHom.id ℂ) Seq Seq

/-- `z ↦ z`. -/
abbrev coordinate : C(Circle, ℂ) := power 1

theorem power_mul (i j : ℤ) : power i * power j = power (i + j) := by
  ext z
  change power i z * power j z = _
  rw [power_apply, power_apply, power_apply, zpow_add₀ z.coe_ne_zero]

theorem power_star (j : ℤ) : star (power j) = power (-j) := by
  ext z
  change (starRingEnd ℂ) (power j z) = _
  rw [power_apply, power_apply, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow,
    zpow_neg]

theorem mono_coordinate (k : ℕ × ℕ) : mono coordinate k = power ((k.1 : ℤ) - k.2) := by
  have p (i : ℤ) (n : ℕ) : power i ^ n = power (i * n) := by
    induction n with
    | zero => ext z; rw [pow_zero, Nat.cast_zero, mul_zero, power_apply]; simp
    | succ n ih => rw [pow_succ, ih, power_mul]; congr 1; push_cast; ring
  rw [mono, power_star, p, p, power_mul]
  congr 1; ring

/-! ### Step 2: the symbol -/

/-- Step 2. Coburn's theorem for the multiplication by `z` gives the symbol. -/
theorem exists_symbol : ∃ s : Algebra →⋆ₐ[ℂ] C(Circle, ℂ), s (gen shift) = coordinate := by
  let U := multiplyHom coordinate
  -- `U` is unitary
  have u : star coordinate * coordinate = 1 := by
    rw [power_star, power_mul]; ext z; rw [power_apply]; simp
  have hU : star U * U = 1 := by rw [← map_star, ← map_mul, u, map_one]
  have hU' (x : L2) : ‖U x‖ = ‖x‖ := by
    refine (norm_map_iff_adjoint_comp_self U).mpr ?_ x
    exact hU
  obtain ⟨Φ, hΦ, -⟩ := (coburn U hU').1
  -- `C*(U)` lies in the algebra of the multiplications, which is closed
  have closed : IsClosed (multiplyHom.range : Set (L2 →L[ℂ] L2)) := by
    have := (AddMonoidHomClass.isometry_of_norm multiplyHom multiplyHom_norm)
    exact this.isClosedEmbedding.isClosed_range
  have sub : Generated U ≤ multiplyHom.range := elemental.le_of_mem closed ⟨coordinate, rfl⟩
  let E := StarAlgEquiv.ofInjective multiplyHom multiplyHom_injective
  let Ψ : Algebra →⋆ₐ[ℂ] multiplyHom.range :=
    ((Generated U).subtype.comp Φ).codRestrict _ fun x => sub (Φ x).2
  refine ⟨E.symm.toStarAlgHom.comp Ψ, ?_⟩
  have h : Ψ (gen shift) = E coordinate := by
    refine Subtype.ext ?_
    change ((Φ (gen shift) : Generated U) : L2 →L[ℂ] L2) = U
    rw [hΦ]; rfl
  change E.symm (Ψ (gen shift)) = coordinate
  rw [h, E.symm_apply_apply]

theorem symbol_unique {s t : Algebra →⋆ₐ[ℂ] C(Circle, ℂ)} (hs : s (gen shift) = coordinate)
    (ht : t (gen shift) = coordinate) : s = t := by
  refine DFunLike.coe_injective ((polyIn_dense (Wold.star_mul shift_norm)).equalizer
    (hom_continuous s) (hom_continuous t) ?_)
  ext1 c
  exact (hom_poly_apply s hs c).trans (hom_poly_apply t ht c).symm

/-! ### Step 1: compact operators -/

/-- `u ↦ ⟨u, y⟩ x`. -/
abbrev rank (x y : Seq) : Seq →L[ℂ] Seq := rankOne ℂ x y

/-- Every sequence is `∑ xₖ eₖ`. -/
theorem expansion (x : Seq) : HasSum (fun k => x k • e k) x := by
  refine (lp.hasSum_single (p := 2) (by norm_num) x).congr_fun fun k => ?_
  rw [e, ← lp.single_smul]; simp

/-- `S^m (1 - S S*) S*^n` sends `e_n` to `e_m` and the other basis vectors to `0`. -/
theorem unit_eq (m n : ℕ) : shift ^ m * (1 - shift * star shift) * star shift ^ n =
    rank (e m) (e n) := by
  have h : shift ^ m * (1 - shift * star shift) * star shift ^ n =
      mono shift (m, n) - mono shift (m + 1, n + 1) := by
    simp only [mono, pow_succ, pow_succ' (star shift), mul_sub, sub_mul, mul_one, mul_assoc]
  rw [h]
  refine ext_basis fun k => ?_
  rw [rankOne_apply, inner_e, e_apply, sub_apply]
  rcases lt_trichotomy k n with h | rfl | h
  · rw [mono_shift_e_lt h, mono_shift_e_lt (by omega), ite_eq_right (by omega), sub_zero, zero_smul]
  · rw [mono_shift_e le_rfl, mono_shift_e_lt (by omega), ite_eq_left rfl, sub_zero, one_smul,
      Nat.sub_self, zero_add]
  · rw [mono_shift_e h.le, mono_shift_e (by omega), ite_eq_right (by omega), zero_smul,
      show k - (n + 1) + (m + 1) = k - n + m by omega, sub_self]

variable (s : Algebra →⋆ₐ[ℂ] C(Circle, ℂ))

/-- The operators in `𝒯` with symbol zero, as a subspace of all operators. -/
def null : Submodule ℂ (Seq →L[ℂ] Seq) where
  carrier := {T | ∃ h : T ∈ Algebra, s ⟨T, h⟩ = 0}
  zero_mem' := ⟨zero_mem _, map_zero s⟩
  add_mem' := by
    rintro A B ⟨a, a'⟩ ⟨b, b'⟩
    refine ⟨add_mem a b, (map_add s ⟨A, a⟩ ⟨B, b⟩).trans ?_⟩
    rw [a', b', add_zero]
  smul_mem' := by
    rintro c A ⟨a, a'⟩
    refine ⟨SMulMemClass.smul_mem c a, (map_smul s c ⟨A, a⟩).trans ?_⟩
    rw [a', smul_zero]

theorem null_closed : IsClosed (null s : Set (Seq →L[ℂ] Seq)) := by
  have h : (null s : Set (Seq →L[ℂ] Seq)) = Subtype.val '' {x : Algebra | s x = 0} := by
    ext T
    constructor
    · rintro ⟨h, h'⟩; exact ⟨⟨T, h⟩, h', rfl⟩
    · rintro ⟨x, h, rfl⟩; exact ⟨x.2, h⟩
  rw [h]
  exact (elemental.isClosed ℂ shift).isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_singleton.preimage (hom_continuous s))

variable {s}

theorem unit_null (hs : s (gen shift) = coordinate) (m n : ℕ) : rank (e m) (e n) ∈ null s := by
  let G := gen shift
  let x : Algebra := G ^ m * (1 - G * star G) * star G ^ n
  have hx : (x : Seq →L[ℂ] Seq) = rank (e m) (e n) := by rw [← unit_eq]; simp [x, G, gen]
  rw [← hx]
  refine ⟨x.2, ?_⟩
  change s x = 0
  have z : coordinate * star coordinate = 1 := by
    rw [power_star, power_mul]; ext z; rw [power_apply]; simp
  have hG : s G = coordinate := hs
  simp only [x, map_mul, map_sub, map_one, map_pow, map_star, hG, z, sub_self, mul_zero, zero_mul]

/-- Operators of the form `u ↦ ⟨u, y⟩ x` are limits of sums of these. -/
theorem rank_null (hs : s (gen shift) = coordinate) (x y : Seq) : rank x y ∈ null s := by
  have lim {f : ℕ → Seq →L[ℂ] Seq} {T} (h : HasSum f T) (hf : ∀ k, f k ∈ null s) : T ∈ null s :=
    (null_closed s).mem_of_tendsto h (Eventually.of_forall fun t => Submodule.sum_mem _ fun k _ => hf k)
  have first (n : ℕ) : rank x (e n) ∈ null s := by
    have h := (expansion x).mapL ((rankOne ℂ).flip (e n))
    refine lim h fun k => ?_
    rw [map_smul]
    exact (null s).smul_mem _ (unit_null hs k n)
  have h := (expansion y).mapL (rankOne ℂ x)
  refine lim h fun k => ?_
  rw [map_smulₛₗ]
  exact (null s).smul_mem _ (first k)

/-- A bounded operator with an image of finite dimension is a finite sum of such operators. -/
theorem finite_null (hs : s (gen shift) = coordinate) (F : Seq →L[ℂ] Seq)
    [FiniteDimensional ℂ (LinearMap.range F.toLinearMap)] : F ∈ null s := by
  let b := stdOrthonormalBasis ℂ (LinearMap.range F.toLinearMap)
  have h : F = ∑ i, rank (b i : Seq) (adjoint F (b i)) := by
    ext1 u
    have := congrArg Subtype.val (b.sum_repr ⟨F u, u, rfl⟩)
    rw [sum_apply]
    refine this.symm.trans ?_
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rankOne_apply, adjoint_inner_left, OrthonormalBasis.repr_apply_apply]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ => rank_null hs _ _

/-- Compact operators are limits of operators of finite rank (ana.hilbert.compact). -/
theorem compact_approx {T : Seq →L[ℂ] Seq} (hT : T ∈ compact) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Seq →L[ℂ] Seq, FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧ ‖T - F‖ ≤ ε := by
  refine (HilbertSpaces.CompactOperators.characterization T).mp (fun u C hu => ?_) ε hε
  have hT' : IsCompactOperator T := hT
  obtain ⟨z, -, d, hd, hz⟩ := (hT'.isCompact_closure_image_closedBall C).tendsto_subseq
    (x := fun n => T (u n)) fun n => subset_closure ⟨u n, by simpa using hu n, rfl⟩
  exact ⟨z, d, hd, hz⟩

/-- Step 1, with the first half of step 4: compact operators are in `𝒯` and have symbol zero. -/
theorem compact_null (hs : s (gen shift) = coordinate) : compact ≤ null s := by
  intro T hT
  refine (null_closed s).closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨F, hF, h⟩ := compact_approx hT (half_pos hε)
  exact ⟨F, finite_null hs F, by rw [dist_eq_norm]; linarith⟩

/-! ### Step 3 and 5: Toeplitz operators are in the algebra -/

/-- `∑ c_{mn} z^{m-n}`. -/
def trig (c : ℕ × ℕ →₀ ℂ) : C(Circle, ℂ) := ∑ k ∈ c.support, c k • power ((k.1 : ℤ) - k.2)

theorem symbol_poly (hs : s (gen shift) = coordinate) (c) : s (polyIn shift c) = trig c := by
  rw [hom_poly_apply s hs, poly_apply, trig]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (mono_coordinate k)

/-- `T_f ∈ 𝒯` with `s(T_f) = f`. -/
def Good (s : Algebra →⋆ₐ[ℂ] C(Circle, ℂ)) (f : C(Circle, ℂ)) : Prop :=
  ∃ h : toeplitz f ∈ Algebra, s ⟨toeplitz f, h⟩ = f

theorem good_of {f} (x : Algebra) (h : (x : Seq →L[ℂ] Seq) = toeplitz f) (h' : s x = f) :
    Good s f := ⟨h ▸ x.2, (congrArg s (Subtype.ext h.symm)).trans h'⟩

theorem good_power (hs : s (gen shift) = coordinate) (j : ℤ) : Good s (power j) := by
  have key (k : ℕ × ℕ) (hk : toeplitz (power ((k.1 : ℤ) - k.2)) = mono shift k) :
      Good s (power ((k.1 : ℤ) - k.2)) := by
    refine good_of (polyIn shift (Finsupp.single k 1)) ?_ ?_
    · exact ((poly_single _ _ _).trans (one_smul ℂ _)).trans hk.symm
    · rw [hom_poly_apply s hs, poly_single, one_smul, mono_coordinate]
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · simpa using key (n, 0) (by simpa [mono] using toeplitz_power_nat n)
  · simpa using key (0, n) (by simpa [mono] using toeplitz_power_neg n)

theorem good_add {f g} (hf : Good s f) (hg : Good s g) : Good s (f + g) := by
  obtain ⟨a, a'⟩ := hf
  obtain ⟨b, b'⟩ := hg
  exact good_of (⟨_, a⟩ + ⟨_, b⟩) (map_add toeplitzLinear f g).symm
    ((map_add s ⟨toeplitz f, a⟩ ⟨toeplitz g, b⟩).trans (by rw [a', b']))

theorem good_smul (c : ℂ) {f} (hf : Good s f) : Good s (c • f) := by
  obtain ⟨a, a'⟩ := hf
  let x : Algebra := ⟨toeplitz f, a⟩
  have h2 : s (c • x) = c • s x := map_smul s c x
  have h3 : toeplitz (c • f) = c • toeplitz f := map_smul toeplitzLinear c f
  have h1 : ((c • x : Algebra) : Seq →L[ℂ] Seq) = toeplitz (c • f) := h3.symm
  rw [show s x = f from a'] at h2
  exact good_of (c • x) h1 h2

theorem toeplitz_continuous : Continuous toeplitz :=
  AddMonoidHomClass.continuous_of_bound toeplitzLinear 1 fun f => by
    rw [one_mul]; exact toeplitz_norm_le f

theorem lift_isometry : Isometry lift :=
  Isometry.of_dist_eq fun f g => by
    refine le_antisymm ?_ ?_ <;> refine (ContinuousMap.dist_le dist_nonneg).mpr fun x => ?_
    · exact ContinuousMap.dist_apply_le_dist _
    · obtain ⟨y, rfl⟩ := AddCircle.homeomorphCircle'.surjective x
      exact ContinuousMap.dist_apply_le_dist (f := lift f) (g := lift g) y

/-- Trigonometric polynomials are dense (ana.fourier.fejer). -/
theorem powers_dense (f : C(Circle, ℂ)) : f ∈ closure (Submodule.span ℂ (Set.range power) : Set _) := by
  rw [lift_isometry.isUniformInducing.isInducing.closure_eq_preimage_closure_image]
  change lift f ∈ closure _
  have h : lift '' (Submodule.span ℂ (Set.range power) : Set _) =
      (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 2 * Real.pi))) : Set _) := by
    let L : C(Circle, ℂ) →ₗ[ℂ] C(Angles, ℂ) :=
      { toFun := lift, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have := Submodule.map_span L (Set.range power)
    rw [← Set.range_comp, show L ∘ power = AddCircle.fourier from funext lift_power] at this
    rw [← this]; rfl
  rw [h]
  have := AddCircle.span_fourier_closure_eq_top (T := 2 * Real.pi)
  change lift f ∈ (Submodule.span ℂ (Set.range AddCircle.fourier)).topologicalClosure
  rw [this]; trivial

/-- Step 5. `T_f ∈ 𝒯` and `s(T_f) = f` for every continuous `f`. -/
theorem good (hs : s (gen shift) = coordinate) (f : C(Circle, ℂ)) : Good s f := by
  have span : ∀ q ∈ Submodule.span ℂ (Set.range power), Good s q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact good_power hs j
    | zero =>
      have := good_smul (0 : ℂ) (good_power hs 0)
      rwa [zero_smul] at this
    | add _ _ _ _ a b => exact good_add a b
    | smul c _ _ a => exact good_smul c a
  -- the graph `{(T_f, f)}` lies in the closed set of the pairs `(T, s T)`
  have closed : IsClosed (Set.range fun x : Algebra => ((x : Seq →L[ℂ] Seq), s x)) := by
    have i : IsClosedEmbedding fun x : Algebra => ((x : Seq →L[ℂ] Seq), s x) := by
      have h : Isometry fun x : Algebra => ((x : Seq →L[ℂ] Seq), s x) := by
        refine Isometry.of_dist_eq fun x y => ?_
        rw [Prod.dist_eq]
        refine max_eq_left ?_
        change dist (s x) (s y) ≤ dist x y
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact hom_norm_le s _
      have : CompleteSpace Algebra := (elemental.isClosed ℂ shift).completeSpace_coe
      exact h.isClosedEmbedding
    exact i.isClosed_range
  have mem : (toeplitz f, f) ∈ Set.range fun x : Algebra => ((x : Seq →L[ℂ] Seq), s x) := by
    refine closed.closure_subset ?_
    refine map_mem_closure (f := fun f => (toeplitz f, f))
      (toeplitz_continuous.prodMk continuous_id) (powers_dense f) fun q hq => ?_
    obtain ⟨h, h'⟩ := span q hq
    exact ⟨⟨_, h⟩, Prod.ext rfl h'⟩
  obtain ⟨x, hx⟩ := mem
  exact good_of x (congrArg Prod.fst hx) (congrArg Prod.snd hx)

/-! ### Step 4: the kernel -/

/-- An operator that is zero at `e_k` for `k ≥ n` is compact. -/
theorem compact_of_tail {D : Seq →L[ℂ] Seq} {n : ℕ} (h : ∀ k, n ≤ k → D (e k) = 0) :
    D ∈ compact := by
  have r (x y : Seq) : rank x y ∈ compact := by
    exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ x)).comp_clm
      (innerSL ℂ y)
  have : D = ∑ k ∈ Finset.range n, rank (D (e k)) (e k) := by
    refine ext_basis fun j => ?_
    rw [sum_apply]
    simp_rw [rankOne_apply, inner_e, e_apply]
    by_cases hj : j < n
    · simp [hj]
    · rw [h j (by omega)]; simp [hj]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => r _ _

/-- Step 4. `p(S) - T_q` is compact for the symbol `q` of `p(S)`. -/
theorem poly_sub_compact (c) : poly shift c - toeplitz (trig c) ∈ compact := by
  have h : toeplitz (trig c) = ∑ k ∈ c.support, c k • toeplitz (power ((k.1 : ℤ) - k.2)) := by
    change toeplitzLinear (trig c) = _
    rw [trig, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul toeplitzLinear _ _
  rw [h, poly_apply, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ (compact_of_tail (n := k.2) fun j hj => ?_)
  rw [sub_apply, toeplitz_power_e hj]
  exact sub_self _

theorem compact_closed : IsClosed (compact : Set (Seq →L[ℂ] Seq)) :=
  isClosed_setOfPred_isCompactOperator

/-- Step 4. An element of `𝒯` with symbol zero is compact. -/
theorem null_compact (hs : s (gen shift) = coordinate) {T : Algebra} (hT : s T = 0) :
    (T : Seq →L[ℂ] Seq) ∈ compact := by
  refine compact_closed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨c, hc⟩ := (Metric.denseRange_iff.mp (polyIn_dense (Wold.star_mul shift_norm))) T (ε / 2)
    (half_pos hε)
  refine ⟨_, poly_sub_compact c, ?_⟩
  have h1 : ‖(T : Seq →L[ℂ] Seq) - poly shift c‖ < ε / 2 := by
    rw [dist_eq_norm] at hc; exact hc
  have h2 : ‖toeplitz (trig c)‖ < ε / 2 := by
    refine (toeplitz_norm_le _).trans_lt ?_
    have : trig c = s (polyIn shift c - T) := by rw [map_sub, hT, sub_zero, symbol_poly hs]
    rw [this]
    refine (hom_norm_le s _).trans_lt ?_
    rwa [← dist_eq_norm, dist_comm]
  rw [dist_eq_norm, show (T : Seq →L[ℂ] Seq) - (poly shift c - toeplitz (trig c)) =
    (T - poly shift c) + toeplitz (trig c) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- ana.cstar.toeplitz.proof. (a) `𝒦 ⊆ 𝒯`. (b) There is exactly one homomorphism `s` with
`s(S) = z`, it is onto and its kernel is `𝒦`. (c) `T_f` is the only bounded operator with the
matrix `f̂(l - k)`, it is in `𝒯`, `s(T_f) = f` and `‖T_f‖ = max |f|`. Every element of `𝒯` is `T_f`
plus a compact operator with exactly one `f`, and `T_f T_g - T_{fg}` is compact. -/
theorem toeplitzAlgebra :
    (∀ T : Seq →L[ℂ] Seq, IsCompactOperator T → T ∈ Generated shift) ∧
    (∃! s : Generated shift →⋆ₐ[ℂ] C(Circle, ℂ), ∀ z, s (gen shift) z = z) ∧
    ∀ s : Generated shift →⋆ₐ[ℂ] C(Circle, ℂ), (∀ z, s (gen shift) z = z) →
      Function.Surjective s ∧
      (∀ T : Generated shift, s T = 0 ↔ IsCompactOperator (T : Seq →L[ℂ] Seq)) ∧
      (∀ f : C(Circle, ℂ),
        (∀ k l, inner ℂ (e l) (toeplitz f (e k)) = coefficient f ((l : ℤ) - k)) ∧
        (∀ T : Seq →L[ℂ] Seq,
          (∀ k l, inner ℂ (e l) (T (e k)) = coefficient f ((l : ℤ) - k)) → T = toeplitz f) ∧
        (∃ h : toeplitz f ∈ Generated shift, s ⟨toeplitz f, h⟩ = f) ∧ ‖toeplitz f‖ = ‖f‖) ∧
      (∀ T : Generated shift, ∃! f : C(Circle, ℂ),
        IsCompactOperator ((T : Seq →L[ℂ] Seq) - toeplitz f)) ∧
      ∀ f g : C(Circle, ℂ), IsCompactOperator (toeplitz f * toeplitz g - toeplitz (f * g)) := by
  have co {s : Generated shift →⋆ₐ[ℂ] C(Circle, ℂ)} :
      (∀ z, s (gen shift) z = z) ↔ s (gen shift) = coordinate := by
    constructor
    · intro h; ext z; rw [h, power_apply, zpow_one]
    · intro h z; rw [h, power_apply, zpow_one]
  obtain ⟨s₀, h₀⟩ := exists_symbol
  refine ⟨fun T hT => (compact_null h₀ hT).1,
    ⟨s₀, co.mpr h₀, fun t ht => symbol_unique (co.mp ht) h₀⟩, fun s hs' => ?_⟩
  have hs := co.mp hs'
  have ker (T : Generated shift) : s T = 0 ↔ IsCompactOperator (T : Seq →L[ℂ] Seq) :=
    ⟨null_compact hs, fun h => (compact_null hs h).2⟩
  refine ⟨fun f => ⟨_, (good hs f).2⟩, ker, fun f => ⟨toeplitz_coefficient f, fun T hT =>
    ext_matrix fun k l => (hT k l).trans (toeplitz_coefficient f k l).symm, good hs f, ?_⟩,
    fun T => ⟨s T, ?_, fun f hf => ?_⟩, fun f g => ?_⟩
  · refine le_antisymm (toeplitz_norm_le f) ?_
    obtain ⟨h, h'⟩ := good hs f
    calc ‖f‖ = ‖s ⟨toeplitz f, h⟩‖ := by rw [h']
      _ ≤ ‖toeplitz f‖ := hom_norm_le s _
  · obtain ⟨h, h'⟩ := good hs (s T)
    let y : Generated shift := ⟨toeplitz (s T), h⟩
    have z : s (T - y) = 0 := (map_sub s T y).trans (sub_eq_zero.mpr h'.symm)
    exact null_compact hs z
  · obtain ⟨h, h'⟩ := good hs f
    let y : Generated shift := ⟨toeplitz f, h⟩
    have z : s (T - y) = 0 := (compact_null hs hf).2
    exact h'.symm.trans (sub_eq_zero.mp ((map_sub s T y).symm.trans z)).symm
  · obtain ⟨a, a'⟩ := good hs f
    obtain ⟨b, b'⟩ := good hs g
    obtain ⟨c, c'⟩ := good hs (f * g)
    let x : Generated shift := ⟨toeplitz f, a⟩
    let y : Generated shift := ⟨toeplitz g, b⟩
    let w : Generated shift := ⟨toeplitz (f * g), c⟩
    have m : s (x * y) = f * g := (map_mul s x y).trans (by rw [a', b'])
    have z : s (x * y - w) = 0 := (map_sub s (x * y) w).trans (sub_eq_zero.mpr (m.trans c'.symm))
    exact null_compact hs z

end

end Arche.Lessons.CStarAlgebras.Toeplitz
