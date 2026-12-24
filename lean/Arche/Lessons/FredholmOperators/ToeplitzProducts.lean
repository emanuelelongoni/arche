import Arche.Lessons.FredholmOperators.Shared
import Arche.Lessons.FourierSeries.Fejer

noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Arche.Lessons.FredholmOperators.ToeplitzProducts
open FourierSeries.Bessel FourierSeries.Fejer

/-- `L²` of the circle `ℝ/ℤ` with total length `1`. -/
abbrev L2 := Lp ℂ 2 μ

/-- The basis of the powers `z ^ k = exp (2πikt)`. -/
abbrev b : HilbertBasis ℤ ℂ L2 := AddCircle.fourierBasis

/-- The space `H²`: the closure of the span of the `e_k` with `k ≥ 0`. -/
def Hardy : Submodule ℂ L2 := (Submodule.span ℂ (b '' {k | 0 ≤ k})).topologicalClosure

instance : CompleteSpace Hardy :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

lemma mulMem (f : F) (h : L2) : MemLp (fun x => f x * h x) 2 μ :=
  MemLp.of_le_mul (c := ‖f‖) (Lp.memLp h)
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

/-- The product `f h`. -/
def mult (f : F) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun h => (mulMem f h).toLp
      map_add' := fun g h => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add g h] with x hx
        change f x * (g + h : L2) x = f x * g x + f x * h x
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c h] with x hx
        change f x * (c • h : L2) x = c * (f x * h x)
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] } ‖f‖ fun h => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(mulMem f h).coeFn_toLp] with x hx
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

lemma mult_ae (f : F) (h : L2) : mult f h =ᵐ[μ] fun x => f x * h x := (mulMem f h).coeFn_toLp

lemma mult_norm (f : F) (h : L2) : ‖mult f h‖ ≤ ‖f‖ * ‖h‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _ |> (mult f).le_of_opNorm_le <| h

lemma mult_mul (f g : F) (h : L2) : mult (f * g) h = mult f (mult g h) := by
  refine Lp.ext ?_
  filter_upwards [mult_ae (f * g) h, mult_ae f (mult g h), mult_ae g h] with x h1 h2 h3
  rw [h1, h2, h3, mul_apply, mul_assoc]

lemma mult_lin (f g : F) (c : ℂ) (h : L2) : mult (f + c • g) h = mult f h + c • mult g h := by
  refine Lp.ext ?_
  filter_upwards [mult_ae (f + c • g) h, mult_ae f h, mult_ae g h,
    Lp.coeFn_add (mult f h) (c • mult g h), Lp.coeFn_smul c (mult g h)] with x h1 h2 h3 h4 h5
  simp only [h1, h4, Pi.add_apply, h5, Pi.smul_apply, h2, h3, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- The *Toeplitz operator* `h ↦ P (f h)` on `H²`. -/
def toeplitz (f : F) : Hardy →L[ℂ] Hardy :=
  Hardy.orthogonalProjectionOnto ∘L mult f ∘L Hardy.subtypeL

lemma toeplitz_coe (f : F) (h : Hardy) :
    (toeplitz f h : L2) = Hardy.starProjection (mult f h) := rfl

/-! ### Step 1 -/

theorem toeplitz_lin (f g : F) (c : ℂ) :
    toeplitz (f + c • g) = toeplitz f + c • toeplitz g := by
  refine ContinuousLinearMap.ext fun h => Subtype.ext ?_
  simp [toeplitz_coe, mult_lin]

theorem toeplitz_one : toeplitz 1 = 1 := by
  refine ContinuousLinearMap.ext fun h => Subtype.ext ?_
  have : mult 1 (h : L2) = h := by
    refine Lp.ext ?_
    filter_upwards [mult_ae 1 (h : L2)] with x hx
    simp [hx]
  rw [toeplitz_coe, this]
  exact Submodule.starProjection_eq_self_iff.mpr h.2

theorem toeplitz_norm (f : F) : ‖toeplitz f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  calc ‖toeplitz f h‖ = ‖Hardy.starProjection (mult f h)‖ := rfl
    _ ≤ ‖mult f h‖ := Hardy.norm_starProjection_apply_le _
    _ ≤ ‖f‖ * ‖h‖ := mult_norm f h

/-! ### Coordinates -/

lemma b_mem {k : ℤ} (hk : 0 ≤ k) : b k ∈ Hardy :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩)

lemma neg_coord {h : L2} (hh : h ∈ Hardy) {k : ℤ} (hk : k < 0) : ⟪b k, h⟫_ℂ = 0 := by
  have le : Hardy ≤ (ℂ ∙ b k)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (b.orthonormal.2 ?_)
    rintro rfl
    exact absurd hj (not_le.mpr hk)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (le hh)

lemma proj_coord (h : L2) {k : ℤ} (hk : 0 ≤ k) : ⟪b k, Hardy.starProjection h⟫_ℂ = ⟪b k, h⟫_ℂ := by
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (b_mem hk)]

lemma ext_coord {x y : L2} (h : ∀ k, ⟪b k, x⟫_ℂ = ⟪b k, y⟫_ℂ) : x = y := by
  refine b.repr.injective (lp.ext (funext fun k => ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- Multiplication by `z ^ n` moves the coordinates by `n`. -/
lemma shift_coord (n k : ℤ) (h : L2) : ⟪b k, mult (e n) h⟫_ℂ = ⟪b (k - n), h⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  simp only [AddCircle.coe_fourierBasis]
  filter_upwards [mult_ae (e n) h, AddCircle.coeFn_fourierLp 2 k,
    AddCircle.coeFn_fourierLp 2 (k - n)] with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [RCLike.inner_apply, ← AddCircle.fourier_neg]
  rw [show -(k - n) = -k + n by ring, AddCircle.fourier_add]
  ring

lemma power_coord (n : ℤ) (h : Hardy) {k : ℤ} (hk : 0 ≤ k) :
    ⟪b k, (toeplitz (e n) h : L2)⟫_ℂ = ⟪b (k - n), (h : L2)⟫_ℂ := by
  rw [toeplitz_coe, proj_coord _ hk, shift_coord]

lemma ext_hardy {x y : Hardy} (h : ∀ k : ℤ, 0 ≤ k → ⟪b k, (x : L2)⟫_ℂ = ⟪b k, (y : L2)⟫_ℂ) :
    x = y := by
  refine Subtype.ext (ext_coord fun k => ?_)
  rcases le_or_gt 0 k with hk | hk
  · exact h k hk
  · rw [neg_coord x.2 hk, neg_coord y.2 hk]

/-! ### Step 2 -/

/-- The difference `T_f T_g - T_{fg}`. -/
def diff (f g : F) : Hardy →L[ℂ] Hardy := toeplitz f * toeplitz g - toeplitz (f * g)

/-- `T_f T_g h - T_{fg} h = - P (f (gh - P (gh)))`. -/
lemma diff_apply (f g : F) (h : Hardy) : diff f g h =
    -Hardy.orthogonalProjectionOnto (mult f (mult g h - Hardy.starProjection (mult g h))) := by
  rw [map_sub, map_sub, neg_sub, ← mult_mul]
  rfl

/-- For `g = z ^ k` the part of `gh` outside `H²` is a combination of `e_{-1}, …, e_k`. -/
lemma outside (k : ℤ) (h : Hardy) :
    mult (e k) h - Hardy.starProjection (mult (e k) h) ∈
      Submodule.span ℂ (b '' (Finset.Ico k 0 : Set ℤ)) := by
  set r := mult (e k) (h : L2) - Hardy.starProjection (mult (e k) h)
  have hr (j : ℤ) (hj : j ∉ Finset.Ico k 0) : ⟪b j, r⟫_ℂ = 0 := by
    rw [inner_sub_right]
    rcases le_or_gt 0 j with h0 | h0
    · rw [proj_coord _ h0, sub_self]
    · rw [neg_coord (Hardy.starProjection_apply_mem _) h0, sub_zero, shift_coord]
      refine neg_coord h.2 ?_
      simp only [Finset.mem_Ico, not_and, not_lt] at hj
      by_contra hc
      exact absurd (hj (by omega)) (not_le.mpr h0)
  have e : r = ∑ j ∈ Finset.Ico k 0, ⟪b j, r⟫_ℂ • b j := by
    refine (b.hasSum_repr r).unique ?_
    simp only [b.repr_apply_apply]
    exact hasSum_sum_of_ne_finset_zero fun j hj => by rw [hr j hj, zero_smul]
  rw [e]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

theorem diff_power (f : F) (k : ℤ) : FiniteRank (diff f (e k)) := by
  let V := Submodule.span ℂ (b '' (Finset.Ico k 0 : Set ℤ))
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ ((Finset.Ico k 0).finite_toSet.image b)
  refine FiniteRank.of_le (V.map (Hardy.orthogonalProjectionOnto ∘L mult f).toLinearMap) fun h => ?_
  rw [diff_apply]
  exact Submodule.neg_mem _ ⟨_, outside k h, rfl⟩

/-! ### Step 3 -/

section Rules
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma rule_lin (A B B' C C' : H →L[ℂ] H) (c : ℂ) :
    A * (B + c • B') - (C + c • C') = (A * B - C) + c • (A * B' - C') := by
  rw [mul_add, mul_smul_comm, smul_sub]
  abel

lemma rule_norm (A B C : H →L[ℂ] H) : ‖A * B - C‖ ≤ ‖A‖ * ‖B‖ + ‖C‖ :=
  (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le A B)

lemma rule_sub (A B : H →L[ℂ] H) : A + (-1 : ℂ) • B = A - B := by
  rw [neg_one_smul, sub_eq_add_neg]

end Rules

lemma diff_lin (f g q : F) (c : ℂ) : diff f (g + c • q) = diff f g + c • diff f q := by
  unfold diff
  rw [mul_add, mul_smul_comm, toeplitz_lin, toeplitz_lin]
  exact rule_lin _ _ _ _ _ c

lemma diff_poly (f : F) (s : Finset ℤ) (c : ℤ → ℂ) : FiniteRank (diff f (poly s c)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine FiniteRank.of_le ⊥ fun x => ?_
    have h := DFunLike.congr_fun (diff_lin f 0 0 1) x
    rw [one_smul, one_smul, add_zero] at h
    exact left_eq_add.mp h
  | @insert i s hi ih =>
    rw [show poly (insert i s) c = poly s c + c i • e i by
      rw [add_comm]; exact Finset.sum_insert hi, diff_lin]
    refine ih.add ?_
    have := (diff_power f i).mul_left (c i • 1)
    exact (show (c i • 1) * diff f (e i) = c i • diff f (e i) from
      ContinuousLinearMap.ext fun x => rfl) ▸ this

lemma diff_norm (f g : F) : ‖diff f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  have h1 := mul_le_mul (toeplitz_norm f) (toeplitz_norm g)
    (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg f)
  have h2 := (toeplitz_norm (f * g)).trans (norm_mul_le f g)
  refine (rule_norm _ _ _).trans ?_
  linarith

theorem diff_compact (f g : F) : IsCompactOperator (diff f g) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N => diff f (sigma g N)) ?_
    (Eventually.of_forall fun N => (diff_poly f _ _).compact)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp (fejer g)).const_mul (2 * ‖f‖)
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) lim
  have e : diff f (sigma g N) - diff f g = diff f (sigma g N - g) := by
    have h := diff_lin f (sigma g N) g (-1)
    rw [show sigma g N + (-1 : ℂ) • g = sigma g N - g by
      ext x; simp [sub_eq_add_neg]] at h
    exact (rule_sub _ _).symm.trans h.symm
  rw [e]
  exact diff_norm f _

/-! ### Step 4 -/

/-- The coordinates with the numbers `0, …, m - 1`. -/
def first (m : ℕ) : Hardy →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun i => (innerSL ℂ (b (i : ℤ))).toLinearMap ∘ₗ Hardy.subtype

lemma first_apply (m : ℕ) (h : Hardy) (i : Fin m) : first m h i = ⟪b (i : ℤ), (h : L2)⟫_ℂ := rfl

/-- The combination of `e_0, …, e_{m-1}` with given coefficients. -/
def comb {m : ℕ} (c : Fin m → ℂ) : Hardy := ∑ i : Fin m, c i • ⟨b (i : ℤ), b_mem (by positivity)⟩

lemma comb_coord {m : ℕ} (c : Fin m → ℂ) (k : ℤ) :
    ⟪b k, (comb c : L2)⟫_ℂ = ∑ i : Fin m, if k = (i : ℤ) then c i else 0 := by
  simp only [comb, Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]

lemma first_comb {m : ℕ} (c : Fin m → ℂ) : first m (comb c) = c := by
  funext i
  rw [first_apply, comb_coord]
  simp [Fin.val_inj]

/-- For `n ≥ 0` the operator is injective, and its image is perpendicular to `e_0, …, e_{n-1}`. -/
theorem up (m : ℕ) : (toeplitz (e m)).ker = ⊥ ∧ (toeplitz (e m)).range = (first m).ker := by
  constructor
  · refine (Submodule.eq_bot_iff _).mpr fun h hh => ext_hardy fun k hk => ?_
    have := power_coord m h (k := k + m) (by positivity)
    rw [show toeplitz (e m) h = 0 from hh, add_sub_cancel_right] at this
    simpa using this.symm
  · ext h
    constructor
    · rintro ⟨x, rfl⟩
      refine funext fun i => ?_
      change ⟪b (i : ℤ), (toeplitz (e m) x : L2)⟫_ℂ = 0
      rw [power_coord _ _ (by positivity)]
      exact neg_coord x.2 (by have := i.2; omega)
    · intro hh
      refine ⟨toeplitz (e (-m)) h, ext_hardy fun k hk => ?_⟩
      change ⟪b k, (toeplitz (e m) (toeplitz (e (-m)) h) : L2)⟫_ℂ = _
      rw [power_coord _ _ hk]
      rcases le_or_gt (m : ℤ) k with hm | hm
      · rw [power_coord _ _ (by omega)]
        congr 2
        ring
      · rw [neg_coord (toeplitz (e (-m)) h).2 (by omega)]
        have := congrFun (show first m h = 0 from hh) ⟨k.toNat, by omega⟩
        rw [first_apply] at this
        simpa [Int.toNat_of_nonneg hk] using this.symm

/-- For `n < 0` the operator is surjective, and its kernel is the span of `e_0, …, e_{-n-1}`. -/
theorem down (m : ℕ) : (toeplitz (e (-m))).range = ⊤ ∧
    ∀ h, h ∈ (toeplitz (e (-m))).ker ↔ ∃ c : Fin m → ℂ, comb c = h := by
  constructor
  · refine Submodule.eq_top_iff'.mpr fun h => ⟨toeplitz (e m) h, ext_hardy fun k hk => ?_⟩
    change ⟪b k, (toeplitz (e (-m)) (toeplitz (e m) h) : L2)⟫_ℂ = _
    rw [power_coord _ _ hk, power_coord _ _ (by omega)]
    congr 2
    ring
  · intro h
    constructor
    · intro hh
      refine ⟨first m h, ext_hardy fun k hk => ?_⟩
      rw [comb_coord]
      rcases lt_or_ge k m with hm | hm
      · rw [Finset.sum_eq_single ⟨k.toNat, by omega⟩]
        · simp [first_apply, Int.toNat_of_nonneg hk]
        · intro i _ hi
          refine ite_eq_right fun hc => hi (Fin.ext ?_)
          simp [hc]
        · simp
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)]
        have := power_coord (-m) h (k := k - m) (by omega)
        rw [show toeplitz (e (-m)) h = 0 from hh] at this
        simpa using this
    · rintro ⟨c, rfl⟩
      refine ext_hardy fun k hk => ?_
      change ⟪b k, (toeplitz (e (-m)) (comb c) : L2)⟫_ℂ = ⟪b k, ((0 : Hardy) : L2)⟫_ℂ
      rw [power_coord _ _ hk, comb_coord]
      simpa using Finset.sum_eq_zero fun (i : Fin m) (_ : i ∈ Finset.univ) =>
        (ite_eq_right (by have := i.2; omega) : (if k - -(m : ℤ) = (i : ℤ) then c i else 0) = 0)

theorem power_index (n : ℤ) : Fredholm (toeplitz (e n)) ∧ index (toeplitz (e n)) = -n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨k, r⟩ := up m
    have sur : Function.Surjective (first m) := fun c => ⟨_, first_comb c⟩
    let E := (first m).quotKerEquivOfSurjective sur
    rw [← r] at E
    have fk : FiniteDimensional ℂ (toeplitz (e m)).ker := by rw [k]; infer_instance
    refine ⟨⟨fk, E.symm.finiteDimensional⟩, ?_⟩
    rw [index, E.finrank_eq, k]
    simp
  · obtain ⟨r, k⟩ := down m
    let G : (Fin m → ℂ) ≃ₗ[ℂ] (toeplitz (e (-m))).ker := LinearEquiv.symm <|
      LinearEquiv.ofBijective (first m ∘ₗ (toeplitz (e (-m))).ker.subtype) (by
        constructor
        · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
          obtain ⟨c, rfl⟩ := (k x).mp hx
          obtain ⟨d, rfl⟩ := (k y).mp hy
          change first m (comb c) = first m (comb d) at h
          rw [first_comb, first_comb] at h
          subst h
          rfl
        · exact fun c => ⟨⟨comb c, (k _).mpr ⟨c, rfl⟩⟩, first_comb c⟩)
    have fq : Subsingleton (Hardy ⧸ (toeplitz (e (-m))).range) :=
      Submodule.Quotient.subsingleton_iff.mpr r
    refine ⟨⟨G.finiteDimensional, inferInstance⟩, ?_⟩
    rw [index, ← G.finrank_eq,
      Module.finrank_zero_of_subsingleton (M := Hardy ⧸ (toeplitz (e (-m))).range)]
    simp

/-- ana.fredholm.toeplitz-products.proof, all parts. -/
theorem products :
    ((∀ (f g : F) (c : ℂ), toeplitz (f + c • g) = toeplitz f + c • toeplitz g) ∧
      toeplitz 1 = 1 ∧ ∀ f, ‖toeplitz f‖ ≤ ‖f‖) ∧
    (∀ f g : F, IsCompactOperator (toeplitz f * toeplitz g - toeplitz (f * g))) ∧
    (∀ n : ℤ, Fredholm (toeplitz (AddCircle.fourier n)) ∧
      index (toeplitz (AddCircle.fourier n)) = -n) :=
  ⟨⟨toeplitz_lin, toeplitz_one, toeplitz_norm⟩, diff_compact, power_index⟩

end Arche.Lessons.FredholmOperators.ToeplitzProducts

