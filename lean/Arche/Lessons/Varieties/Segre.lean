import Arche.Lessons.Varieties.SharedA

/-! The Segre embedding. The points of `ℙ^((m+1)(n+1)-1)` are nonzero matrices up to factors, so
the coordinates are indexed by the pairs `(i, j)`. -/

namespace Arche.Lessons.Varieties.Segre

open MvPolynomial LinearAlgebra.Projectivization
open Arche.Lessons.Varieties.Shared Arche.Lessons.Varieties.SharedA

variable {K σ τ : Type*} [Field K]

/-- The matrix `x_i y_j`. -/
def tens (x : σ → K) (y : τ → K) : σ × τ → K := fun p => x p.1 * y p.2

theorem tens_ne {x : σ → K} {y : τ → K} (hx : x ≠ 0) (hy : y ≠ 0) : tens x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

/-- The Segre map `([x],[y]) ↦ [x_i y_j]`. -/
noncomputable def segre (P : ℙ K (σ → K) × ℙ K (τ → K)) : ℙ K (σ × τ → K) :=
  Projectivization.mk K (tens P.1.rep P.2.rep) (tens_ne P.1.rep_ne_zero P.2.rep_ne_zero)

theorem segre_mk (x : σ → K) (hx : x ≠ 0) (y : τ → K) (hy : y ≠ 0) :
    segre (Projectivization.mk K x hx, Projectivization.mk K y hy) =
      Projectivization.mk K (tens x y) (tens_ne hx hy) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K y hy
  refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨(a : K) * b, funext fun p => ?_⟩
  simp only [tens, ← ha, ← hb, Units.smul_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- The equations `z_ij z_kl = z_il z_kj`. -/
def minors (K σ τ : Type*) [Field K] : Set (MvPolynomial (σ × τ) K) :=
  {f | ∃ i j k l, f = X (i, j) * X (k, l) - X (i, l) * X (k, j)}

theorem minors_forms : ∀ f ∈ minors K σ τ, ∃ d, f.IsHomogeneous d := by
  rintro _ ⟨i, j, k, l, rfl⟩
  exact ⟨1 + 1, ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
    ((isHomogeneous_X K _).mul (isHomogeneous_X K _))⟩

theorem mem_minors {R : ℙ K (σ × τ → K)} : R ∈ projZeros (minors K σ τ) ↔
    ∀ i j k l, R.rep (i, j) * R.rep (k, l) = R.rep (i, l) * R.rep (k, j) := by
  constructor
  · intro h i j k l
    simpa [ZeroAt, sub_eq_zero] using h _ ⟨i, j, k, l, rfl⟩
  · rintro h _ ⟨i, j, k, l, rfl⟩
    simp [ZeroAt, h i j k l]

/-! ### Step 1: the image -/

/-- The column space determines `[x]` and the row space determines `[y]`. -/
theorem segre_injective : Function.Injective (segre : ℙ K (σ → K) × ℙ K (τ → K) → _) := by
  rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have hc : ∀ i j, c * (P'.rep i * Q'.rep j) = P.rep i * Q.rep j := fun i j => congrFun hc (i, j)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 P.rep_ne_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.1 Q.rep_ne_zero
  simp only [Pi.zero_apply] at hi hj
  have hP : P = P' := by
    rw [← P.mk_rep, ← P'.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c * Q'.rep j / Q.rep j, funext fun k => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hj, ← hc]
    ring
  have hQ : Q = Q' := by
    rw [← Q.mk_rep, ← Q'.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c * P'.rep i / P.rep i, funext fun k => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi, mul_comm _ (P.rep i), ← hc]
    ring
  rw [hP, hQ]

/-- A nonzero matrix whose minors of size two are zero is a column times a row. -/
theorem range_segre : Set.range (segre : ℙ K (σ → K) × ℙ K (τ → K) → _) =
    projZeros (minors K σ τ) := by
  ext R
  constructor
  · rintro ⟨⟨P, Q⟩, rfl⟩ f hf
    obtain ⟨d, hd⟩ := minors_forms f hf
    rw [segre, zeroAt_mk hd]
    obtain ⟨i, j, k, l, rfl⟩ := hf
    simp only [map_sub, map_mul, eval_X, tens]
    ring
  · intro hR
    have hz := mem_minors.1 hR
    obtain ⟨⟨k, l⟩, hkl⟩ := Function.ne_iff.1 R.rep_ne_zero
    simp only [Pi.zero_apply] at hkl
    have hx : (fun i => R.rep (i, l)) ≠ 0 := Function.ne_iff.2 ⟨k, hkl⟩
    have hy : (fun j => R.rep (k, j) / R.rep (k, l)) ≠ 0 :=
      Function.ne_iff.2 ⟨l, by simp [hkl]⟩
    refine ⟨(Projectivization.mk K _ hx, Projectivization.mk K _ hy), ?_⟩
    rw [segre_mk]
    conv_rhs => rw [← R.mk_rep]
    congr 1
    funext ⟨i, j⟩
    simp only [tens]
    rw [mul_div_assoc', ← hz i j k l, mul_div_cancel_right₀ _ hkl]

/-! ### Step 2: closed sets -/

/-- The polynomial `F(x_i y_j)`. -/
noncomputable def pullPoly (F : MvPolynomial (σ × τ) K) : MvPolynomial (σ ⊕ τ) K :=
  aeval (fun p : σ × τ => X (Sum.inl p.1) * X (Sum.inr p.2)) F

theorem eval_pullPoly (F : MvPolynomial (σ × τ) K) (x : σ → K) (y : τ → K) :
    eval (Sum.elim x y) (pullPoly F) = eval (tens x y) F := by
  rw [pullPoly, ← aeval_eq_eval, ← aeval_eq_eval]
  refine (congrArg (fun h : MvPolynomial (σ × τ) K →ₐ[K] K => h F) (comp_aeval
    (fun p : σ × τ => (X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (σ ⊕ τ) K))
    (aeval (Sum.elim x y)))).trans ?_
  simp only [map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem pullPoly_form {F : MvPolynomial (σ × τ) K} {d : ℕ} (hF : F.IsHomogeneous d) :
    FormX d (pullPoly F) ∧ FormY d (pullPoly F) := by
  have key : ∀ w : σ ⊕ τ → ℕ, (∀ i j, w (Sum.inl i) + w (Sum.inr j) = 1) →
      (pullPoly F).IsWeightedHomogeneous w d := by
    intro w hw
    rw [pullPoly, aeval_def, eval₂_eq]
    refine IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    rw [hF.degree_eq_sum_deg_support he]
    have h1 := IsWeightedHomogeneous.prod e.support
      (fun p : σ × τ => ((X (Sum.inl p.1) * X (Sum.inr p.2) : MvPolynomial (σ ⊕ τ) K)) ^ e p)
      (fun p => e p) (w := w) fun p _ => by
        have := ((isWeightedHomogeneous_X K w (Sum.inl p.1)).mul
          (isWeightedHomogeneous_X K w (Sum.inr p.2))).pow (e p)
        rwa [hw, smul_eq_mul, mul_one] at this
    exact h1.C_mul _
  exact ⟨key _ fun i j => by simp, key _ fun i j => by simp⟩

/-- Every monomial of degree `a` in `x` and in `y` is a product of `a` factors `x_i y_j`. -/
theorem monomial_factors [Fintype σ] [Fintype τ] (a : ℕ) : ∀ e : σ ⊕ τ →₀ ℕ,
    ∑ i, e (Sum.inl i) = a → ∑ j, e (Sum.inr j) = a →
    ∃ F : MvPolynomial (σ × τ) K, F.IsHomogeneous a ∧ pullPoly F = monomial e 1 := by
  classical
  induction a with
  | zero =>
    intro e hx hy
    refine ⟨1, isHomogeneous_one _ _, ?_⟩
    have : e = 0 := by
      ext (i | j)
      · exact Finset.sum_eq_zero_iff.1 hx i (Finset.mem_univ i)
      · exact Finset.sum_eq_zero_iff.1 hy j (Finset.mem_univ j)
    rw [this, pullPoly, map_one]; rfl
  | succ a ih =>
    intro e hx hy
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.trans_ne a.succ_ne_zero)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.trans_ne a.succ_ne_zero)
    set u : σ ⊕ τ →₀ ℕ := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 with hu
    have hle : u ≤ e := by
      rintro (k | k)
      · by_cases h : i = k
        · subst h; simpa [hu] using Nat.one_le_iff_ne_zero.2 hi
        · simp [hu, h]
      · by_cases h : j = k
        · subst h; simpa [hu] using Nat.one_le_iff_ne_zero.2 hj
        · simp [hu, h]
    obtain ⟨e', rfl⟩ := exists_add_of_le hle
    obtain ⟨F, hF, hFe⟩ := ih e'
      (by simpa [hu, Finset.sum_add_distrib, Finsupp.single_apply, add_comm 1] using hx)
      (by simpa [hu, Finset.sum_add_distrib, Finsupp.single_apply, add_comm 1] using hy)
    refine ⟨F * X (i, j), hF.mul (isHomogeneous_X K _), ?_⟩
    have h1 : pullPoly (F * X (i, j)) = pullPoly F * (X (Sum.inl i) * X (Sum.inr j)) := by
      rw [pullPoly, map_mul, aeval_X]; rfl
    rw [h1, hFe, X, X, monomial_mul_monomial, monomial_mul_monomial, add_comm e', mul_one, mul_one]

/-- So `f(x, y) = F(x_i y_j)` with a form `F` if `f` has the same degree in `x` and in `y`. -/
theorem exists_form [Finite σ] [Finite τ] {a : ℕ} {f : MvPolynomial (σ ⊕ τ) K}
    (hx : FormX a f) (hy : FormY a f) :
    ∃ F : MvPolynomial (σ × τ) K, F.IsHomogeneous a ∧ pullPoly F = f := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite τ
  have h : ∀ e : f.support, ∃ F : MvPolynomial (σ × τ) K, F.IsHomogeneous a ∧
      pullPoly F = monomial e.1 1 := fun e =>
    monomial_factors a e.1 (formX_degree hx e.2) (formY_degree hy e.2)
  choose F hF hFe using h
  refine ⟨∑ e, C (f.coeff e.1) * F e, IsHomogeneous.sum _ _ _ fun e _ => (hF e).C_mul _, ?_⟩
  conv_rhs => rw [f.as_sum, ← Finset.sum_coe_sort]
  rw [pullPoly, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, show aeval _ (F e) = _ from hFe e, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
    C_mul_monomial, mul_one]

/-- If a form in `x` of degree `a` and in `y` of degree `b` is multiplied by powers of the
variables, the degrees become equal and the zeros stay the same. -/
theorem forms_separate [Finite σ] [Finite τ] {a b : ℕ} {f : MvPolynomial (σ ⊕ τ) K}
    (hx : FormX a f) (hy : FormY b f) {P : ℙ K (σ → K)} {Q : ℙ K (τ → K)}
    (h0 : eval (Sum.elim P.rep Q.rep) f ≠ 0) :
    ∃ (d : ℕ) (F : MvPolynomial (σ × τ) K), F.IsHomogeneous d ∧
      (∀ x y, eval (Sum.elim x y) f = 0 → eval (tens x y) F = 0) ∧
      eval (tens P.rep Q.rep) F ≠ 0 := by
  rcases le_total a b with hab | hab
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 P.rep_ne_zero
    obtain ⟨F, hF, hFe⟩ := exists_form (a := b) (f := X (Sum.inl i) ^ (b - a) * f)
      (by simpa [FormX, hab] using ((isWeightedHomogeneous_X K _ (Sum.inl i)).pow (b - a)).mul hx)
      (by simpa [FormY] using ((isWeightedHomogeneous_X K _ (Sum.inl i)).pow (b - a)).mul hy)
    refine ⟨b, F, hF, fun x y h => ?_, ?_⟩
    · rw [← eval_pullPoly, hFe, map_mul, h, mul_zero]
    · rw [← eval_pullPoly, hFe, map_mul, map_pow, eval_X]
      exact mul_ne_zero (pow_ne_zero _ hi) h0
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 Q.rep_ne_zero
    obtain ⟨F, hF, hFe⟩ := exists_form (a := a) (f := X (Sum.inr j) ^ (a - b) * f)
      (by simpa [FormX] using ((isWeightedHomogeneous_X K _ (Sum.inr j)).pow (a - b)).mul hx)
      (by simpa [FormY, hab] using ((isWeightedHomogeneous_X K _ (Sum.inr j)).pow (a - b)).mul hy)
    refine ⟨a, F, hF, fun x y h => ?_, ?_⟩
    · rw [← eval_pullPoly, hFe, map_mul, h, mul_zero]
    · rw [← eval_pullPoly, hFe, map_mul, map_pow, eval_X]
      exact mul_ne_zero (pow_ne_zero _ hj) h0

theorem closed_iff [Finite σ] [Finite τ] (Z : Set (ℙ K (σ → K) × ℙ K (τ → K))) :
    BiClosed Z ↔ ProjClosed (segre '' Z) := by
  constructor
  · rintro ⟨J, hJ, rfl⟩
    set Z := {P : ℙ K (σ → K) × ℙ K (τ → K) | ∀ f ∈ J, eval (Sum.elim P.1.rep P.2.rep) f = 0}
    refine ⟨{F | (∃ d, F.IsHomogeneous d) ∧ ∀ P ∈ Z, eval (tens P.1.rep P.2.rep) F = 0} ∪
      minors K σ τ, fun F hF => hF.elim And.left (minors_forms F), Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨P, hP, rfl⟩ F (⟨⟨d, hd⟩, hF⟩ | hF)
      · exact (zeroAt_mk hd _ _).2 (hF P hP)
      · exact range_segre.subset ⟨P, rfl⟩ F hF
    · intro R hR
      obtain ⟨P, rfl⟩ := range_segre.superset fun F hF => hR F (Or.inr hF)
      refine ⟨P, fun f hf => ?_, rfl⟩
      by_contra h0
      obtain ⟨a, b, hx, hy⟩ := hJ f hf
      obtain ⟨d, F, hF, hF0, hF1⟩ := forms_separate hx hy h0
      exact hF1 ((zeroAt_mk hF _ _).1 (hR F (Or.inl ⟨⟨d, hF⟩, fun Q hQ => hF0 _ _ (hQ f hf)⟩)))
  · rintro ⟨J, hJ, hZ⟩
    refine ⟨pullPoly '' J, ?_, ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      obtain ⟨d, hd⟩ := hJ F hF
      exact ⟨d, d, pullPoly_form hd⟩
    · ext P
      rw [← segre_injective.mem_set_image, hZ]
      constructor
      · rintro h _ ⟨F, hF, rfl⟩
        obtain ⟨d, hd⟩ := hJ F hF
        rw [eval_pullPoly]
        exact (zeroAt_mk hd _ _).1 (h F hF)
      · intro h F hF
        obtain ⟨d, hd⟩ := hJ F hF
        refine (zeroAt_mk hd _ _).2 ?_
        rw [← eval_pullPoly]
        exact h _ ⟨F, hF, rfl⟩

/-! ### The two families of lines -/

/-- A line in projective space: the points in a subspace of dimension two. -/
def IsLine (L : Set (ℙ K (σ → K))) : Prop :=
  ∃ W : Submodule K (σ → K), Module.finrank K W = 2 ∧ L = {R | R.rep ∈ W}

/-- The image of an injective linear map from `K^2` is a line. -/
theorem isLine_of_map (g : (Fin 2 → K) →ₗ[K] (σ → K)) (hg : Function.Injective g) :
    IsLine {R : ℙ K (σ → K) | ∃ v hv, R = Projectivization.mk K (g v) hv} := by
  refine ⟨LinearMap.range g, by rw [LinearMap.finrank_range_of_inj hg]; simp, ?_⟩
  ext R
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (g v) hv
    rw [Set.mem_ofPred_eq, ← ha]
    exact Submodule.smul_mem _ _ ⟨v, rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, hv ▸ R.rep_ne_zero, by simp [hv]⟩

theorem line_left (P : ℙ K (Fin 2 → K)) :
    IsLine (segre '' ({P} ×ˢ (Set.univ : Set (ℙ K (Fin 2 → K))))) := by
  let g : (Fin 2 → K) →ₗ[K] (Fin 2 × Fin 2 → K) :=
    { toFun := fun y => tens P.rep y
      map_add' := fun y z => funext fun p => mul_add _ _ _
      map_smul' := fun c y => funext fun p => mul_left_comm _ _ _ }
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy => by
    by_contra h
    exact tens_ne P.rep_ne_zero h hy
  convert isLine_of_map g hg using 1
  ext R
  constructor
  · rintro ⟨⟨P', Q⟩, ⟨rfl, -⟩, rfl⟩
    exact ⟨Q.rep, _, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
    refine ⟨(P, Projectivization.mk K y hy0), ⟨rfl, trivial⟩, ?_⟩
    conv_lhs => rw [← P.mk_rep]
    exact segre_mk _ P.rep_ne_zero _ _

theorem line_right (Q : ℙ K (Fin 2 → K)) :
    IsLine (segre '' ((Set.univ : Set (ℙ K (Fin 2 → K))) ×ˢ {Q})) := by
  let g : (Fin 2 → K) →ₗ[K] (Fin 2 × Fin 2 → K) :=
    { toFun := fun x => tens x Q.rep
      map_add' := fun y z => funext fun p => add_mul _ _ _
      map_smul' := fun c y => funext fun p => mul_assoc _ _ _ }
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun x hx => by
    by_contra h
    exact tens_ne h Q.rep_ne_zero hx
  convert isLine_of_map g hg using 1
  ext R
  constructor
  · rintro ⟨⟨P, Q'⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨P.rep, _, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
    refine ⟨(Projectivization.mk K x hx0, Q), ⟨trivial, rfl⟩, ?_⟩
    conv_lhs => rw [← Q.mk_rep]
    exact segre_mk _ _ _ Q.rep_ne_zero

/-- For `m = n = 1` the equations are the one equation `z_00 z_11 = z_01 z_10`. -/
theorem quadric : projZeros (minors K (Fin 2) (Fin 2)) =
    {R | R.rep (0, 0) * R.rep (1, 1) = R.rep (0, 1) * R.rep (1, 0)} := by
  ext R
  rw [mem_minors]
  refine ⟨fun h => h 0 0 1 1, fun h i j k l => ?_⟩
  have h : R.rep (0, 0) * R.rep (1, 1) = R.rep (0, 1) * R.rep (1, 0) := h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> first | ring | linear_combination h |
      linear_combination -h

/-- `geo.varieties.segre.proof`. The map `segre` sends `([x],[y])` to `[x_i y_j]`, it is injective,
its image is the closed set given by the equations `z_ij z_kl = z_il z_kj`, and `Z` is closed
exactly if `segre '' Z` is. For `m = n = 1` the image is a quadric in `ℙ^3` with two families of
lines. -/
theorem segre_embedding (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ m n : ℕ,
      (∀ (x : Fin (m + 1) → K) (hx : x ≠ 0) (y : Fin (n + 1) → K) (hy : y ≠ 0),
        ∃ h : (fun p : Fin (m + 1) × Fin (n + 1) => x p.1 * y p.2) ≠ 0,
          segre (Projectivization.mk K x hx, Projectivization.mk K y hy) =
            Projectivization.mk K _ h) ∧
      Function.Injective
        (segre : ℙ K (Fin (m + 1) → K) × ℙ K (Fin (n + 1) → K) → _) ∧
      Set.range (segre : ℙ K (Fin (m + 1) → K) × ℙ K (Fin (n + 1) → K) → _) =
        {R | ∀ i j k l, R.rep (i, j) * R.rep (k, l) = R.rep (i, l) * R.rep (k, j)} ∧
      ProjClosed (Set.range (segre : ℙ K (Fin (m + 1) → K) × ℙ K (Fin (n + 1) → K) → _)) ∧
      ∀ Z : Set (ℙ K (Fin (m + 1) → K) × ℙ K (Fin (n + 1) → K)),
        BiClosed Z ↔ ProjClosed (segre '' Z)) ∧
    Set.range (segre : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) → _) =
      {R | R.rep (0, 0) * R.rep (1, 1) = R.rep (0, 1) * R.rep (1, 0)} ∧
    (∀ P : ℙ K (Fin 2 → K), IsLine (segre '' ({P} ×ˢ (Set.univ : Set (ℙ K (Fin 2 → K)))))) ∧
    ∀ Q : ℙ K (Fin 2 → K), IsLine (segre '' ((Set.univ : Set (ℙ K (Fin 2 → K))) ×ˢ {Q})) := by
  refine ⟨fun m n => ⟨fun x hx y hy => ⟨tens_ne hx hy, segre_mk x hx y hy⟩, segre_injective, ?_,
    ?_, closed_iff⟩, range_segre.trans quadric, line_left, line_right⟩
  · rw [range_segre]
    ext R
    exact mem_minors
  · rw [range_segre]
    exact ⟨_, minors_forms, rfl⟩

end Arche.Lessons.Varieties.Segre
