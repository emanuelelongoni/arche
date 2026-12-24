import Arche.Lessons.Packing.Slices

/-!
# Polynomials of a scalar product with nonnegative sums

`geo.packing.positive-polynomials.proof`. `Low m` is the space of the functions on the unit sphere
`S` of `ℝⁿ` that are given by polynomials of degree less than `m`, so the spaces `W_k` and `W_{k-1}`
of the text are `Low (k+1)` and `Low k`. `H k` is the space of the functions in `W_k` that are
perpendicular to `W_{k-1}`, and `ker e x y = ∑ e_m(x) e_m(y)` for an orthonormal basis `e` of it.
-/

open MeasureTheory Metric Set Filter Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E S σ)
open Arche.Lessons.Packing.Slices

namespace Arche.Lessons.Packing.PositivePolynomials
noncomputable section

variable {n : ℕ}

/-! ### Functions on the sphere -/

/-- The scalar product `∫_S f g`. -/
def ip (f g : S n → ℝ) : ℝ := ∫ θ, f θ * g θ ∂σ n

lemma integrable {f : S n → ℝ} (hf : Continuous f) : Integrable f (σ n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ip_comm (f g : S n → ℝ) : ip f g = ip g f := by simp only [ip, mul_comm]

lemma ip_add {f g h : S n → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    ip (f + g) h = ip f h + ip g h := by
  simp only [ip, Pi.add_apply, add_mul]
  exact integral_add (integrable (hf.mul hh)) (integrable (hg.mul hh))

lemma ip_smul (c : ℝ) (f h : S n → ℝ) : ip (c • f) h = c * ip f h := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma ip_self {f : S n → ℝ} (hf : Continuous f) (h : ip f f = 0) : f = 0 := by
  by_contra ne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ne
  exact ((hf.mul hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := σ n)
    (HasCompactSupport.of_compactSpace _) (fun _ => mul_self_nonneg _)
    (x := x) (mul_self_ne_zero.mpr hx)).ne' h

/-- The continuous functions. -/
def cont (n : ℕ) : Submodule ℝ (S n → ℝ) where
  carrier := {f | Continuous f}
  add_mem' hf hg := hf.add hg
  zero_mem' := continuous_const
  smul_mem' c _ hf := hf.const_smul c

/-- A rotation or reflection, as a map of the sphere. -/
def rot (g : E n ≃ₗᵢ[ℝ] E n) (θ : S n) : S n :=
  ⟨g θ.1, by simp⟩

lemma continuous_rot (g : E n ≃ₗᵢ[ℝ] E n) : Continuous (rot g) :=
  (g.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Rotations preserve the scalar product. -/
lemma ip_rot (g : E n ≃ₗᵢ[ℝ] E n) {f h : S n → ℝ} (hf : Continuous f) (hh : Continuous h) :
    ip (f ∘ rot g) (h ∘ rot g) = ip f h := by
  have hc : Continuous fun θ => f θ * h θ := hf.mul hh
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) (s := sphere (0 : E n) 1)
    isClosed_sphere ⟨_, hc⟩
  have e (θ : S n) : F θ.1 = f θ * h θ := DFunLike.congr_fun hF θ
  have := rotate g F.continuous
  simp only [e] at this
  rw [ip, ip, ← this]
  exact integral_congr_ae (ae_of_all _ fun θ => (e (rot g θ)).symm)

/-- An orthogonal map that takes `y` to `y'` and fixes `x`, if both have the same scalar product
with `x`. -/
lemma turn {x y y' : S n} (h : ⟪x.1, y.1⟫ = ⟪x.1, y'.1⟫) :
    ∃ g : E n ≃ₗᵢ[ℝ] E n, rot g x = x ∧ rot g y = y' := by
  refine ⟨(ℝ ∙ (y.1 - y'.1))ᗮ.reflection, Subtype.ext ?_, Subtype.ext ?_⟩
  · refine Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_)
    rw [inner_sub_right, h, sub_self]
  · exact Submodule.reflection_sub (by simp)

/-! ### Orthonormal bases and the kernel -/

/-- `e_1, …, e_d` is an orthonormal basis of `V`. -/
structure Basis (V : Submodule ℝ (S n → ℝ)) {d : ℕ} (e : Fin d → S n → ℝ) : Prop where
  mem : ∀ m, e m ∈ V
  ortho : ∀ i j, ip (e i) (e j) = if i = j then 1 else 0
  expand : ∀ f ∈ V, f = ∑ m, ip f (e m) • e m

lemma exists_basis (V : Submodule ℝ (S n → ℝ)) [FiniteDimensional ℝ V] (hV : V ≤ cont n) :
    ∃ (d : ℕ) (e : Fin d → S n → ℝ), Basis V e := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun f g => ip f.1 g.1
      conj_inner_symm := fun f g => ip_comm _ _
      re_inner_nonneg := fun f => integral_nonneg fun θ => mul_self_nonneg _
      add_left := fun f g h => ip_add (hV f.2) (hV g.2) (hV h.2)
      smul_left := fun f g c => ip_smul _ _ _
      definite := fun f h => Subtype.ext (ip_self (hV f.2) h) }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℝ V
  refine ⟨_, fun m => (b m).1, fun m => (b m).2, fun i j => ?_, fun f hf => ?_⟩
  · exact b.inner_eq_ite i j
  · have h := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun m _ => ?_)
    congr 1
    exact ip_comm _ _

variable {V : Submodule ℝ (S n → ℝ)} {d : ℕ} {e : Fin d → S n → ℝ}

/-- `K(x, y) = ∑ e_m(x) e_m(y)`. -/
def ker (e : Fin d → S n → ℝ) (x y : S n) : ℝ := ∑ m, e m x * e m y

lemma ker_eq (e : Fin d → S n → ℝ) (x : S n) : ker e x = ∑ m, e m x • e m := by
  funext y; simp [ker]

lemma ker_mem (he : Basis V e) (x : S n) : ker e x ∈ V := by
  rw [ker_eq]
  exact V.sum_mem fun m _ => V.smul_mem _ (he.mem m)

lemma ip_sum {s : Finset (Fin d)} {c : Fin d → ℝ} (hc : ∀ m, Continuous (e m)) {f : S n → ℝ}
    (hf : Continuous f) : ip (∑ m ∈ s, c m • e m) f = ∑ m ∈ s, c m * ip (e m) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ip_add ((hc i).const_smul _) _ hf, ip_smul, ih]
    exact (cont n).sum_mem fun m _ => (hc m).const_smul _

/-- The scalar product of `K(x, ·)` with each `f` in the space is `f(x)`. -/
lemma reproduce (hV : V ≤ cont n) (he : Basis V e) (x : S n) {f : S n → ℝ} (hf : f ∈ V) :
    ip (ker e x) f = f x := by
  rw [ker_eq, ip_sum (fun m => hV (he.mem m)) (hV hf)]
  conv_rhs => rw [he.expand f hf]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ip_comm f, mul_comm]

/-- It is the only function in the space with this property. -/
lemma reproduce_unique (hV : V ≤ cont n) (he : Basis V e) (x : S n) {u : S n → ℝ} (hu : u ∈ V)
    (h : ∀ f ∈ V, ip u f = f x) : u = ker e x := by
  have hm := V.sub_mem hu (ker_mem he x)
  refine sub_eq_zero.mp (ip_self (hV hm) ?_)
  have : u - ker e x = u + (-1 : ℝ) • ker e x := by simp [sub_eq_add_neg]
  conv_lhs => arg 1; rw [this]
  rw [ip_add (hV hu) ((hV (ker_mem he x)).const_smul _) (hV hm), ip_smul, h _ hm,
    reproduce hV he x hm]
  ring

/-- **Step 1.** The kernel does not depend on the basis. -/
theorem ker_basis (hV : V ≤ cont n) (he : Basis V e) {d' : ℕ} {e' : Fin d' → S n → ℝ}
    (he' : Basis V e') : ker e = ker e' :=
  funext fun x => reproduce_unique hV he' x (ker_mem he x) fun _ hf => reproduce hV he x hf

/-- **Step 1.** `K(gx, gy) = K(x, y)` for each orthogonal map `g`, if these maps preserve the
space. -/
theorem ker_rot (hV : V ≤ cont n) (he : Basis V e)
    (inv : ∀ (g : E n ≃ₗᵢ[ℝ] E n), ∀ f ∈ V, f ∘ rot g ∈ V) (g : E n ≃ₗᵢ[ℝ] E n) (x y : S n) :
    ker e (rot g x) (rot g y) = ker e x y := by
  refine congrFun (reproduce_unique hV he x (inv g _ (ker_mem he (rot g x))) fun f hf => ?_) y
  have hf' := inv g.symm f hf
  have e1 : (f ∘ rot g.symm) ∘ rot g = f := by
    funext θ
    exact congrArg f (Subtype.ext (g.symm_apply_apply θ.1))
  have h := ip_rot g (hV (ker_mem he (rot g x))) (hV hf')
  rw [e1] at h
  change ip (ker e (rot g x) ∘ rot g) f = f x
  rw [h, reproduce hV he _ hf']
  exact congrFun e1 x

/-! ### The spaces `W_k` and `H_k` -/

/-- The function `y ↦ ⟨a_1, y⟩ ⋯ ⟨a_j, y⟩`. -/
def prod (l : List (E n)) (y : E n) : ℝ := (l.map fun a => ⟪a, y⟫).prod

@[simp] lemma prod_nil (y : E n) : prod [] y = 1 := rfl
@[simp] lemma prod_cons (a : E n) (l : List (E n)) (y : E n) :
    prod (a :: l) y = ⟪a, y⟫ * prod l y := by simp [prod]

lemma continuous_prod (l : List (E n)) : Continuous (prod l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [funext (prod_cons a l)]
    fun_prop

/-- The functions on the sphere that are given by polynomials of degree less than `m` in the
coordinates: the sums of products of fewer than `m` linear functions. `low_eq` states this for
`MvPolynomial`. -/
def Low (n m : ℕ) : Submodule ℝ (S n → ℝ) :=
  Submodule.span ℝ {f | ∃ l : List (E n), l.length < m ∧ f = fun θ => prod l θ.1}

lemma low_mono {m m' : ℕ} (h : m ≤ m') : Low n m ≤ Low n m' :=
  Submodule.span_mono fun _ ⟨l, hl, e⟩ => ⟨l, hl.trans_le h, e⟩

lemma low_cont (m : ℕ) : Low n m ≤ cont n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, _, rfl⟩
  exact (continuous_prod l).comp continuous_subtypeVal

/-- A polynomial in the coordinates, as a function on the sphere. -/
def res (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (S n → ℝ) where
  toFun p θ := MvPolynomial.eval (fun i => θ.1 i) p
  map_add' p q := by funext θ; simp
  map_smul' c p := by funext θ; simp

/-- `Low n (m + 1)` consists of the functions that are given by polynomials of degree at most `m`
in the coordinates. -/
lemma low_eq (m : ℕ) :
    Low n (m + 1) = (MvPolynomial.restrictTotalDegree (Fin n) ℝ m).map (res n) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    suffices h : ∀ l : List (E n), ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ l.length ∧
        ∀ θ : S n, prod l θ.1 = MvPolynomial.eval (fun i => θ.1 i) p by
      obtain ⟨p, hp, h⟩ := h l
      exact ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by omega),
        funext fun θ => (h θ).symm⟩
    clear hl l
    intro l
    induction l with
    | nil => exact ⟨1, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨p, hp, h⟩ := ih
      refine ⟨(∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) * p, ?_, fun θ => ?_⟩
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have : (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i :
            MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
          refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp
        rw [List.length_cons]
        omega
      · rw [prod_cons, h]
        simp [PiLp.inner_apply, mul_comm]
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p.totalDegree ≤ m := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have e : res n (MvPolynomial.monomial s (p.coeff s)) = p.coeff s • fun θ : S n =>
        prod (s.toMultiset.toList.map fun i => EuclideanSpace.single i (1 : ℝ)) θ.1 := by
      funext θ
      have : (s.toMultiset.toList.map fun i => θ.1 i).prod = s.prod fun i k => θ.1 i ^ k := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
          Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.eval_monomial, Pi.smul_apply,
        smul_eq_mul, prod, List.map_map]
      rw [← this]
      congr 3
      funext i
      simp [EuclideanSpace.inner_single_left]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    rw [List.length_map, Multiset.length_toList, Finsupp.card_toMultiset]
    exact Nat.lt_succ_of_le ((MvPolynomial.le_totalDegree hs).trans hp')

instance (m : ℕ) : FiniteDimensional ℝ (Low n m) := by
  have h : FiniteDimensional ℝ (Low n (m + 1)) := by rw [low_eq]; infer_instance
  exact Submodule.finiteDimensional_of_le (low_mono m.le_succ)

/-- Orthogonal maps preserve the space. -/
lemma low_rot (m : ℕ) (g : E n ≃ₗᵢ[ℝ] E n) {f : S n → ℝ} (hf : f ∈ Low n m) :
    f ∘ rot g ∈ Low n m := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨l, hl, rfl⟩ := h
    refine Submodule.subset_span ⟨l.map g.symm, by simpa using hl, funext fun θ => ?_⟩
    simp only [Function.comp_apply, prod, List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply, rot]
    rw [← g.inner_map_map (g.symm a), g.apply_symm_apply]
  | zero => exact (Low n m).zero_mem
  | add f h _ _ hf hh => exact (Low n m).add_mem hf hh
  | smul c f _ hf => exact (Low n m).smul_mem c hf

/-- `y ↦ p(⟨x, y⟩)`. -/
def zonal (p : ℝ[X]) (x : S n) (y : S n) : ℝ := p.eval ⟪x.1, y.1⟫

lemma continuous_zonal (p : ℝ[X]) (x : S n) : Continuous (zonal p x) := by
  unfold zonal; fun_prop

lemma zonal_mem {m : ℕ} {p : ℝ[X]} (hp : p.degree < m) (x : S n) : zonal p x ∈ Low n m := by
  have e : zonal p x = ∑ j ∈ p.support, p.coeff j •
      fun θ : S n => prod (List.replicate j x.1) θ.1 := by
    funext θ
    simp [zonal, prod, eval_eq_sum, Polynomial.sum]
  rw [e]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [List.length_replicate]
  exact_mod_cast (le_degree_of_ne_zero (mem_support_iff.mp hj)).trans_lt hp

/-- `W_k ∩ W_{k-1}^⊥`. -/
def H (n k : ℕ) : Submodule ℝ (S n → ℝ) where
  carrier := {f | f ∈ Low n (k + 1) ∧ ∀ h ∈ Low n k, ip f h = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun h _ => by simp [ip]⟩
  add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1, fun h hh => by
    rw [ip_add (low_cont _ hf.1) (low_cont _ hg.1) (low_cont _ hh), hf.2 h hh, hg.2 h hh, add_zero]⟩
  smul_mem' := fun c f hf => ⟨Submodule.smul_mem _ c hf.1, fun h hh => by
    rw [ip_smul, hf.2 h hh, mul_zero]⟩

lemma H_le (k : ℕ) : H n k ≤ Low n (k + 1) := fun _ h => h.1
lemma H_cont (k : ℕ) : H n k ≤ cont n := (H_le k).trans (low_cont _)

instance (k : ℕ) : FiniteDimensional ℝ (H n k) := Submodule.finiteDimensional_of_le (H_le k)

/-- An orthogonal map preserves `W_k`, `W_{k-1}` and the scalar product, so it preserves `H_k`. -/
lemma H_rot (k : ℕ) (g : E n ≃ₗᵢ[ℝ] E n) (f : S n → ℝ) (hf : f ∈ H n k) : f ∘ rot g ∈ H n k := by
  refine ⟨low_rot _ g hf.1, fun h hh => ?_⟩
  have hh' := low_rot k g.symm hh
  have e1 : (h ∘ rot g.symm) ∘ rot g = h := by
    funext θ
    exact congrArg h (Subtype.ext (g.symm_apply_apply θ.1))
  have := ip_rot g (H_cont k hf) (low_cont _ hh')
  rw [e1, hf.2 _ hh'] at this
  exact this

/-! ### Step 2: functions that rotations around an axis preserve -/

/-- On the points `tx + uz` with `u² = 1 - t²` a polynomial of degree less than `m` is
`A(t) + u B(t)` with `A` of degree less than `m`. -/
lemma meridian {m : ℕ} {F : S n → ℝ} (hF : F ∈ Low n m) (x z : E n) :
    ∃ A B : ℝ[X], A.degree < m ∧ ∀ (t u : ℝ) (θ : S n), u ^ 2 = 1 - t ^ 2 →
      θ.1 = t • x + u • z → F θ = A.eval t + u * B.eval t := by
  induction hF using Submodule.span_induction with
  | mem f h =>
    obtain ⟨l, hl, rfl⟩ := h
    suffices h : ∃ A B : ℝ[X], A.degree < (l.length + 1 : ℕ) ∧ B.degree < l.length ∧
        ∀ t u : ℝ, u ^ 2 = 1 - t ^ 2 → prod l (t • x + u • z) = A.eval t + u * B.eval t by
      obtain ⟨A, B, hA, -, h⟩ := h
      refine ⟨A, B, hA.trans_le (by exact_mod_cast hl), fun t u θ hu e => ?_⟩
      dsimp only
      rw [e, h t u hu]
    clear hl
    induction l with
    | nil => exact ⟨1, 0, by rw [degree_one]; norm_num, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨A, B, hA, hB, h⟩ := ih
      refine ⟨C ⟪a, x⟫ * X * A + C ⟪a, z⟫ * (1 - X ^ 2) * B,
        C ⟪a, x⟫ * X * B + C ⟪a, z⟫ * A, ?_, ?_, fun t u hu => ?_⟩
      · rw [degree_lt_iff_coeff_zero] at hA hB ⊢
        intro j hj
        rw [List.length_cons] at hj
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
        rw [show C ⟪a, x⟫ * X * A + C ⟪a, z⟫ * (1 - X ^ 2) * B =
          C ⟪a, x⟫ * (X * A) + C ⟪a, z⟫ * (B - X ^ 2 * B) by ring]
        rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_sub, coeff_X_pow_mul,
          hA _ (by omega), hB _ (by omega), hB _ (by omega)]
        simp
      · rw [degree_lt_iff_coeff_zero] at hA hB ⊢
        intro j hj
        rw [List.length_cons] at hj
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [show C ⟪a, x⟫ * X * B = C ⟪a, x⟫ * (X * B) by ring]
        rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, hA _ (by omega), hB _ (by omega)]
        simp
      · rw [prod_cons, h t u hu, inner_add_right, inner_smul_right, inner_smul_right]
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one, eval_pow]
        linear_combination ⟪a, z⟫ * B.eval t * hu
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨A, B, hA, h⟩ := hf
    obtain ⟨A', B', hA', h'⟩ := hg
    refine ⟨A + A', B + B', (degree_add_le _ _).trans_lt (max_lt hA hA'), fun t u θ hu e => ?_⟩
    rw [Pi.add_apply, h t u θ hu e, h' t u θ hu e, eval_add, eval_add]
    ring
  | smul c f _ hf =>
    obtain ⟨A, B, hA, h⟩ := hf
    refine ⟨C c * A, C c * B, ?_, fun t u θ hu e => ?_⟩
    · rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt hA
    rw [Pi.smul_apply, h t u θ hu e, smul_eq_mul, eval_mul, eval_mul, eval_C]
    ring

/-- A function in `Low m` that does not change if `y` is rotated around the axis through `x` or
reflected is a polynomial of degree less than `m` of `⟨x, y⟩`: replace `z` by `-z` and take the
mean. -/
lemma axial (hn : 3 ≤ n) {m : ℕ} {F : S n → ℝ} (hF : F ∈ Low n m) (x : S n)
    (inv : ∀ g : E n ≃ₗᵢ[ℝ] E n, rot g x = x → F ∘ rot g = F) :
    ∃ q : ℝ[X], q.degree < m ∧ F = zonal q x := by
  have hx : ‖x.1‖ = 1 := by simp
  obtain ⟨z, hz, hxz⟩ : ∃ z : E n, ‖z‖ = 1 ∧ ⟪x.1, z⟫ = 0 := by
    have dim : 0 < Module.finrank ℝ (ℝ ∙ x.1)ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x.1)
      have h2 := finrank_span_singleton (K := ℝ) (v := x.1) (by rintro h; simp [h] at hx)
      rw [finrank_euclideanSpace_fin] at h1
      omega
    have := Module.nontrivial_of_finrank_pos dim
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : (ℝ ∙ x.1)ᗮ)
    have hv0 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_⟩
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, mul_zero]
  obtain ⟨A, B, hA, h⟩ := meridian hF x.1 z
  refine ⟨A, hA, funext fun y => ?_⟩
  let t := ⟪x.1, y.1⟫
  have ht : t ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm x.1 y.1
    rw [hx, mem_sphere_zero_iff_norm.1 y.2, mul_one] at this
    exact (sq_le_one_iff_abs_le_one t).mpr this
  let u := √(1 - t ^ 2)
  have hu : u ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have point (v : ℝ) (hv : v ^ 2 = 1 - t ^ 2) : F y = A.eval t + v * B.eval t := by
    have norm : ‖t • x.1 + v • z‖ = 1 := by
      have : ‖t • x.1 + v • z‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hx, hz, inner_smul_left, inner_smul_right, hxz]
        simp only [mul_one, Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
        linarith
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, this, one_pow]
    let y' : S n := ⟨t • x.1 + v • z, by simpa using norm⟩
    have hy' : ⟪x.1, y.1⟫ = ⟪x.1, y'.1⟫ := by
      simp only [y']
      rw [inner_add_right, inner_smul_right, inner_smul_right, hxz, real_inner_self_eq_norm_sq, hx]
      simp [t]
    obtain ⟨g, gx, gy⟩ := turn hy'
    rw [← inv g gx, Function.comp_apply, gy]
    exact h t v y' hv rfl
  have h1 := point u hu
  have h2 := point (-u) (by rw [neg_sq, hu])
  change F y = A.eval t
  linarith

lemma ip_zonal (hn : 3 ≤ n) (x : S n) (p q : ℝ[X]) :
    ip (zonal p x) (zonal q x) = ratio hn * (W hn).L (p * q) := by
  rw [← slice hn (x := x.1) (by simp)]
  simp [ip, zonal]

/-! ### The mean over the rotations around an axis -/

/-- The orthogonal maps of `ℝⁿ`, as a compact group. -/
abbrev O (n : ℕ) := unitary (E n →L[ℝ] E n)

/-- The orthogonal maps that fix `x`. -/
def fixer (x : S n) : Subgroup (O n) where
  carrier := {g | g.1 x.1 = x.1}
  one_mem' := rfl
  mul_mem' := fun {g h} hg hh => (congrArg g.1 hh).trans hg
  inv_mem' := fun {g} hg => by
    have h : (g⁻¹ * g).1 x.1 = x.1 := by rw [inv_mul_cancel]; rfl
    exact (congrArg (g⁻¹).1 (show g.1 x.1 = x.1 from hg)).symm.trans h

instance : IsTopologicalGroup (O n) :=
  have : ContinuousStar (E n →L[ℝ] E n) :=
    ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E n) (F := E n)).continuous⟩
  inferInstance

instance (x : S n) : CompactSpace (fixer x) := by
  refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
  exact isClosed_eq (((ContinuousLinearMap.apply ℝ (E n) x.1).continuous).comp
    continuous_subtypeVal) continuous_const

/-- An element of the group as an isometry. -/
def iso (g : O n) : E n ≃ₗᵢ[ℝ] E n := Unitary.linearIsometryEquiv g

/-- For each `x` the means over the rotations around `x`: a function in `W_{k-1}` has the same
scalar products with all functions of `⟨x, y⟩` as a polynomial of `⟨x, y⟩` of degree less
than `k`. -/
lemma mean (hn : 3 ≤ n) {m : ℕ} (x : S n) {f : S n → ℝ} (hf : f ∈ Low n m) :
    ∃ a : ℝ[X], a.degree < m ∧ ∀ p : ℝ[X], ip (zonal p x) f = ip (zonal p x) (zonal a x) := by
  let G := fixer x
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have cf : Continuous f := low_cont _ hf
  -- the action
  let act (p : G × S n) : S n := rot (iso (p.1⁻¹).1) p.2
  have cact : Continuous act := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : G × S n => ((p.1⁻¹).1).1 :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp (continuous_fst.inv))
    exact h1.clm_apply (continuous_subtypeVal.comp continuous_snd)
  have hint {F : G × S n → ℝ} (hF : Continuous F) : Integrable F (μ.prod (σ n)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let M (y : S n) : ℝ := ∫ g, f (act (g, y)) ∂μ
  obtain ⟨d, e, he⟩ := exists_basis (Low n m) (low_cont m)
  have ce (i) : Continuous (e i) := low_cont _ (he.mem i)
  -- the mean lies in the space
  have hM : M ∈ Low n m := by
    let c (i : Fin d) : ℝ := ∫ g, ip (f ∘ rot (iso (g⁻¹ : G).1)) (e i) ∂μ
    have eM : M = ∑ i, c i • e i := by
      funext y
      have ex (g : G) : f (act (g, y)) = ∑ i, ip (f ∘ rot (iso (g⁻¹ : G).1)) (e i) * e i y := by
        have := congrFun (he.expand _ (low_rot m (iso (g⁻¹ : G).1) hf)) y
        rw [Finset.sum_apply] at this
        exact this
      simp only [M, ex]
      rw [integral_finsetSum]
      · simp [c, integral_mul_const]
      · intro i _
        refine Integrable.mul_const ?_ _
        exact (hint ((cf.comp cact).mul ((ce i).comp continuous_snd))).integral_prod_left
    rw [eM]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he.mem i)
  -- the mean does not change under rotations around `x`
  have inv (g : E n ≃ₗᵢ[ℝ] E n) (hg : rot g x = x) : M ∘ rot g = M := by
    let h : G := ⟨Unitary.linearIsometryEquiv.symm g, by
      change g x.1 = x.1
      exact congrArg Subtype.val hg⟩
    funext y
    have := integral_mul_left_eq_self (μ := μ) (fun k : G => f (act (k, rot g y))) h
    simp only [Function.comp_apply, M]
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    congr 1
    refine Subtype.ext ?_
    change ((h * k)⁻¹ : G).1.1 (g y.1) = (k⁻¹ : G).1.1 y.1
    have e1 : g y.1 = (h.1).1 y.1 := rfl
    rw [e1, mul_inv_rev]
    change (((k⁻¹ : G).1 * (h⁻¹ : G).1) * h.1).1 y.1 = _
    rw [mul_assoc]
    change ((k⁻¹ : G).1 * (h⁻¹ * h : G).1).1 y.1 = _
    rw [inv_mul_cancel]
    simp
  obtain ⟨a, ha, eM⟩ := axial hn hM x inv
  refine ⟨a, ha, fun p => ?_⟩
  rw [← eM]
  have cz := continuous_zonal p x
  -- the scalar product with the mean is the mean of the scalar products
  have swap : ip (zonal p x) M = ∫ g, ip (zonal p x) (f ∘ rot (iso (g⁻¹ : G).1)) ∂μ := by
    have := integral_integral_swap (μ := μ) (ν := σ n)
      (f := fun g y => zonal p x y * f (act (g, y)))
      (hint ((cz.comp continuous_snd).mul (cf.comp cact)))
    simp only [integral_const_mul] at this
    exact this.symm
  have same (g : G) : ip (zonal p x) (f ∘ rot (iso (g⁻¹ : G).1)) = ip (zonal p x) f := by
    rw [← ip_rot (iso (g⁻¹ : G).1) cz cf]
    congr 1
    funext y
    have hx : iso (g⁻¹ : G).1 x.1 = x.1 := (g⁻¹ : G).2
    simp only [zonal, Function.comp_apply, rot]
    conv_rhs => rw [← hx, LinearIsometryEquiv.inner_map_map]
  rw [swap, integral_congr_ae (ae_of_all _ same), integral_const, probReal_univ, one_smul]

/-! ### The theorem -/

/-- `P_k(⟨x, y⟩)` as a function of `y` belongs to `H_k`. -/
lemma zonal_mem_H (hn : 3 ≤ n) {k : ℕ} {P : ℝ[X]} (hP : IsP n k P) (x : S n) :
    zonal P x ∈ H n k := by
  refine ⟨zonal_mem (by rw [hP.degree]; exact_mod_cast k.lt_succ_self) x, fun f hf => ?_⟩
  obtain ⟨a, ha, h⟩ := mean hn x hf
  rw [h, ip_zonal hn, hP.L_mul hn ha, mul_zero]

/-- **Step 2.** `K(x, y) = c P_k(⟨x, y⟩)` with `c > 0`. -/
theorem ker_zonal (hn : 3 ≤ n) {k : ℕ} {P : ℝ[X]} (hP : IsP n k P) (he : Basis (H n k) e) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, ker e x y = c * P.eval ⟪x.1, y.1⟫ := by
  have inv := ker_rot (H_cont k) he (H_rot k)
  -- for each `x` the function `K(x, ·)` is a multiple of `P_k(⟨x, ·⟩)`
  have each (x : S n) : ∀ y, ker e x y = ker e x x * P.eval ⟪x.1, y.1⟫ := by
    have hx := ker_mem he x
    obtain ⟨q, dq, hq⟩ := axial hn (H_le k hx) x fun g gx => funext fun y => by
      have := inv g x y
      rwa [gx] at this
    have orth (p : ℝ[X]) (hp : p.degree < k) : (W hn).L (q * p) = 0 := by
      have h0 := hx.2 _ (zonal_mem hp x)
      rw [hq, ip_zonal hn] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ratio_pos hn).ne'
    have e1 := hP.multiple hn dq orth
    have e2 : ker e x x = q.eval 1 := by
      rw [hq]; simp [zonal]
    intro y
    rw [e2, hq, zonal]
    conv_lhs => rw [e1]
    rw [eval_mul, eval_C]
  -- the constant is the same for all `x`
  let x₀ : S n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have const (x : S n) : ker e x x = ker e x₀ x₀ := by
    obtain ⟨g, hg⟩ := Brownian.SphereUnique.exists_rotation (x := x₀.1) (y := x.1) (by simp)
    have : rot g x₀ = x := Subtype.ext hg
    rw [← this, inv]
  refine ⟨ker e x₀ x₀, ?_, fun x y => by rw [each x y, const x]⟩
  -- `∫ K(x, x) dx = d > 0`, since `H_k` is not `0`
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    subst h0
    have h1 := congrFun (he.expand _ (zonal_mem_H hn hP x₀)) x₀
    simp [zonal, hP.one] at h1
  have total : ∫ x, ker e x x ∂σ n = d := by
    simp only [ker]
    have int (m : Fin d) : Integrable (fun x => e m x * e m x) (σ n) :=
      integrable ((H_cont k (he.mem m)).mul (H_cont k (he.mem m)))
    rw [integral_finsetSum _ fun m _ => int m]
    have (m : Fin d) : ∫ x, e m x * e m x ∂σ n = 1 := by simpa [ip] using he.ortho m m
    simp [this]
  simp only [const, integral_const, smul_eq_mul] at total
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← total] at hd'
  exact (pos_iff_pos_of_mul_pos hd').mp (area_pos hn)

/-- geo.packing.positive-polynomials.proof. For `n ≥ 3`, all `k`, the polynomial `P_k` of degree
`k` with `P_k(1) = 1` that is orthogonal to all polynomials of smaller degree for the weight
`(1 - t²)^((n-3)/2)` on `[-1, 1]`, and all points `x_1, …, x_N` of the unit sphere of `ℝⁿ`, the sum
of the `P_k(⟨x_i, x_j⟩)` over all pairs is not negative. `existsUnique_isP` shows that there is
exactly one such `P_k`. -/
theorem positive (hn : 3 ≤ n) {k : ℕ} {P : ℝ[X]} (hP : IsP n k P) {N : ℕ}
    (x : Fin N → E n) (hx : ∀ i, ‖x i‖ = 1) : 0 ≤ ∑ i, ∑ j, P.eval ⟪x i, x j⟫ := by
  obtain ⟨d, e, he⟩ := exists_basis (H n k) (H_cont k)
  obtain ⟨c, hc, h⟩ := ker_zonal hn hP he
  let y (i : Fin N) : S n := ⟨x i, by simpa using hx i⟩
  -- Step 3
  have sum : c * ∑ i, ∑ j, P.eval ⟪x i, x j⟫ = ∑ m, (∑ i, e m (y i)) ^ 2 := by
    calc c * ∑ i, ∑ j, P.eval ⟪x i, x j⟫ = ∑ i, ∑ j, ker e (y i) (y j) := by
          simp only [h, Finset.mul_sum, y]
      _ = ∑ i, ∑ m, ∑ j, e m (y i) * e m (y j) := by
          simp only [ker]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m, ∑ i, ∑ j, e m (y i) * e m (y j) := Finset.sum_comm
      _ = _ := by simp only [sq, Finset.sum_mul_sum]
  refine nonneg_of_mul_nonneg_right ?_ hc
  rw [sum]
  exact Finset.sum_nonneg fun m _ => sq_nonneg _

/-- geo.packing.positive-polynomials.proof. The whole statement, with the existence and the
uniqueness of the polynomials `P_k`. -/
theorem certificate (hn : 3 ≤ n) (k : ℕ) :
    (∃! P, IsP n k P) ∧ ∀ P, IsP n k P → ∀ (N : ℕ) (x : Fin N → E n), (∀ i, ‖x i‖ = 1) →
      0 ≤ ∑ i, ∑ j, P.eval ⟪x i, x j⟫ :=
  ⟨existsUnique_isP hn k, fun _ hP _ x hx => positive hn hP x hx⟩

end
end Arche.Lessons.Packing.PositivePolynomials
