import Arche.Lessons.CliffordAlgebras.SharedB
import Arche.Lessons.Coverings.FreeQuotient
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Arche.Lessons.CliffordAlgebras.Spin

open Defs SharedB CliffordAlgebra Matrix Topology

noncomputable section

/-! ### The topology of `C_n` -/

/-- The usual topology of `C_n ≅ ℝ^(2ⁿ)`: that of the coordinates in the basis `e_I`. Every other
basis gives the same topology. -/
instance topC (n : ℕ) : TopologicalSpace (C n) :=
  TopologicalSpace.induced (basisC n).equivFun inferInstance

variable {n : ℕ}

lemma inducing : IsInducing (basisC n).equivFun := ⟨rfl⟩

instance : IsTopologicalAddGroup (C n) := isTopologicalAddGroup_induced (basisC n).equivFun
instance : ContinuousSMul ℝ (C n) := continuousSMul_induced (basisC n).equivFun.toLinearMap
instance : T2Space (C n) := T2Space.of_injective_continuous (basisC n).equivFun.injective
  inducing.continuous

lemma linear_continuous {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (L : C n →ₗ[ℝ] F) : Continuous L :=
  L.continuous_of_finiteDimensional

instance : ContinuousMul (C n) := by
  refine ⟨?_⟩
  have h (p : C n × C n) : p.1 * p.2 = ∑ I, (basisC n).equivFun p.1 I • (basisC n I * p.2) := by
    conv_lhs => rw [← (basisC n).sum_equivFun p.1, Finset.sum_mul]
    simp only [smul_mul_assoc]
  simp only [h]
  refine continuous_finsetSum _ fun I _ => ?_
  exact ((continuous_apply I).comp (inducing.continuous.comp continuous_fst)).smul
    ((linear_continuous (LinearMap.mulLeft ℝ (basisC n I))).comp continuous_snd)

/-! ### The group -/

/-- The product `v_1 ⋯ v_m` in `C_n`. -/
def word (l : List (E n)) : C n := (l.map (ι (negForm n))).prod

@[simp] lemma word_nil : word ([] : List (E n)) = 1 := rfl
@[simp] lemma word_cons (v : E n) (l : List (E n)) : word (v :: l) = ι (negForm n) v * word l := by
  simp [word]
lemma word_append (l m : List (E n)) : word (l ++ m) = word l * word m := by simp [word]

/-- All vectors of the list have length `1`. -/
def Unit (l : List (E n)) : Prop := ∀ v ∈ l, ‖v‖ = 1

lemma unit_cons {v : E n} {l : List (E n)} : Unit (v :: l) ↔ ‖v‖ = 1 ∧ Unit l := by simp [Unit]

/-- `Spin(n)`: the products of an even number of vectors of length `1`. -/
def SpinGroup (n : ℕ) : Submonoid (C n) where
  carrier := {x | ∃ l : List (E n), Even l.length ∧ Unit l ∧ x = word l}
  one_mem' := ⟨[], by simp, by simp [Unit], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, ul, rfl⟩ ⟨m, hm, um, rfl⟩
    refine ⟨l ++ m, by simpa using hl.add hm, fun v hv => ?_, (word_append l m).symm⟩
    rcases List.mem_append.1 hv with h | h
    · exact ul v h
    · exact um v h

lemma mem_spin {x : C n} : x ∈ SpinGroup n ↔ ∃ l : List (E n), Even l.length ∧ Unit l ∧ x = word l :=
  Iff.rfl

/-! ### Step 1: one unit vector -/

lemma unit_sq {u : E n} (hu : ‖u‖ = 1) : ι (negForm n) u * ι (negForm n) u = -1 := by
  rw [sq_C, hu]; simp

/-- The reflection that maps `u` to `-u`. -/
abbrev refl (u : E n) : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ u)ᗮ.reflection

/-- `u v u⁻¹ = -s_u(v)`, where `u⁻¹ = -u`. -/
lemma conj_unit {u : E n} (hu : ‖u‖ = 1) (v : E n) :
    ι (negForm n) u * ι (negForm n) v * -ι (negForm n) u = ι (negForm n) (-refl u v) := by
  -- both sides are linear in `v`, so take the parts along `u` and orthogonal to `u`
  set a := inner ℝ u v with ha
  set w := v - a • u with hw
  have ow : inner ℝ u w = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, ← ha]; ring
  have hv : v = a • u + w := by rw [hw]; abel
  have r1 : refl u u = -u := Submodule.reflection_orthogonalComplement_singleton_eq_neg u
  have r2 : refl u w = w := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ow)
  have c1 : ι (negForm n) u * ι (negForm n) u * -ι (negForm n) u = ι (negForm n) u := by
    rw [unit_sq hu]; simp
  have c2 : ι (negForm n) u * ι (negForm n) w * -ι (negForm n) u = -ι (negForm n) w := by
    rw [anticomm_C ow, neg_mul_neg, mul_assoc, unit_sq hu, mul_neg_one]
  rw [hv, map_add, map_smul, mul_add, mul_smul_comm, add_mul, smul_mul_assoc, c1, c2, map_add,
    map_smul, r1, r2]
  simp only [map_neg, map_add, map_smul]
  module

lemma star_word (l : List (E n)) (ul : Unit l) :
    star (word l) * word l = 1 ∧ word l * star (word l) = 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, ul⟩ := unit_cons.1 ul
    obtain ⟨h1, h2⟩ := ih ul
    constructor
    · rw [word_cons, star_mul, star_ι, mul_assoc, ← mul_assoc (-_), neg_mul, unit_sq hv, neg_neg,
        one_mul, h1]
    · rw [word_cons, star_mul, star_ι, mul_assoc, ← mul_assoc (word l), h2, one_mul, mul_neg,
        unit_sq hv, neg_neg]

/-- `(v_1 ⋯ v_m)⁻¹ = (-v_m) ⋯ (-v_1)`. -/
lemma star_eq_word (l : List (E n)) : star (word l) = word (l.map fun v => -v).reverse := by
  induction l with
  | nil => simp
  | cons v l ih => rw [word_cons, star_mul, star_ι, ih]; simp [word_append]

/-! ### Step 2: the group acts by rotations -/

lemma star_mem {x : C n} (h : x ∈ SpinGroup n) : star x ∈ SpinGroup n := by
  obtain ⟨l, hl, ul, rfl⟩ := h
  refine ⟨_, by simpa using hl, fun v hv => ?_, star_eq_word l⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hv)
  rw [norm_neg, ul w hw]

lemma star_mul_self {x : C n} (h : x ∈ SpinGroup n) : star x * x = 1 := by
  obtain ⟨l, -, ul, rfl⟩ := h; exact (star_word l ul).1

lemma mul_star_self {x : C n} (h : x ∈ SpinGroup n) : x * star x = 1 := by
  obtain ⟨l, -, ul, rfl⟩ := h; exact (star_word l ul).2

/-- `Spin(n)` is a group. The inverse is the inverse in `C_n`. -/
instance : Group (SpinGroup n) :=
  { (inferInstance : Monoid (SpinGroup n)) with
    inv := fun x => ⟨star (x : C n), star_mem x.2⟩
    inv_mul_cancel := fun x => Subtype.ext (star_mul_self x.2) }

lemma coe_inv (x : SpinGroup n) : ((x⁻¹ : SpinGroup n) : C n) = star (x : C n) := rfl

lemma ι_inj : Function.Injective (ι (negForm n)) := Universal.ι_injective (stdBasis n) (ortho n)

/-- A linear left inverse of the inclusion of the vectors. -/
def proj (n : ℕ) : C n →ₗ[ℝ] E n :=
  ((ι (negForm n)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι_inj)).choose

lemma proj_ι (v : E n) : proj n (ι (negForm n) v) = v := LinearMap.congr_fun
  ((ι (negForm n)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι_inj)).choose_spec v

/-- The map `v ↦ x v x̄`, projected to `ℝⁿ`; for `x` in `Spin(n)` the projection does nothing. -/
def act (x : C n) : E n →ₗ[ℝ] E n :=
  proj n ∘ₗ LinearMap.mulRight ℝ (star x) ∘ₗ LinearMap.mulLeft ℝ x ∘ₗ ι (negForm n)

lemma act_apply (x : C n) (v : E n) : act x v = proj n (x * ι (negForm n) v * star x) := rfl

/-- The product of the reflections of a list. -/
def refls (l : List (E n)) : E n ≃ₗᵢ[ℝ] E n := (l.map refl).prod

/-- `π(v_1 ⋯ v_m) = (-1)^m s_{v_1} ⋯ s_{v_m}`. -/
lemma conj_word (l : List (E n)) (ul : Unit l) (v : E n) :
    word l * ι (negForm n) v * star (word l) =
      ι (negForm n) ((-1 : ℝ) ^ l.length • refls l v) := by
  induction l with
  | nil => simp [refls]
  | cons u l ih =>
    obtain ⟨hu, ul⟩ := unit_cons.1 ul
    calc _ = ι (negForm n) u * (word l * ι (negForm n) v * star (word l)) * -ι (negForm n) u := by
          rw [word_cons, star_mul, star_ι]; simp only [mul_assoc]
      _ = _ := by
          rw [ih ul, conj_unit hu]
          congr 1
          rw [map_smul, List.length_cons, pow_succ, mul_smul, neg_one_smul, smul_neg]
          rfl

lemma act_word (l : List (E n)) (hl : Even l.length) (ul : Unit l) (v : E n) :
    act (word l) v = refls l v := by
  rw [act_apply, conj_word l ul, proj_ι, hl.neg_one_pow, one_smul]

/-- `x v x⁻¹` belongs to `ℝⁿ`. -/
lemma ι_act {x : C n} (h : x ∈ SpinGroup n) (v : E n) :
    ι (negForm n) (act x v) = x * ι (negForm n) v * star x := by
  obtain ⟨l, hl, ul, rfl⟩ := h
  rw [act_word l hl ul, conj_word l ul, hl.neg_one_pow, one_smul]

lemma det_refl {u : E n} (hu : ‖u‖ = 1) : LinearMap.det (refl u).toLinearMap = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ u)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by rintro rfl; simp at hu),
    pow_one] at h
  exact h

lemma det_refls (l : List (E n)) (ul : Unit l) :
    LinearMap.det (refls l).toLinearMap = (-1) ^ l.length := by
  induction l with
  | nil => exact LinearMap.det_id
  | cons u l ih =>
    obtain ⟨hu, ul⟩ := unit_cons.1 ul
    calc _ = LinearMap.det ((refl u).toLinearMap ∘ₗ (refls l).toLinearMap) := rfl
      _ = _ := by rw [LinearMap.det_comp, det_refl hu, ih ul, List.length_cons, pow_succ, mul_comm]

/-- The group `SO(n)` of the orthogonal matrices with determinant `1`. -/
abbrev SO (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

/-- The matrix of an isometry with determinant `1`. -/
lemma isometry_mem (φ : E n ≃ₗᵢ[ℝ] E n) (d : LinearMap.det φ.toLinearMap = 1) :
    toEuclideanLin.symm φ.toLinearMap ∈ SO n := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have e : (toEuclideanLin.symm φ.toLinearMap : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix b.toBasis b.toBasis φ.toLinearMap := by
    rw [toEuclideanLin_eq_toLin_orthonormal]; rfl
  rw [Matrix.mem_specialOrthogonalGroup_iff, e, LinearMap.det_toMatrix]
  exact ⟨LinearIsometryEquiv.toMatrix_mem_unitaryGroup φ b b, d⟩

lemma act_mem {x : C n} (h : x ∈ SpinGroup n) : toEuclideanLin.symm (act x) ∈ SO n := by
  obtain ⟨l, hl, ul, rfl⟩ := h
  rw [show act (word l) = (refls l).toLinearMap from LinearMap.ext (act_word l hl ul)]
  exact isometry_mem _ (by rw [det_refls l ul, hl.neg_one_pow])

/-- The homomorphism `π : Spin(n) → SO(n)`. -/
def pi (n : ℕ) : SpinGroup n →* SO n where
  toFun x := ⟨toEuclideanLin.symm (act (x : C n)), act_mem x.2⟩
  map_one' := by
    apply Subtype.ext
    apply toEuclideanLin.injective
    refine LinearMap.ext fun v => ι_inj ?_
    rw [LinearEquiv.apply_symm_apply, ι_act (1 : SpinGroup n).2]
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply toEuclideanLin.injective
    refine LinearMap.ext fun v => ι_inj ?_
    rw [LinearEquiv.apply_symm_apply, ι_act (x * y).2]
    simp only [Submonoid.coe_mul, toLpLin_mul_same, LinearEquiv.apply_symm_apply,
      LinearMap.comp_apply]
    rw [ι_act x.2, ι_act y.2, star_mul]
    simp only [mul_assoc]

/-- `π(x) v = x v x⁻¹`. -/
lemma pi_apply (x : SpinGroup n) (v : E n) :
    ι (negForm n) (toEuclideanLin (pi n x : Matrix (Fin n) (Fin n) ℝ) v) =
      x * ι (negForm n) v * ((x⁻¹ : SpinGroup n) : C n) := by
  rw [coe_inv, ← ι_act x.2]; simp [pi]

lemma pi_word (l : List (E n)) (hl : Even l.length) (ul : Unit l) :
    toEuclideanLin (pi n ⟨word l, l, hl, ul, rfl⟩ : Matrix (Fin n) (Fin n) ℝ) =
      (refls l).toLinearMap := by
  refine Eq.trans ?_ (LinearMap.ext (act_word l hl ul) : act (word l) = _)
  exact LinearEquiv.apply_symm_apply _ _

/-! ### Step 3: every rotation occurs -/

/-- Reflections in vectors `u ≠ 0` are reflections in unit vectors; for `u = 0` the map is the
identity. -/
lemma refls_unit (l : List (E n)) :
    ∃ l' : List (E n), Unit l' ∧ l'.length ≤ l.length ∧ refls l' = refls l := by
  induction l with
  | nil => exact ⟨[], by simp [Unit], le_rfl, rfl⟩
  | cons u l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih
    by_cases hu : u = 0
    · have : refl u = 1 := by
        ext1 v
        exact Submodule.reflection_mem_subspace_eq_self
          (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [hu, inner_zero_left]))
      refine ⟨l', h1, h2.trans (by simp), ?_⟩
      rw [h3, refls, refls, List.map_cons, List.prod_cons, this, one_mul]
    · refine ⟨(‖u‖⁻¹ • u) :: l', unit_cons.2 ⟨norm_smul_inv_norm hu, h1⟩, by simpa using h2, ?_⟩
      have hs : refl (‖u‖⁻¹ • u) = refl u := by
        have : (ℝ ∙ (‖u‖⁻¹ • u)) = ℝ ∙ u := Submodule.span_singleton_smul_eq
          (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hu))) u
        simp only [refl, this]
      have h3' : (l'.map refl).prod = (l.map refl).prod := h3
      rw [refls, refls, List.map_cons, List.prod_cons, hs, h3', List.map_cons, List.prod_cons]

/-- Every rotation is a product of an even number `m ≤ n` of reflections, so it is `π(v_1 ⋯ v_m)`. -/
lemma exists_word (g : SO n) : ∃ (l : List (E n)) (hl : Even l.length) (ul : Unit l),
    l.length ≤ n ∧ pi n ⟨word l, l, hl, ul, rfl⟩ = g := by
  obtain ⟨o, d⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 g.2
  have o' : (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = (1 : ℝ) • 1 := by
    rw [one_smul]; exact (Matrix.mem_orthogonalGroup_iff' _ _).1 o
  let A : E n →ₗᵢ[ℝ] E n := ⟨toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ), fun v => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_of_gram o', one_mul]⟩
  let φ : E n ≃ₗᵢ[ℝ] E n := LinearIsometryEquiv.ofSurjective A
    (LinearMap.surjective_of_injective A.injective)
  have hφ : φ.toLinearMap = toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ) := rfl
  -- the theorem on reflections
  obtain ⟨l₀, h₀, e₀⟩ := φ.reflections_generate_dim
  obtain ⟨l, ul, h1, h2⟩ := refls_unit l₀
  have e : φ = refls l := e₀.trans h2.symm
  have hl : Even l.length := by
    have h := det_refls l ul
    rw [← e, hφ, LinearMap.det_toLpLin, d] at h
    exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1) |>.1 h.symm
  refine ⟨l, hl, ul, h1.trans (h₀.trans (by simp)), Subtype.ext (toEuclideanLin.injective ?_)⟩
  rw [pi_word l hl ul, ← e, hφ]

theorem pi_surjective : Function.Surjective (pi n) := fun g => by
  obtain ⟨l, hl, ul, -, h⟩ := exists_word g
  exact ⟨_, h⟩

/-! ### Step 4: the kernel -/

/-- `e_i` commutes with a factor `e_i` and anticommutes with the other factors. -/
lemma e_list (i : Fin n) (l : List (Fin n)) :
    e i * (l.map e).prod = (-1 : ℝ) ^ (l.length + l.count i) • ((l.map e).prod * e i : C n) := by
  induction l with
  | nil => simp
  | cons j t ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases h : i = j
    · subst h
      rw [mul_assoc (e i) _ (e i), ih, mul_smul_comm, List.length_cons, List.count_cons_self]
      congr 1
      ring
    · rw [← mul_assoc, e_anticomm h, neg_mul, mul_assoc, ih, List.length_cons,
        List.count_cons_of_ne (Ne.symm h), mul_smul_comm, ← mul_assoc, add_right_comm, pow_succ]
      simp

lemma e_basis (i : Fin n) (I : Finset (Fin n)) :
    e i * basisC n I * -e i = (-1 : ℝ) ^ (I.card + if i ∈ I then 1 else 0) • basisC n I := by
  rw [basisC_apply, prodE_eq, e_list, smul_mul_assoc, mul_assoc, mul_neg, e_sq, neg_neg, mul_one,
    Finset.length_sort, (Finset.sort_nodup _ _).count]
  simp only [Finset.mem_sort]

lemma involute_word (l : List (E n)) : involute (word l) = (-1 : ℝ) ^ l.length • word l := by
  induction l with
  | nil => simp
  | cons v l ih => rw [word_cons, map_mul, involute_ι, ih, List.length_cons, pow_succ]; simp

lemma involute_basis (I : Finset (Fin n)) :
    involute (basisC n I) = (-1 : ℝ) ^ I.card • basisC n I := by
  have : basisC n I = word ((I.sort (· ≤ ·)).map (stdBasis n)) := by
    rw [basisC_apply, prodE_eq, word, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => (e_eq i).symm
  rw [this, involute_word, List.length_map, Finset.length_sort]

/-- Compare coefficients. -/
lemma coeff_zero (L : C n →ₗ[ℝ] C n) (s : Finset (Fin n) → ℝ)
    (hL : ∀ I, L (basisC n I) = s I • basisC n I) {x : C n} (hx : L x = x) {I : Finset (Fin n)}
    (hI : s I = -1) : (basisC n).repr x I = 0 := by
  have h : (basisC n).repr (L x) I = s I * (basisC n).repr x I := by
    conv_lhs => rw [← (basisC n).sum_repr x, map_sum, map_sum]
    simp only [map_smul, hL, sum_apply, smul_apply, Module.Basis.repr_self,
      smul_eq_mul]
    rw [Finset.sum_eq_single I (fun J _ h => by simp [Finsupp.single_eq_of_ne h.symm]) (by simp)]
    simp [mul_comm]
  rw [hx, hI] at h
  linarith

lemma pi_ker (x : SpinGroup n) (h : pi n x = 1) : (x : C n) = 1 ∨ (x : C n) = -1 := by
  -- `x` commutes with all `e_i`
  have com (i : Fin n) : e i * (x : C n) * -e i = x := by
    have t := pi_apply x (stdBasis n i)
    rw [h, e_eq, coe_inv] at t
    have t' : e i = (x : C n) * e i * star (x : C n) := by
      rw [← t]; simp [Defs.e]
    have t2 : e i * (x : C n) = x * e i := by
      conv_lhs => rw [t', mul_assoc, star_mul_self x.2, mul_one]
    rw [t2, mul_assoc, mul_neg, e_sq, neg_neg, mul_one]
  -- only sets with an even number of elements occur
  have even : involute (x : C n) = x := by
    obtain ⟨l, hl, -, hx⟩ := x.2
    rw [hx, involute_word, hl.neg_one_pow, one_smul]
  have zero (I : Finset (Fin n)) (hI : I ≠ ∅) : (basisC n).repr (x : C n) I = 0 := by
    rcases Nat.even_or_odd I.card with ev | od
    · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hI
      refine coeff_zero (LinearMap.mulRight ℝ (-e i) ∘ₗ LinearMap.mulLeft ℝ (e i))
        (fun I => (-1 : ℝ) ^ (I.card + if i ∈ I then 1 else 0)) (fun I => e_basis i I) (com i) ?_
      simp only [ite_eq_left hi]; exact ev.add_one.neg_one_pow
    · exact coeff_zero involute.toLinearMap _ involute_basis even od.neg_one_pow
  have hx : (x : C n) = (basisC n).repr (x : C n) ∅ • 1 := by
    conv_lhs => rw [← (basisC n).sum_repr (x : C n)]
    rw [Finset.sum_eq_single ∅ (fun I _ hI => by rw [zero I hI, zero_smul]) (by simp)]
    congr 1
    simp [basisC_apply, Universal.prodE, Universal.listProd]
  -- `x x̄ = 1`
  set c := (basisC n).repr (x : C n) ∅
  have n1 := mul_star_self x.2
  rw [hx, CliffordAlgebra.star_smul, star_one, smul_mul_smul_comm, mul_one,
    ← Algebra.algebraMap_eq_smul_one] at n1
  have c2 : c * c = 1 := by
    have := congrArg (basisC n).repr n1
    exact (algebraMap ℝ (C n)).injective (by rw [n1, map_one])
  rcases mul_self_eq_one_iff.1 c2 with c1 | c1
  · left; rw [hx, c1, one_smul]
  · right; rw [hx, c1, neg_one_smul]

/-- The element `-1 = e_1 e_1`. -/
lemma neg_one_mem (hn : 1 ≤ n) : (-1 : C n) ∈ SpinGroup n := by
  let u : E n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  exact ⟨[u, u], by simp, by simp [Unit, hu], by simp [unit_sq hu]⟩

/-- `-1` as an element of the group. -/
def negOne (hn : 1 ≤ n) : SpinGroup n := ⟨-1, neg_one_mem hn⟩

lemma pi_negOne (hn : 1 ≤ n) : pi n (negOne hn) = 1 := by
  apply Subtype.ext
  apply toEuclideanLin.injective
  refine LinearMap.ext fun v => ι_inj ?_
  rw [pi_apply, coe_inv]
  simp [negOne]

theorem ker_eq (hn : 1 ≤ n) (x : SpinGroup n) : pi n x = 1 ↔ x = 1 ∨ x = negOne hn := by
  constructor
  · intro h
    exact (pi_ker x h).imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)
  · rintro (rfl | rfl)
    · exact map_one _
    · exact pi_negOne hn

/-- Two elements have the same image exactly if they agree up to the sign. -/
lemma pi_eq_iff (hn : 1 ≤ n) (x y : SpinGroup n) :
    pi n x = pi n y ↔ (x : C n) = y ∨ (x : C n) = -y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ker_eq hn, mul_inv_eq_iff_eq_mul,
    mul_inv_eq_iff_eq_mul, one_mul, Subtype.ext_iff, Subtype.ext_iff]
  simp [negOne]

lemma ne_neg (x : SpinGroup n) : (x : C n) ≠ -x := by
  intro h
  have z : (x : C n) = 0 := by
    have : (2 : ℝ) • (x : C n) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have := star_mul_self x.2
  rw [z, mul_zero] at this
  exact zero_ne_one this

/-! ### Step 5: compactness and covering -/

/-- Pairs `(-e_1) e_1 = 1` fill up a product. -/
lemma pad {u : E n} (hu : ‖u‖ = 1) (l : List (E n)) (ul : Unit l) (j : ℕ) :
    ∃ l' : List (E n), l'.length = l.length + 2 * j ∧ Unit l' ∧ word l' = word l := by
  induction j with
  | zero => exact ⟨l, rfl, ul, rfl⟩
  | succ j ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih
    refine ⟨-u :: u :: l', by simp [h1]; ring, ?_, ?_⟩
    · exact unit_cons.2 ⟨by rw [norm_neg, hu], unit_cons.2 ⟨hu, h2⟩⟩
    · rw [word_cons, word_cons, map_neg, ← mul_assoc, neg_mul, unit_sq hu, neg_neg, one_mul, h3]

/-- Every element is a product of exactly `2k` unit vectors, where `2k` is the greatest even number
with `2k ≤ max(n, 2)`. -/
lemma exact_length (hn : 1 ≤ n) (x : SpinGroup n) : ∃ l : List (E n),
    l.length = 2 * (max n 2 / 2) ∧ Unit l ∧ (x : C n) = word l := by
  let u : E n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨l, hl, ul, len, h⟩ := exists_word (pi n x)
  -- put the sign into the first factor
  obtain ⟨m, hm, um, em, xm⟩ : ∃ m : List (E n), Even m.length ∧ Unit m ∧
      m.length ≤ 2 * (max n 2 / 2) ∧ (x : C n) = word m := by
    obtain ⟨t, ht⟩ := hl
    rcases (pi_eq_iff hn _ _).1 h.symm with e | e
    · exact ⟨l, ⟨t, ht⟩, ul, by omega, e⟩
    · cases l with
      | nil => exact ⟨[u, u], by simp, by simp [Unit, hu], by simp only [List.length_cons, List.length_nil]; omega, by
          rw [e]; simp [unit_sq hu]⟩
      | cons v l =>
        obtain ⟨hv, ul⟩ := unit_cons.1 ul
        refine ⟨-v :: l, ⟨t, by simpa using ht⟩, unit_cons.2 ⟨by rw [norm_neg, hv], ul⟩, ?_, ?_⟩
        · simp only [List.length_cons] at ht len ⊢; omega
        · rw [e]; simp
  obtain ⟨t, ht⟩ := hm
  obtain ⟨l', h1, h2, h3⟩ := pad hu m um (max n 2 / 2 - t)
  exact ⟨l', by rw [h1]; omega, h2, xm.trans h3.symm⟩

/-- The families of `m` unit vectors. -/
def spheres (n m : ℕ) : Set (Fin m → E n) := Set.univ.pi fun _ => Metric.sphere 0 1

lemma word_continuous (m : ℕ) : Continuous fun w : Fin m → E n => word (List.ofFn w) := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp only [List.ofFn_succ, word_cons]
    have hι : Continuous (ι (negForm n)) := LinearMap.continuous_of_finiteDimensional _
    exact (hι.comp (continuous_apply 0)).mul
      (ih.comp (continuous_pi fun i => continuous_apply i.succ))

lemma word_mem {m : ℕ} (hm : Even m) {w : Fin m → E n} (hw : w ∈ spheres n m) :
    word (List.ofFn w) ∈ SpinGroup n := by
  refine ⟨_, by simpa using hm, fun v hv => ?_, rfl⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' w v).1 hv
  simpa using hw i trivial

lemma mem_spheres {l : List (E n)} (ul : Unit l) : l.get ∈ spheres n l.length :=
  fun i _ => by simpa using ul _ (l.get_mem i)

theorem spin_compact (hn : 1 ≤ n) : CompactSpace (SpinGroup n) := by
  apply isCompact_iff_compactSpace.1
  have h : (SpinGroup n : Set (C n)) =
      (fun w : Fin (2 * (max n 2 / 2)) → E n => word (List.ofFn w)) '' spheres n _ := by
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, ul, e⟩ := exact_length hn ⟨x, hx⟩
      rw [← hl]
      exact ⟨l.get, mem_spheres ul, (congrArg word (List.ofFn_get l)).trans e.symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact word_mem (even_two_mul _) hw
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_sphere _ _).image (word_continuous _)

lemma star_continuous : Continuous (star : C n → C n) :=
  linear_continuous (reverse.comp involute.toLinearMap)

/-- The inverse is continuous, so `Spin(n)` is a topological group. -/
instance : IsTopologicalGroup (SpinGroup n) where
  continuous_inv := (star_continuous.comp continuous_subtypeVal).subtype_mk _

theorem pi_continuous : Continuous (pi n) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h (x : SpinGroup n) : (toEuclideanLin.symm (act (x : C n)) : Matrix (Fin n) (Fin n) ℝ) i j =
      EuclideanSpace.proj i (proj n (x * ι (negForm n) (EuclideanSpace.single j 1) *
        star (x : C n))) := by
    rw [← act_apply]
    have k (M : Matrix (Fin n) (Fin n) ℝ) :
        toEuclideanLin M (EuclideanSpace.single j 1) i = M i j := by simp
    refine (k _).symm.trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp only [h]
  exact (EuclideanSpace.proj i).continuous.comp ((linear_continuous (proj n)).comp
    ((continuous_subtypeVal.mul continuous_const).mul
      (star_continuous.comp continuous_subtypeVal)))

/-- The group `{1, -1}` acts on `Spin(n)` by multiplication. -/
@[instance_reducible] def signAction (hn : 1 ≤ n) : MulAction ℤˣ (SpinGroup n) where
  smul s x := if s = 1 then x else negOne hn * x
  one_smul x := ite_eq_left rfl
  mul_smul s t x := by
    change (if s * t = 1 then x else negOne hn * x) =
      if s = 1 then (if t = 1 then x else negOne hn * x) else
        negOne hn * (if t = 1 then x else negOne hn * x)
    have sq : negOne hn * (negOne hn * x) = x := Subtype.ext (by simp [negOne])
    have ne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [sq, ne]

/-- The map `π` is the quotient by the sign: it is continuous and surjective from a compact space
to a Hausdorff space, its fibres are the pairs `{x, -x}`, and every point has a neighbourhood `W`
with `W ∩ -W = ∅`. -/
theorem pi_quotient (hn : 1 ≤ n) :
    @IsQuotientCoveringMap _ _ _ _ (pi n) ℤˣ _ (signAction hn) := by
  let act := signAction hn
  have compact := spin_compact hn
  have one (x : SpinGroup n) : (1 : ℤˣ) • x = x := one_smul _ x
  have neg (x : SpinGroup n) : ((-1 : ℤˣ) • x : SpinGroup n) = negOne hn * x := by
    change (if (-1 : ℤˣ) = 1 then x else negOne hn * x) = _
    rw [ite_eq_right (by decide)]
  refine { toIsQuotientMap := ?_, continuous_const_smul := ?_, apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
  · exact pi_continuous.isClosedMap.isQuotientMap pi_continuous pi_surjective
  · intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa only [one] using continuous_id'
    · simp only [neg]; exact continuous_const.mul continuous_id
  · intro x y
    rw [pi_eq_iff hn]
    constructor
    · rintro (h | h)
      · exact ⟨1, by rw [Subtype.ext h]; exact one y⟩
      · exact ⟨-1, (neg y).trans (Subtype.ext (by rw [h]; simp [negOne]))⟩
    · rintro ⟨s, h⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · left; rw [← h]; exact congrArg Subtype.val (one y)
      · right; rw [← h]; exact (congrArg Subtype.val (neg y)).trans (by simp [negOne])
  · intro x
    obtain ⟨U, V, oU, oV, hU, hV, dis⟩ := t2_separation (ne_neg x)
    refine ⟨{y | (y : C n) ∈ U ∧ -(y : C n) ∈ V}, ?_, fun s hs => ?_⟩
    · exact ((oU.preimage continuous_subtypeVal).inter
        (oV.preimage continuous_subtypeVal.neg)).mem_nhds ⟨hU, hV⟩
    · rcases Int.units_eq_one_or s with rfl | rfl
      · rfl
      · obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := hs
        have e : (((-1 : ℤˣ) • y : SpinGroup n) : C n) = -y := by rw [neg]; simp [negOne]
        exact absurd (e ▸ hz.1) (fun h => Set.disjoint_left.1 dis h hy.2)

theorem pi_covering (hn : 1 ≤ n) : IsCoveringMap (pi n) :=
  @Coverings.FreeQuotient.covering _ _ _ _ _ _ (signAction hn) _ (pi_quotient hn)

/-- Two sheets. -/
theorem fibre_card (hn : 1 ≤ n) (g : SO n) : (pi n ⁻¹' {g}).ncard = 2 := by
  obtain ⟨x, rfl⟩ := pi_surjective g
  rw [Set.ncard_eq_two]
  refine ⟨x, negOne hn * x, fun h => ne_neg x ?_, ?_⟩
  · exact (congrArg Subtype.val h).trans (by simp [negOne])
  · ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, pi_eq_iff hn,
      Subtype.ext_iff]
    simp [negOne]

/-! ### Step 6: paths -/

/-- Move all factors to `e_1` along paths in the sphere. -/
lemma move (hn : 2 ≤ n) {u : E n} (hu : ‖u‖ = 1) (l : List (E n)) (hl : Even l.length)
    (ul : Unit l) : JoinedIn (SpinGroup n : Set (C n)) (word l)
      (word (List.replicate l.length u)) := by
  have sp : IsPathConnected (Metric.sphere (0 : E n) 1) :=
    isPathConnected_sphere (by rw [rank_eq_card_basis (stdBasis n)]; simpa using (show 1 < n from hn)) 0 zero_le_one
  have ps : IsPathConnected (spheres n l.length) := IsPathConnected.pi fun _ => sp
  have im := ps.image (word_continuous (n := n) l.length)
  refine (im.joinedIn _ ⟨l.get, mem_spheres ul, by simp⟩ _
    ⟨fun _ => u, fun _ _ => by simpa using hu, by simp⟩).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact word_mem hl hw

/-- The elements `cos t + sin t e_1 e_2` join `1` to `-1`. -/
lemma half_circle (hn : 2 ≤ n) : JoinedIn (SpinGroup n : Set (C n)) 1 (-1) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let v (t : ℝ) : E n := -Real.cos t • EuclideanSpace.single i 1 + Real.sin t • EuclideanSpace.single j 1
  have hv (t : ℝ) : ‖v t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, @norm_add_sq_real, inner_smul_left,
      inner_smul_right, single_inner hij, norm_smul, norm_smul]
    simp
  let c (t : ℝ) : C n := Real.cos t • 1 + Real.sin t • (e i * e j)
  have hc (t : ℝ) : c t = word [EuclideanSpace.single i 1, v t] := by
    simp only [word_cons, word_nil, mul_one, v, map_add, map_smul, mul_add, mul_smul_comm, c]
    change _ = -Real.cos t • (e i * e i) + Real.sin t • (e i * e j)
    rw [e_sq]; simp
  have cc : Continuous c := by simp only [c]; fun_prop
  have im := ((convex_Icc 0 Real.pi).isPathConnected ⟨0, by simp [Real.pi_pos.le]⟩).image cc
  refine (im.joinedIn _ ⟨0, by simp [Real.pi_pos.le], by simp [c]⟩ _
    ⟨Real.pi, by simp [Real.pi_pos.le], by simp [c]⟩).mono ?_
  rintro _ ⟨t, -, rfl⟩
  exact ⟨_, by simp, by simp [Unit, hv], hc t⟩

theorem spin_paths (hn : 2 ≤ n) : PathConnectedSpace (SpinGroup n) := by
  apply isPathConnected_iff_pathConnectedSpace.1
  refine ⟨1, (SpinGroup n).one_mem, ?_⟩
  rintro x ⟨l, hl, ul, rfl⟩
  let u : E n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  refine JoinedIn.trans ?_ (move hn hu l hl ul).symm
  -- `e_1^{2k} = ±1`
  obtain ⟨k, hk⟩ := hl
  have p : word (List.replicate l.length u) = (-1 : C n) ^ k := by
    rw [hk, ← two_mul, word, List.map_replicate, List.prod_replicate, pow_mul, sq, unit_sq hu]
  rw [p]
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow]; exact JoinedIn.refl (SpinGroup n).one_mem
  · rw [h.neg_one_pow]; exact half_circle hn

/-- For `n = 1` the group is `{1, -1}`, and `SO(1)` is trivial. -/
theorem spin_one : (SpinGroup 1 : Set (C 1)) = {1, -1} ∧ ∀ g : SO 1, g = 1 := by
  have triv (g : SO 1) : g = 1 := by
    have d := (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2
    apply Subtype.ext
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa using d
  refine ⟨?_, triv⟩
  ext x
  constructor
  · intro hx; exact pi_ker ⟨x, hx⟩ (triv _)
  · rintro (rfl | rfl)
    · exact (SpinGroup 1).one_mem
    · exact neg_one_mem le_rfl

/-- ring.clifford.spin.proof. `SpinGroup n` is the set of the products of an even number of unit
vectors in `C_n`, with the usual topology of `C_n ≅ ℝ^(2ⁿ)`, and `n ≥ 1`.
(a) The set is a group with the inverses of `C_n`, and `x v x⁻¹ = π(x) v` with `π(x)` in `SO(n)`.
(b) `π` is a surjective homomorphism with the kernel `{1, -1}`.
(c) The group is compact, and `π` is a covering with two sheets.
(d) For `n ≥ 2` it is path connected.
The case `n = 1` is described at the end. -/
theorem spin (n : ℕ) (hn : 1 ≤ n) :
    ((∀ x : C n, x ∈ SpinGroup n ↔
        ∃ l : List (E n), Even l.length ∧ (∀ v ∈ l, ‖v‖ = 1) ∧ x = (l.map (ι (negForm n))).prod) ∧
      (∀ x : SpinGroup n, ((x⁻¹ : SpinGroup n) : C n) * x = 1 ∧ (x : C n) * (x⁻¹ : SpinGroup n) = 1) ∧
      (∀ (x : SpinGroup n) (v : E n),
        ι (negForm n) (toEuclideanLin (pi n x : Matrix (Fin n) (Fin n) ℝ) v) =
          x * ι (negForm n) v * ((x⁻¹ : SpinGroup n) : C n))) ∧
    (Function.Surjective (pi n) ∧
      ∀ x : SpinGroup n, x ∈ (pi n).ker ↔ (x : C n) = 1 ∨ (x : C n) = -1) ∧
    (CompactSpace (SpinGroup n) ∧ IsCoveringMap (pi n) ∧ ∀ g, (pi n ⁻¹' {g}).ncard = 2) ∧
    (2 ≤ n → PathConnectedSpace (SpinGroup n)) ∧
    (n = 1 → (∀ x : C n, x ∈ SpinGroup n ↔ x = 1 ∨ x = -1) ∧ ∀ g : SO n, g = 1) := by
  refine ⟨⟨fun x => Iff.rfl, fun x => ⟨star_mul_self x.2, mul_star_self x.2⟩, pi_apply⟩,
    ⟨pi_surjective, fun x => ?_⟩, ⟨spin_compact hn, pi_covering hn, fibre_card hn⟩, spin_paths, ?_⟩
  · rw [MonoidHom.mem_ker, ker_eq hn, Subtype.ext_iff, Subtype.ext_iff]; rfl
  · rintro rfl
    exact ⟨fun x => Set.ext_iff.1 spin_one.1 x, spin_one.2⟩

end
end Arche.Lessons.CliffordAlgebras.Spin
