import Arche.Lessons.MissingAlgebra.Descent.Jacobson
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.FieldTheory.PrimitiveElement

/-! The field `L = k(x, y)` over `K = k(x², y²)` in characteristic two. -/

open Module MvPolynomial

namespace Arche.Lessons.MissingAlgebra.Descent.EgTwoVariables

open Derivations Jacobson

/-- A derivation of a domain with values in its field of fractions extends to this field: the ring
homomorphism `a ↦ a + d(a) ε` sends nonzero elements to units. -/
theorem extend_derivation {k A L : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L]
    [Algebra A L] [IsFractionRing A L] [Algebra k L] [IsScalarTower k A L] (d : Derivation k A L) :
    ∃ D : Derivation k L L, ∀ a, D (algebraMap A L a) = d a := by
  let f : A →+* TrivSqZeroExt L L :=
    { toFun := fun a => (algebraMap A L a, d a)
      map_one' := TrivSqZeroExt.ext (map_one _) d.map_one_eq_zero
      map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero d)
      map_add' := fun a b => TrivSqZeroExt.ext (map_add _ _ _) (map_add d _ _)
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul _ _ _) (by
        change d (a * b) = algebraMap A L a • d b + MulOpposite.op (algebraMap A L b) • d a
        rw [d.leibniz, op_smul_eq_smul, algebraMap_smul, algebraMap_smul]) }
  have hf : ∀ y : nonZeroDivisors A, IsUnit (f y) := fun y => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact isUnit_iff_ne_zero.2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2)
  let g : L →+* TrivSqZeroExt L L := IsLocalization.lift hf
  have hg : ∀ a, g (algebraMap A L a) = f a := IsLocalization.lift_eq hf
  have hfst : ∀ z, (g z).fst = z := fun z => by
    have : (TrivSqZeroExt.fstHom L L L).toRingHom.comp g = RingHom.id L :=
      IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
        change (g (algebraMap A L a)).fst = _
        rw [hg]; rfl)
    exact RingHom.congr_fun this z
  have hmul : ∀ a b, (g (a * b)).snd = a • (g b).snd + b • (g a).snd := fun a b => by
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul]
  have hk : ∀ c : k, (g (algebraMap k L c)).snd = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k A L, hg]
    exact d.map_algebraMap c
  exact ⟨Derivation.mk' { toFun := fun z => (g z).snd
                          map_add' := fun a b => by rw [map_add]; rfl
                          map_smul' := fun c z => by
                            rw [Algebra.smul_def, hmul, hk, smul_zero, add_zero, algebraMap_smul]
                            rfl } hmul,
    fun a => by change (g (algebraMap A L a)).snd = _; rw [hg]; rfl⟩

variable (k : Type*) [Field k]

/-- The field of rational functions in two variables. -/
abbrev L := FractionRing (MvPolynomial (Fin 2) k)

/-- The variables. -/
noncomputable def x : L k := algebraMap (MvPolynomial (Fin 2) k) (L k) (X 0)
noncomputable def y : L k := algebraMap (MvPolynomial (Fin 2) k) (L k) (X 1)

/-- The field `k(x², y²)`. -/
noncomputable def K : IntermediateField k (L k) := IntermediateField.adjoin k {x k ^ 2, y k ^ 2}

/-- The partial derivatives over `k`. -/
theorem exists_partial (i : Fin 2) : ∃ D : Derivation k (L k) (L k),
    ∀ f : MvPolynomial (Fin 2) k, D (algebraMap _ _ f) = algebraMap _ _ (pderiv i f) := by
  classical
  obtain ⟨D, hD⟩ := extend_derivation (L := L k)
    ((Algebra.linearMap (MvPolynomial (Fin 2) k) (L k)).compDer (pderiv i))
  exact ⟨D, hD⟩

theorem mem_of_poly {F : IntermediateField k (L k)} (hx : x k ∈ F) (hy : y k ∈ F) (z : L k) : z ∈ F := by
  have hp : ∀ f : MvPolynomial (Fin 2) k, algebraMap _ (L k) f ∈ F := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact F.algebraMap_mem c
    | add f g hf hg => rw [map_add]; exact F.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      refine F.mul_mem hf ?_
      fin_cases i
      · exact hx
      · exact hy
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) k) z
  exact F.div_mem (hp a) (hp b)

variable [CharP k 2]

instance charL : CharP (L k) 2 := charP_of_injective_algebraMap (algebraMap k (L k)).injective 2

/-- `L² ⊆ K`. -/
theorem powers : Powers (K k) (L k) 2 := by
  have hx : x k ^ 2 ∈ K k := IntermediateField.subset_adjoin _ _ (by simp)
  have hy : y k ^ 2 ∈ K k := IntermediateField.subset_adjoin _ _ (by simp)
  have hp : ∀ f : MvPolynomial (Fin 2) k, (algebraMap _ (L k) f) ^ 2 ∈ K k := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact pow_mem ((K k).algebraMap_mem c) 2
    | add f g hf hg => rw [map_add, add_pow_char]; exact add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul, mul_pow]
      refine mul_mem hf ?_
      fin_cases i
      · exact hx
      · exact hy
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) k) z
  exact ⟨⟨_, div_mem (hp a) (hp b)⟩, (div_pow _ _ _).symm⟩

/-- If every element of `k` is a square, then `K = L²`. -/
theorem eq_squares (h : ∀ c : k, ∃ d, d ^ 2 = c) (z : L k) : z ∈ K k ↔ ∃ w, w ^ 2 = z := by
  let S : IntermediateField k (L k) :=
    { carrier := {z | ∃ w, w ^ 2 = z}
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, mul_pow _ _ _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_pow_char _ _ _⟩
      algebraMap_mem' := fun c => by
        obtain ⟨d, rfl⟩ := h c
        exact ⟨algebraMap k (L k) d, (map_pow _ _ _).symm⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, inv_pow _ _⟩ }
  constructor
  · intro hz
    have : K k ≤ S := IntermediateField.adjoin_le_iff.2 (by
      rintro _ (rfl | rfl)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩)
    exact this hz
  · rintro ⟨w, rfl⟩
    obtain ⟨m, hm⟩ := powers k w
    exact hm ▸ m.2

/-- The partial derivatives over `K`. -/
theorem exists_partial' (i : Fin 2) : ∃ D : Derivation (K k) (L k) (L k),
    ∀ f : MvPolynomial (Fin 2) k, D (algebraMap _ _ f) = algebraMap _ _ (pderiv i f) := by
  obtain ⟨D, hD⟩ := exists_partial k i
  have hsq : ∀ z, D (z ^ 2) = 0 := fun z => by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (L k), CharP.cast_eq_zero, zero_smul]
  have hK : D ∈ der (K k) := fun z hz => by
    have : K k ≤ constants {D} := IntermediateField.adjoin_le_iff.2 (by
      rintro _ (rfl | rfl) E rfl
      · exact hsq _
      · exact hsq _)
    exact this hz D rfl
  obtain ⟨E, hE⟩ := (derEquiv (K k)).surjective ⟨D, hK⟩
  exact ⟨E, fun f => (DFunLike.congr_fun (congrArg Subtype.val hE) _).trans (hD f)⟩

noncomputable def dx : Derivation (K k) (L k) (L k) := (exists_partial' k 0).choose
noncomputable def dy : Derivation (K k) (L k) (L k) := (exists_partial' k 1).choose

theorem dx_poly (f : MvPolynomial (Fin 2) k) :
    dx k (algebraMap _ _ f) = algebraMap _ _ (pderiv 0 f) := (exists_partial' k 0).choose_spec f
theorem dy_poly (f : MvPolynomial (Fin 2) k) :
    dy k (algebraMap _ _ f) = algebraMap _ _ (pderiv 1 f) := (exists_partial' k 1).choose_spec f

@[simp] theorem dx_x : dx k (x k) = 1 := by rw [x, dx_poly, pderiv_X_self, map_one]
@[simp] theorem dx_y : dx k (y k) = 0 := by rw [y, dx_poly, pderiv_X_of_ne (by decide), map_zero]
@[simp] theorem dy_x : dy k (x k) = 0 := by rw [x, dy_poly, pderiv_X_of_ne (by decide), map_zero]
@[simp] theorem dy_y : dy k (y k) = 1 := by rw [y, dy_poly, pderiv_X_self, map_one]

/-- The products `1, x, y, xy` are a basis of `L` over `K`. -/
theorem gen : Gen (K k) 2 ![x k, y k] := by
  have hx : x k ∉ Set.range (algebraMap (K k) (L k)) := by
    rintro ⟨m, hm⟩
    have := (dx k).map_algebraMap m
    rw [hm, dx_x] at this
    exact one_ne_zero this
  obtain ⟨b, hb⟩ := power_basis (powers k) hx
  let F := IntermediateField.adjoin (K k) {x k}
  have hy : y k ∉ Set.range (algebraMap F (L k)) := by
    rintro ⟨m, hm⟩
    have hF : F ≤ constants {dy k} := IntermediateField.adjoin_le_iff.2 (by
      rintro _ rfl E rfl
      exact dy_x k)
    have := hF m.2 (dy k) rfl
    rw [show ((m : F) : L k) = y k from hm, dy_y] at this
    exact one_ne_zero this
  obtain ⟨c, hc⟩ := power_basis ((powers k).up F) hy
  have htop : IntermediateField.adjoin F {y k} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let E := ((IntermediateField.adjoin F {y k}).restrictScalars (K k)).restrictScalars k
    have hxE : x k ∈ E := (IntermediateField.adjoin F {y k}).algebraMap_mem
      (IntermediateField.AdjoinSimple.gen (K k) (x k))
    have hyE : y k ∈ E := IntermediateField.mem_adjoin_simple_self F (y k)
    exact mem_of_poly k (F := E) hxE hyE z
  let e : IntermediateField.adjoin F {y k} ≃ₗ[F] L k :=
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  have hG : Gen F 2 ![y k] := by
    refine ⟨(c.map e).reindex (Equiv.funUnique (Fin 1) (Fin 2)).symm, fun j => ?_⟩
    rw [Basis.reindex_apply, Basis.map_apply, hc]
    simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one]
    rfl
  exact combine (F := F) b hb hG

instance finite : FiniteDimensional (K k) (L k) := by
  obtain ⟨b, -⟩ := gen k
  exact b.finiteDimensional_of_finite

theorem degree_four : finrank (K k) (L k) = 4 := by
  obtain ⟨b, -⟩ := gen k
  rw [finrank_eq_card_basis b]
  rfl

variable {k}

/-- A derivation is determined by its values at `x` and `y`. -/
theorem der_ext {D E : Derivation (K k) (L k) (L k)} (hx : D (x k) = E (x k))
    (hy : D (y k) = E (y k)) : D = E :=
  (values (powers k) (gen k)).injective (funext fun i => by
    fin_cases i
    · exact hx
    · exact hy)

theorem der_eq (D : Derivation (K k) (L k) (L k)) : D = D (x k) • dx k + D (y k) • dy k :=
  der_ext (by simp) (by simp)

theorem square_x : pth 2 (dx k) = 0 := der_ext (by simp) (by simp)
theorem square_y : pth 2 (dy k) = 0 := der_ext (by simp) (by simp)

/-- The line through `D`. -/
noncomputable abbrev line (D : Derivation (K k) (L k) (L k)) : Submodule (L k) (Derivation (K k) (L k) (L k)) :=
  Submodule.span (L k) {D}

variable (k) in
/-- The derivation `∂_x + c ∂_y`. -/
noncomputable def slope (c : L k) : Derivation (K k) (L k) (L k) := dx k + c • dy k

@[simp] theorem slope_x (c : L k) : slope k c (x k) = 1 := by simp [slope]
@[simp] theorem slope_y (c : L k) : slope k c (y k) = c := by simp [slope]
theorem slope_apply (c z : L k) : slope k c z = dx k z + c * dy k z := by simp [slope]

theorem slope_ne (c : L k) : slope k c ≠ 0 := fun h => by
  have := slope_x c
  rw [h] at this
  exact zero_ne_one this

omit [Field k] [CharP k 2] in
theorem span_of_finrank_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : Submodule F V) (hg : finrank F g = 1) : ∃ D, D ≠ 0 ∧ g = Submodule.span F {D} := by
  obtain ⟨D, hD, hs⟩ := finrank_eq_one_iff'.1 hg
  refine ⟨D.1, fun h => hD (Subtype.ext h), le_antisymm (fun E hE => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 D.2)⟩
  obtain ⟨c, hc⟩ := hs ⟨E, hE⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- Every line is spanned by `∂_x + c ∂_y` or by `∂_y`. -/
theorem lines (g : Submodule (L k) (Derivation (K k) (L k) (L k))) (hg : finrank (L k) g = 1) :
    (∃ c, g = line (slope k c)) ∨ g = line (dy k) := by
  obtain ⟨D, hD0, hline⟩ := span_of_finrank_one g hg
  by_cases h : D (x k) = 0
  · right
    have hy : D (y k) ≠ 0 := fun hy => hD0 (der_ext h hy)
    have he : D = D (y k) • dy k := der_ext (by simp [h]) (by simp)
    rw [hline, he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hy) _
  · left
    refine ⟨D (y k) / D (x k), ?_⟩
    have he : D = D (x k) • slope k (D (y k) / D (x k)) :=
      der_ext (by simp) (by simp; field_simp)
    rw [hline]
    conv_lhs => rw [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 h) _

omit [CharP k 2] in
/-- The commutator on a line. -/
theorem comm_line (D : Derivation (K k) (L k) (L k)) (a b : L k) :
    comm (a • D) (b • D) = (a * D b - b * D a) • D := Derivation.ext fun z => by
  simp only [comm_apply, smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- The square on a line. -/
theorem square_line (D : Derivation (K k) (L k) (L k)) (a : L k) :
    pth 2 (a • D) = a ^ 2 • pth 2 D + (a * D a) • D := Derivation.ext fun z => by
  simp only [pth_apply, add_apply, smul_apply, smul_eq_mul, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id, Derivation.leibniz]
  ring

/-- A line is restricted exactly if it contains the square of its generator. -/
theorem restricted_line (D : Derivation (K k) (L k) (L k)) :
    Restricted 2 (line D) ↔ pth 2 D ∈ line D := by
  constructor
  · exact fun h => h.2 D (Submodule.mem_span_singleton_self D)
  · intro h
    refine ⟨fun E hE F hF => ?_, fun E hE => ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hE
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hF
      rw [comm_line]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self D)
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hE
      rw [square_line]
      exact add_mem (Submodule.smul_mem _ _ h)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self D))

theorem square_slope_x (c : L k) : pth 2 (slope k c) (x k) = 0 := by simp
theorem square_slope_y (c : L k) : pth 2 (slope k c) (y k) = slope k c c := by simp

/-- The condition on `c`. -/
theorem condition (c : L k) :
    Restricted 2 (line (slope k c)) ↔ dx k c + c * dy k c = 0 := by
  rw [restricted_line, ← slope_apply]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have ha0 : a = 0 := by
      have := congrArg (fun E : Derivation (K k) (L k) (L k) => E (x k)) ha
      simpa using this
    rw [← square_slope_y, ← ha, ha0, zero_smul]; rfl
  · intro h
    have : pth 2 (slope k c) = 0 := der_ext (square_slope_x c) ((square_slope_y c).trans h)
    rw [this]
    exact Submodule.zero_mem _

omit [CharP k 2] in
theorem const (D : Derivation (K k) (L k) (L k)) (c : K k) : D (c : L k) = 0 := D.map_algebraMap c

theorem restricted_const (c : K k) : Restricted 2 (line (slope k (c : L k))) := by
  rw [condition, const, const, mul_zero, add_zero]

theorem adjoin_le_constants (c : K k) : IntermediateField.adjoin (K k) {y k + (c : L k) * x k} ≤
    constants (line (slope k (c : L k)) : Set (Derivation (K k) (L k) (L k))) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ rfl D hD
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hD
  rw [smul_apply, map_add, Derivation.leibniz, const, slope_x, slope_y]
  simp [CharTwo.add_self_eq_zero]

theorem not_mem (c : K k) : y k + (c : L k) * x k ∉ Set.range (algebraMap (K k) (L k)) := by
  rintro ⟨m, hm⟩
  have := const (dy k) m
  rw [show (m : L k) = _ from hm, map_add, Derivation.leibniz, const, dy_x, dy_y] at this
  simp at this

theorem finrank_adjoin (c : K k) :
    finrank (IntermediateField.adjoin (K k) {y k + (c : L k) * x k}) (L k) = 2 := by
  obtain ⟨b, -⟩ := power_basis (powers k) (not_mem c)
  have h1 := finrank_mul_finrank (K k) (IntermediateField.adjoin (K k) {y k + (c : L k) * x k}) (L k)
  rw [finrank_eq_card_basis b, Fintype.card_fin, degree_four] at h1
  omega

theorem finrank_line (c : L k) : finrank (L k) (line (slope k c)) = 1 :=
  finrank_span_singleton (slope_ne c)

theorem finrank_constants (c : K k) :
    finrank (constants (line (slope k (c : L k)) : Set (Derivation (K k) (L k) (L k)))) (L k) = 2 := by
  rw [degree (restricted_const c), finrank_line, pow_one]

/-- The field of constants for `c ∈ K` is `K(y + cx)`. -/
theorem constants_const (c : K k) :
    constants (line (slope k (c : L k)) : Set (Derivation (K k) (L k) (L k))) =
      IntermediateField.adjoin (K k) {y k + (c : L k) * x k} :=
  (IntermediateField.eq_of_le_of_finrank_eq' (adjoin_le_constants c)
    ((finrank_adjoin c).trans (finrank_constants c).symm)).symm

/-- Different `c` give different lines. -/
theorem slope_injective {c d : L k} (h : line (slope k c) = line (slope k d)) : c = d := by
  have : slope k c ∈ line (slope k d) := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
  have h1 := congrArg (fun E : Derivation (K k) (L k) (L k) => E (x k)) ha
  have h2 := congrArg (fun E : Derivation (K k) (L k) (L k) => E (y k)) ha
  simp only [smul_apply, slope_x, slope_y, smul_eq_mul, mul_one] at h1 h2
  rw [← h2, h1, one_mul]

variable (k) in
theorem infinite_K : Infinite (K k) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have : Finite (L k) := Module.finite_of_finite (K k)
  exact not_finite_iff_infinite.2
    (Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (Fin 2) k) (L k))) this

variable (k) in
/-- There are infinitely many fields between `K` and `L`. -/
theorem infinite_fields : Infinite (IntermediateField (K k) (L k)) :=
  haveI := infinite_K k
  Infinite.of_injective
    (fun c : K k => constants (line (slope k (c : L k)) : Set (Derivation (K k) (L k) (L k))))
    fun c d h => Subtype.ext (slope_injective (by
      rw [← der_constants (powers k) (restricted_const c),
        ← der_constants (powers k) (restricted_const d)]
      exact congrArg der h))

variable (k) in
/-- `L/K` is not generated by one element. -/
theorem not_simple : ¬ ∃ z : L k, IntermediateField.adjoin (K k) {z} = ⊤ := fun h => by
  have := (Field.exists_primitive_element_iff_finite_intermediateField (K k) (L k)).1
    ⟨inferInstance, h⟩
  exact not_finite_iff_infinite.2 (infinite_fields k) this

variable (k) in
/-- The case `c = x`. -/
theorem slope_var : slope k (x k) (x k) ≠ 0 ∧ pth 2 (slope k (x k)) = dy k ∧
    constants (line (slope k (x k)) : Set (Derivation (K k) (L k) (L k))) = ⊥ ∧
    ∀ M : IntermediateField (K k) (L k), der M ≠ line (slope k (x k)) := by
  have hsq : pth 2 (slope k (x k)) = dy k := der_ext (by simp) (by simp)
  refine ⟨by simp, hsq, ?_, fun M hM => ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    have h1 : slope k (x k) z = 0 := hz _ (Submodule.mem_span_singleton_self _)
    have h2 : dy k z = 0 := by
      rw [← hsq, pth_apply]
      change slope k (x k) (slope k (x k) z) = 0
      rw [h1, map_zero]
    have h3 : dx k z = 0 := by simpa [slope_apply, h2] using h1
    exact IntermediateField.mem_bot.2 ((zeros (powers k) z).1 fun D => by
      rw [der_eq D]; simp [h2, h3])
  · have := (condition (x k)).1 (hM ▸ restricted_der M)
    simp at this

variable (k) in
/-- `fld.inseparable.eg-two-variables`. The degree and the basis `1, x, y, xy`, the derivations, the
lines and the condition on `c`, and the solutions. -/
theorem egTwoVariables :
    ((∀ c : k, ∃ d, d ^ 2 = c) → ∀ z, z ∈ K k ↔ ∃ w, w ^ 2 = z) ∧
    (∀ z : L k, z ^ 2 ∈ K k) ∧ finrank (K k) (L k) = 4 ∧
    (∃ b : Basis (Fin 2 → Fin 2) (K k) (L k), ∀ i, b i = x k ^ (i 0 : ℕ) * y k ^ (i 1 : ℕ)) ∧
    (∃ b : Basis (Fin 2) (L k) (Derivation (K k) (L k) (L k)), b 0 = dx k ∧ b 1 = dy k) ∧
    pth 2 (dx k) = 0 ∧ pth 2 (dy k) = 0 ∧
    (∀ g : Submodule (L k) (Derivation (K k) (L k) (L k)), finrank (L k) g = 1 →
      (∃ c, g = line (slope k c)) ∨ g = line (dy k)) ∧
    (∀ (D : Derivation (K k) (L k) (L k)) (a b : L k),
      comm (a • D) (b • D) = (a * D b - b * D a) • D ∧
      pth 2 (a • D) = a ^ 2 • pth 2 D + (a * D a) • D ∧
      (Restricted 2 (line D) ↔ pth 2 D ∈ line D)) ∧
    (∀ c : L k, pth 2 (slope k c) (x k) = 0 ∧ pth 2 (slope k c) (y k) = slope k c c ∧
      (Restricted 2 (line (slope k c)) ↔ dx k c + c * dy k c = 0)) ∧
    (∀ c : K k, Restricted 2 (line (slope k (c : L k))) ∧
      constants (line (slope k (c : L k)) : Set (Derivation (K k) (L k) (L k))) =
        IntermediateField.adjoin (K k) {y k + (c : L k) * x k}) ∧
    (∀ c d : L k, line (slope k c) = line (slope k d) → c = d) ∧
    Infinite (IntermediateField (K k) (L k)) ∧
    (¬ ∃ z : L k, IntermediateField.adjoin (K k) {z} = ⊤) ∧
    slope k (x k) (x k) ≠ 0 ∧ pth 2 (slope k (x k)) = dy k ∧
    constants (line (slope k (x k)) : Set (Derivation (K k) (L k) (L k))) = ⊥ ∧
    ∀ M : IntermediateField (K k) (L k), der M ≠ line (slope k (x k)) := by
  refine ⟨eq_squares k, fun z => ?_, degree_four k, ?_, ?_, square_x, square_y, lines,
    fun D a b => ⟨comm_line D a b, square_line D a, restricted_line D⟩,
    fun c => ⟨square_slope_x c, square_slope_y c, condition c⟩,
    fun c => ⟨restricted_const c, constants_const c⟩, fun _ _ => slope_injective,
    infinite_fields k, not_simple k, slope_var k⟩
  · obtain ⟨m, hm⟩ := powers k z
    exact hm ▸ m.2
  · obtain ⟨b, hb⟩ := gen k
    exact ⟨b, fun i => by rw [hb, Fin.prod_univ_two]; rfl⟩
  · refine ⟨Basis.ofEquivFun (values (powers k) (gen k)), ?_, ?_⟩
    · rw [Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
      funext i
      fin_cases i
      · exact (dx_x k).symm
      · exact (dx_y k).symm
    · rw [Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
      funext i
      fin_cases i
      · exact (dy_x k).symm
      · exact (dy_y k).symm

end Arche.Lessons.MissingAlgebra.Descent.EgTwoVariables
