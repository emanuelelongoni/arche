import Arche.Lessons.Schemes.Nilpotent
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The tangent spaces of the cusp `y² = x³`, for the atom `x.geo.schemes.cusp.solution`.
-/

namespace Arche.Lessons.Schemes.Cusp

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing SharedB DualNumber TrivSqZeroExt
open Nilpotent

universe u

section Coordinates

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] (ev : A →ₐ[K] K)

/-- `Spec A` as a scheme over `K`. -/
noncomputable abbrev overK (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))

/-- The point of `Spec A` that belongs to a ring map `A → K` over `K`. -/
noncomputable def point : Spec (.of A) :=
  Spec.map (CommRingCat.ofHom ev.toRingHom) (closedPoint K)

theorem mem_point (a : A) : a ∈ (point ev).asIdeal ↔ ev a = 0 := by
  change ev a ∈ maximalIdeal K ↔ _
  rw [maximalIdeal_eq_bot]; rfl

/-- The germ of `a ∈ A` at the point. -/
noncomputable def germ : A →+* (Spec (.of A)).presheaf.stalk (point ev) :=
  (Functor.sharp (𝟙 (Spec (.of A))) ≫
    (Spec (.of A)).presheaf.germ ⊤ (point ev) trivial).hom

theorem germ_isUnit_iff (a : A) : IsUnit (germ ev a) ↔ ev a ≠ 0 :=
  (Functor.isUnit_germ_iff (𝟙 (Spec (.of A))) a (point ev)).trans (mem_point ev a).not

theorem germ_algebraMap (c : K) : germ ev (algebraMap K A c) =
    (Functor.sharp (overK K A) ≫ (Spec (.of A)).presheaf.germ ⊤ (point ev) trivial).hom c := by
  rw [Functor.sharp_specMap]
  unfold germ
  rw [Functor.sharp_id]; rfl

theorem residue_germ (a : A) :
    let _ := stalkAlgebra (overK K A) (point ev)
    algebraMap K (ResidueField ((Spec (.of A)).presheaf.stalk (point ev))) (ev a) =
      residue _ (germ ev a) := by
  let _ := stalkAlgebra (overK K A) (point ev)
  have h : germ ev (a - algebraMap K A (ev a)) ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, germ_isUnit_iff, not_not]; simp
  rw [← residue_eq_zero_iff, map_sub, map_sub, sub_eq_zero, germ_algebraMap] at h
  exact h.symm

/-- The point is rational over `K`. -/
theorem rational : Rational (overK K A) (point ev) := by
  let _ := stalkAlgebra (overK K A) (point ev)
  refine ⟨(algebraMap K _).injective, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective z
  -- `z = a / s` with `s` not in the prime ideal
  obtain ⟨a, s, hs, e⟩ : ∃ a s : A, ev s ≠ 0 ∧ z * germ ev s = germ ev a := by
    let _ : Algebra Γ(Spec (.of A), ⊤) ((Spec (.of A)).presheaf.stalk (point ev)) :=
      ((Spec (.of A)).presheaf.germ ⊤ (point ev) trivial).hom.toAlgebra
    have := (isAffineOpen_top (Spec (.of A))).isLocalization_stalk ⟨point ev, trivial⟩
    obtain ⟨a, s, e⟩ := IsLocalization.exists_mk'_eq
      ((isAffineOpen_top (Spec (.of A))).primeIdealOf ⟨point ev, trivial⟩).asIdeal.primeCompl z
    have back (b : Γ(Spec (.of A), ⊤)) : germ ev (globalSections (.of A) b) =
        algebraMap Γ(Spec (.of A), ⊤) ((Spec (.of A)).presheaf.stalk (point ev)) b := by
      unfold germ
      rw [Functor.sharp_id]
      exact congrArg ((Spec (.of A)).presheaf.germ ⊤ (point ev) trivial)
        ((globalSections (.of A)).symm_apply_apply b)
    refine ⟨globalSections _ a, globalSections _ (s : Γ(Spec (.of A), ⊤)), ?_, ?_⟩
    · rw [← germ_isUnit_iff, back]
      exact IsLocalization.map_units _ s
    · rw [back, back, ← e]
      exact IsLocalization.mk'_spec _ a s
  refine ⟨ev a / ev s, ?_⟩
  have e := congrArg (residue _) e
  rw [map_mul, ← residue_germ, ← residue_germ] at e
  rw [map_div₀, ← e]
  exact mul_div_cancel_right₀ _ ((map_ne_zero (algebraMap K _)).mpr hs)

/-- The linear map `ℓ` is applied to the class of `a - a(P)`. -/
noncomputable def cl (a : A) :
    (maximalIdeal ((Spec (.of A)).presheaf.stalk (point ev))).Cotangent :=
  let _ := stalkAlgebra (overK K A) (point ev)
  cls (rational ev) (germ ev a)

/-- The value of a tangent vector on `a ∈ A`, by the formula of `geo.schemes.nilpotent` (b). -/
theorem value_on (F : TangentVector (overK K A) (point ev)) (a : A) :
    ((Functor.sharp F.1 ≫ (Scheme.ΓSpecIso (.of K[ε])).hom).hom a : K[ε]) =
      (inl (ev a) : K[ε]) + (inr (tangent _ _ (rational ev) F (cl ev a)) : K[ε]) := by
  let _ := stalkAlgebra (overK K A) (point ev)
  have h := tangent_formula _ _ (rational ev) F (germ ev a)
  have v : value (rational ev) (germ ev a) = ev a :=
    (rational ev).1 ((value_spec _ _).trans (residue_germ ev a).symm)
  rw [v] at h
  refine Eq.trans ?_ h
  have g := stalkTo_germ F.1 F.2.2 ⊤ trivial le_top
  have g := congr($g (Functor.sharp (𝟙 (Spec (.of A))) a))
  refine Eq.trans ?_ g.symm
  rw [Functor.sharp_id]
  exact congr((Scheme.ΓSpecIso (.of K[ε])).hom $(congr($(F.1.appLE_eq_app (U := ⊤)) _))).symm

/-- A linear map gives a map of `K`-algebras `A → K[ε]`. -/
theorem to_dual (l : TangentSpace (overK K A) (point ev)) :
    ∃ φ : A →ₐ[K] K[ε], ∀ a, φ a = (inl (ev a) : K[ε]) + (inr (l (cl ev a)) : K[ε]) := by
  obtain ⟨F, rfl⟩ := (tangent _ _ (rational ev)).surjective l
  refine ⟨{ (Functor.sharp F.1 ≫ (Scheme.ΓSpecIso (.of K[ε])).hom).hom with
    commutes' := fun c => ?_ }, value_on ev F⟩
  let _ := stalkAlgebra (overK K A) (point ev)
  have zero : cl ev (algebraMap K A c) = 0 := by
    unfold cl
    rw [germ_algebraMap]
    exact cls_algebraMap (rational ev) c
  refine (value_on ev F (algebraMap K A c)).trans ?_
  rw [zero, map_zero, AlgHom.commutes, inr_zero, add_zero]; rfl

/-- A map of `K`-algebras `A → K[ε]` over the point gives a linear map. -/
theorem of_dual (φ : A →ₐ[K] K[ε]) (h : ∀ a, (φ a).fst = ev a) :
    ∃ l : TangentSpace (overK K A) (point ev),
      ∀ a, φ a = (inl (ev a) : K[ε]) + (inr (l (cl ev a)) : K[ε]) := by
  let G : Spec (.of K[ε]) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have o : G ≫ overK K A = dualStructure K := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext φ.commutes)
  have im : G (closedPoint K[ε]) = point ev := by
    refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
    rw [mem_point, ← h]
    exact (dual_prime _ (closedPoint K[ε]).isPrime).2 (φ a)
  let F : TangentVector (overK K A) (point ev) := ⟨G, o, im⟩
  refine ⟨tangent _ _ (rational ev) F, fun a => (?_ : _ = _).trans (value_on ev F a)⟩
  have : Functor.sharp F.1 ≫ (Scheme.ΓSpecIso (.of K[ε])).hom = CommRingCat.ofHom φ.toRingHom := by
    change Functor.sharp G ≫ _ = _
    rw [Functor.sharp_specMap]
    exact (Category.assoc _ _ _).trans (by rw [Iso.inv_hom_id, Category.comp_id])
  exact congr($this.symm a)

/-- A linear map is known by its values on the classes of elements of `A`. -/
theorem ext_dual (l m : TangentSpace (overK K A) (point ev)) (h : ∀ a, l (cl ev a) = m (cl ev a)) :
    l = m := by
  obtain ⟨F, rfl⟩ := (tangent _ _ (rational ev)).surjective l
  obtain ⟨G, rfl⟩ := (tangent _ _ (rational ev)).surjective m
  congr 1
  refine Subtype.ext (Functor.sharp_injective ?_)
  rw [← cancel_mono (Scheme.ΓSpecIso (.of K[ε])).hom]
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact (value_on ev F a).trans ((congrArg (fun c => (inl (ev a) : K[ε]) + (inr c : K[ε])) (h a)).trans
    (value_on ev G a).symm)

end Coordinates

section Curve

open MvPolynomial

variable (K : Type u) [Field K]

/-- The polynomial `y² - x³`. -/
noncomputable def poly : MvPolynomial (Fin 2) K := X 1 ^ 2 - X 0 ^ 3

/-- The ring `K[x,y]/(y² - x³)`, and the curve `C` is its spectrum. -/
abbrev Ring : Type u := MvPolynomial (Fin 2) K ⧸ Ideal.span {poly K}

variable {K}

noncomputable def x : Ring K := Ideal.Quotient.mk _ (X 0)
noncomputable def y : Ring K := Ideal.Quotient.mk _ (X 1)

theorem equation : (y : Ring K) ^ 2 - x ^ 3 = 0 := by
  rw [x, y, ← map_pow, ← map_pow, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- A solution of the equation in a `K`-algebra gives a map of `K`-algebras. -/
noncomputable def solution {B : Type u} [CommRing B] [Algebra K B] (a b : B)
    (h : b ^ 2 - a ^ 3 = 0) : Ring K →ₐ[K] B :=
  Ideal.Quotient.liftₐ _ (aeval ![a, b]) fun f hf => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    rw [map_mul]
    have : aeval ![a, b] (poly K) = 0 := by simpa [poly] using h
    rw [this, mul_zero]

theorem solution_x {B : Type u} [CommRing B] [Algebra K B] (a b : B) (h : b ^ 2 - a ^ 3 = 0) :
    solution (K := K) a b h x = a := by
  change aeval ![a, b] (X 0 : MvPolynomial (Fin 2) K) = a; simp

theorem solution_y {B : Type u} [CommRing B] [Algebra K B] (a b : B) (h : b ^ 2 - a ^ 3 = 0) :
    solution (K := K) a b h y = b := by
  change aeval ![a, b] (X 1 : MvPolynomial (Fin 2) K) = b; simp

/-- A map of `K`-algebras is known by the values of `x` and `y`. -/
theorem hom_ext {B : Type u} [CommRing B] [Algebra K B] {f g : Ring K →ₐ[K] B}
    (hx : f x = g x) (hy : f y = g y) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- The ring map to `K` with `x ↦ t²` and `y ↦ t³`. -/
noncomputable def ev (t : K) : Ring K →ₐ[K] K := solution (t ^ 2) (t ^ 3) (by ring)

/-- The left side of the equation `2 t³ β - 3 t⁴ α = 0` for a direction. -/
def direction (t : K) : K × K →ₗ[K] K :=
  (2 * t ^ 3) • LinearMap.snd K K K - (3 * t ^ 4) • LinearMap.fst K K K

theorem direction_apply (t α β : K) : direction t (α, β) = 2 * t ^ 3 * β - 3 * t ^ 4 * α := rfl

/-- Step 1. The equation of `C` in dual numbers. -/
theorem in_dual (t α β : K) :
    (((inl (t ^ 3) : K[ε]) + (inr β : K[ε])) ^ 2 - ((inl (t ^ 2) : K[ε]) + (inr α : K[ε])) ^ 3) =
      (inr (direction t (α, β)) : K[ε]) := by
  rw [direction_apply]
  ext
  · simp [pow_succ]; ring
  · simp [pow_succ]; ring

/-- `α` and `β` are the values of `ℓ` at the classes of `x - t²` and `y - t³`. -/
noncomputable def coordinates (t : K) :
    TangentSpace (overK K (Ring K)) (point (ev t)) →ₗ[K] K × K :=
  let _ := stalkAlgebra (overK K (Ring K)) (point (ev t))
  (LinearMap.applyₗ (cl (ev t) x)).prod (LinearMap.applyₗ (cl (ev t) y))

/-- Step 1. The coordinates determine `ℓ`. -/
theorem coordinates_injective (t : K) : Function.Injective (coordinates t) := by
  intro l m h
  obtain ⟨φ, hφ⟩ := to_dual (ev t) l
  obtain ⟨ψ, hψ⟩ := to_dual (ev t) m
  have hx : l (cl (ev t) x) = m (cl (ev t) x) := congrArg Prod.fst h
  have hy : l (cl (ev t) y) = m (cl (ev t) y) := congrArg Prod.snd h
  have e : φ = ψ := hom_ext (by rw [hφ, hψ, hx]) (by rw [hφ, hψ, hy])
  refine ext_dual (ev t) l m fun a => ?_
  have := congrArg snd ((hφ a).symm.trans ((congrArg (· a) e).trans (hψ a)))
  simpa using this

/-- Step 1. The coordinates are exactly the solutions of `2 t³ β = 3 t⁴ α`. -/
theorem coordinates_range (t : K) :
    LinearMap.range (coordinates t) = LinearMap.ker (direction t) := by
  ext ⟨α, β⟩
  constructor
  · rintro ⟨l, h⟩
    have hx : l (cl (ev t) x) = α := congrArg Prod.fst h
    have hy : l (cl (ev t) y) = β := congrArg Prod.snd h
    obtain ⟨φ, hφ⟩ := to_dual (ev t) l
    -- the values of `x` and `y` in `K[ε]` satisfy the equation of `C`
    have e : φ y ^ 2 - φ x ^ 3 = 0 := by
      rw [← map_pow, ← map_pow, ← map_sub, equation, map_zero]
    rw [hφ, hφ, hx, hy, ev, solution_x, solution_y, in_dual] at e
    exact congrArg snd e
  · intro h
    have h : direction t (α, β) = 0 := h
    let a : K[ε] := inl (t ^ 2) + inr α
    let b : K[ε] := inl (t ^ 3) + inr β
    have e : b ^ 2 - a ^ 3 = 0 := by rw [in_dual, h, inr_zero]
    let φ : Ring K →ₐ[K] K[ε] := solution a b e
    have base : (fstHom K K K).comp φ = ev t := by
      apply hom_ext
      · change (φ x).fst = _
        rw [solution_x, ev, solution_x]; simp [a]
      · change (φ y).fst = _
        rw [solution_y, ev, solution_y]; simp [b]
    obtain ⟨l, hl⟩ := of_dual (ev t) φ fun c => congrArg (· c) base
    refine ⟨l, Prod.ext ?_ ?_⟩
    · have := congrArg snd ((hl x).symm.trans (solution_x a b e))
      change l (cl (ev t) x) = α
      simpa [a] using this
    · have := congrArg snd ((hl y).symm.trans (solution_y a b e))
      change l (cl (ev t) y) = β
      simpa [b] using this

/-- Step 1. The correspondence is linear. -/
noncomputable def solutions (t : K) :
    TangentSpace (overK K (Ring K)) (point (ev t)) ≃ₗ[K] LinearMap.ker (direction t) :=
  (LinearEquiv.ofInjective _ (coordinates_injective t)).trans
    (LinearEquiv.ofEq _ _ (coordinates_range t))

/-- Step 2. The dimension of the space of solutions. -/
theorem dimension (t : K) :
    (t = 0 → Module.finrank K (LinearMap.ker (direction t)) = 2) ∧
    (t ≠ 0 → Module.finrank K (LinearMap.ker (direction t)) = 1) := by
  constructor <;> intro h
  · -- the equation is `0 = 0`
    subst h
    have : direction (0 : K) = 0 := by
      ext <;> simp [direction]
    rw [this, LinearMap.ker_zero, finrank_top]; simp
  · -- `2` and `3` are not both `0`, because `3 - 2 = 1`
    have ne : direction t ≠ 0 := by
      intro z
      have h2 : direction t (0, 1) = 0 := by rw [z]; rfl
      have h3 : direction t (1, 0) = 0 := by rw [z]; rfl
      rw [direction_apply] at h2 h3
      have two : (2 : K) = 0 := by
        have : (2 : K) * t ^ 3 = 0 := by simpa using h2
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h)
      have three : (3 : K) = 0 := by
        have : (3 : K) * t ^ 4 = 0 := by simpa using h3
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h)
      exact one_ne_zero (show (1 : K) = 0 by linear_combination three - two)
    have surj : LinearMap.range (direction t) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.surjective ne)
    have := LinearMap.finrank_range_add_finrank_ker (direction t)
    rw [surj, finrank_top, Module.finrank_self, Module.finrank_prod, Module.finrank_self] at this
    omega

end Curve

open MvPolynomial in
/-- x.geo.schemes.cusp.solution. For every field `K` and every `t` in `K` the tangent space of
`C = Spec K[x,y]/(y² - x³)` at the point `P_t` of the ring map `x ↦ t²`, `y ↦ t³` has the dimension
`2` for `t = 0` and `1` for `t ≠ 0`. By `ℓ ↦ (ℓ(x - t²), ℓ(y - t³))` it is the space of the pairs
`(α, β)` with `2 t³ β = 3 t⁴ α`. -/
theorem cusp (K : Type u) [Field K] (t : K) :
    (ev t x = t ^ 2 ∧ ev t y = t ^ 3) ∧ Rational (overK K (Ring K)) (point (ev t)) ∧
    (∃ e : TangentSpace (overK K (Ring K)) (point (ev t)) ≃ₗ[K] LinearMap.ker (direction t),
      ∀ l, (e l : K × K) = (l (cl (ev t) x), l (cl (ev t) y))) ∧
    (∀ α β : K, (α, β) ∈ LinearMap.ker (direction t) ↔ 2 * t ^ 3 * β = 3 * t ^ 4 * α) ∧
    (t = 0 → Module.finrank K (TangentSpace (overK K (Ring K)) (point (ev t))) = 2) ∧
    (t ≠ 0 → Module.finrank K (TangentSpace (overK K (Ring K)) (point (ev t))) = 1) :=
  ⟨⟨solution_x _ _ _, solution_y _ _ _⟩, rational (ev t), ⟨solutions t, fun _ => rfl⟩,
    fun α β => by rw [LinearMap.mem_ker, direction_apply, sub_eq_zero],
    fun h => (solutions t).finrank_eq.trans ((dimension t).1 h),
    fun h => (solutions t).finrank_eq.trans ((dimension t).2 h)⟩

end Arche.Lessons.Schemes.Cusp
