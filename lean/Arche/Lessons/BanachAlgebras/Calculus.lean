import Arche.Lessons.BanachAlgebras.CStar

/-!
The continuous functional calculus of one normal element, built from the closed algebra that the
element and its adjoint generate. Mathlib's functional calculus is not used.
-/

open Filter Topology WeakDual Complex
open scoped ComplexConjugate

namespace Arche.Lessons.BanachAlgebras.Calculus

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

section Inverses
variable (S : StarSubalgebra ℂ A)

omit [Nontrivial A] in
/-- Units of `S` are units of `A`, with the same inverse. -/
lemma inverseCoe {b : S} (hb : IsUnit b) : Ring.inverse (b : A) ∈ S := by
  obtain ⟨u, rfl⟩ := hb
  have : ((u : S) : A) = (Units.map (S.subtype : S →* A) u : Aˣ) := rfl
  rw [this, Ring.inverse_unit]
  exact (u⁻¹ : Sˣ).1.2

/-- Step 1 for a self-adjoint element: shift it off the real axis and let the shift tend to 0. -/
lemma inverseSelf (hS : IsClosed (S : Set A)) {b : A} (hb : b ∈ S) (hs : star b = b)
    (u : IsUnit b) : Ring.inverse b ∈ S := by
  let _ : CStarAlgebra S := StarSubalgebra.cstarAlgebra S (h_closed := hS)
  have : Nontrivial S := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  have shifted : ∀ t : ℝ, t ≠ 0 → Ring.inverse (b + algebraMap ℂ A (t * I)) ∈ S := by
    intro t ht
    have unit : IsUnit ((⟨b, hb⟩ : S) + algebraMap ℂ S (t * I)) := by
      by_contra no
      have mem : -(t * I : ℂ) ∈ spectrum ℂ (⟨b, hb⟩ : S) := by
        rw [spectrum.mem_iff]
        intro h
        apply no
        convert h.neg using 1
        rw [map_neg]; abel
      have := CStar.realSpectrum (a := (⟨b, hb⟩ : S)) (Subtype.ext hs) mem
      simp at this
      exact ht this
    exact inverseCoe S unit
  obtain ⟨v, rfl⟩ := u
  have shift : Tendsto (fun t : ℝ => (v : A) + algebraMap ℂ A (t * I)) (𝓝[≠] 0) (𝓝 (v : A)) := by
    have c : Continuous fun t : ℝ => (v : A) + algebraMap ℂ A (t * I) :=
      continuous_const.add ((continuous_algebraMap ℂ A).comp (by fun_prop))
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hS.mem_of_tendsto ((NormedRing.inverse_continuousAt v).tendsto.comp shift)
    (eventually_nhdsWithin_of_forall fun t ht => shifted t ht)

/-- Step 1. A closed subalgebra with adjoints contains the inverses of its elements. -/
theorem inverseMem (hS : IsClosed (S : Set A)) {b : A} (hb : b ∈ S) (u : IsUnit b) :
    Ring.inverse b ∈ S := by
  have us : IsUnit (star b * b) := (u.star).mul u
  have m := inverseSelf S hS (mul_mem (star_mem hb) hb) (by simp) us
  have e : Ring.inverse b = Ring.inverse (star b * b) * star b := by
    have h1 : Ring.inverse (star b * b) * star b * b = 1 := by
      rw [mul_assoc, Ring.inverse_mul_cancel _ us]
    calc Ring.inverse b = Ring.inverse (star b * b) * star b * b * Ring.inverse b := by
          rw [h1, one_mul]
      _ = _ := by rw [mul_assoc _ b, Ring.mul_inverse_cancel _ u, mul_one]
  rw [e]
  exact mul_mem m (star_mem hb)

/-- Step 1, conclusion. The spectra in `A` and in `S` agree. -/
theorem sameSpectrum (hS : IsClosed (S : Set A)) (b : S) :
    spectrum ℂ b = spectrum ℂ (b : A) := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  constructor
  · intro h; exact h.map S.subtype
  · intro h
    have m := inverseMem S hS (algebraMap ℂ S z - b).2 h
    exact ⟨⟨algebraMap ℂ S z - b, ⟨_, m⟩, Subtype.ext (Ring.mul_inverse_cancel _ h),
      Subtype.ext (Ring.inverse_mul_cancel _ h)⟩, rfl⟩

end Inverses

variable (a : A)

/-- The closure of the polynomials in `a` and `a*`. -/
abbrev B : StarSubalgebra ℂ A := StarAlgebra.elemental ℂ a

/-- The element `a`, seen in `B`. -/
def gen : B a := ⟨a, StarAlgebra.elemental.self_mem ℂ a⟩

instance : Nontrivial (B a) := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩

omit [Nontrivial A] in
lemma closedB : IsClosed (B a : Set A) := StarAlgebra.elemental.isClosed ℂ a

variable [IsStarNormal a]

/-- The value of a character at `a`. -/
noncomputable def value (χ : characterSpace ℂ (B a)) : spectrum ℂ a :=
  ⟨χ (gen a), by
    have := CharacterSpace.apply_mem_spectrum χ (gen a)
    rwa [sameSpectrum (B a) (closedB a)] at this⟩

lemma valueContinuous : Continuous (value a) :=
  Continuous.subtype_mk ((gelfandTransform ℂ (B a) (gen a)).continuous) _

/-- Step 2. Each spectral value is the value of a character. -/
lemma valueSurjective : Function.Surjective (value a) := by
  rintro ⟨z, hz⟩
  have hz' : z ∈ spectrum ℂ (gen a) := by rwa [sameSpectrum (B a) (closedB a)]
  obtain ⟨χ, h⟩ := CharacterSpace.mem_spectrum_iff_exists.1 hz'
  exact ⟨χ, Subtype.ext h⟩

/-- Where two characters of `B` agree. This contains adjoints, since characters respect them. -/
def agree (χ ψ : characterSpace ℂ (B a)) : StarSubalgebra ℂ (B a) where
  carrier := {x | χ x = ψ x}
  mul_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => by
    change χ (x * y) = ψ (x * y); rw [map_mul, map_mul, hx, hy]
  add_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => by
    change χ (x + y) = ψ (x + y); rw [map_add, map_add, hx, hy]
  algebraMap_mem' := fun r => by
    change χ (algebraMap ℂ _ r) = ψ (algebraMap ℂ _ r)
    rw [AlgHomClass.commutes, AlgHomClass.commutes]
  star_mem' := fun {x} (hx : _ = _) => by
    change χ (star x) = ψ (star x); rw [CStar.charStar, CStar.charStar, hx]

/-- Step 2. The value at `a` determines a character on polynomials in `a`, `a*` and on `B`. -/
lemma valueInjective : Function.Injective (value a) := by
  intro χ ψ h
  have h0 : χ (gen a) = ψ (gen a) := congrArg Subtype.val h
  have closed : IsClosed (agree a χ ψ : Set (B a)) :=
    isClosed_eq (map_continuous χ) (map_continuous ψ)
  have closed' : IsClosed ((agree a χ ψ).map (B a).subtype : Set A) :=
    (closedB a).isClosedEmbedding_subtypeVal.isClosedMap _ closed
  have le : B a ≤ (agree a χ ψ).map (B a).subtype :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (Set.singleton_subset_iff.2 ⟨gen a, h0, rfl⟩)) closed'
  apply CharacterSpace.ext
  intro x
  obtain ⟨y, hy, e⟩ := le x.2
  have : y = x := Subtype.ext e
  exact this ▸ hy

/-- Step 2. A continuous bijection from a compact space to a Hausdorff space. -/
noncomputable def valueHomeo : characterSpace ℂ (B a) ≃ₜ spectrum ℂ a :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (value a) ⟨valueInjective a, valueSurjective a⟩) (valueContinuous a)

/-- The Gelfand transform of `B`, which is bijective and respects adjoints by the theorem on
commutative C*-algebras. -/
noncomputable def transform : B a ≃⋆ₐ[ℂ] C(characterSpace ℂ (B a), ℂ) :=
  StarAlgEquiv.ofBijective
    ({ gelfandTransform ℂ (B a) with
        map_star' := fun x => ContinuousMap.ext fun χ => CStar.charStar χ x } :
      B a →⋆ₐ[ℂ] C(characterSpace ℂ (B a), ℂ))
    CStar.transformBijective

/-- Step 3. `f(a)` is the element of `B` whose transform is `χ ↦ f(χ(a))`. -/
noncomputable def calc₀ (f : C(spectrum ℂ a, ℂ)) : B a :=
  (transform a).symm (f.comp ⟨value a, (valueHomeo a).continuous⟩)

lemma transformCalc (f : C(spectrum ℂ a, ℂ)) (χ : characterSpace ℂ (B a)) :
    χ (calc₀ a f) = f (value a χ) :=
  congrArg (fun g : C(characterSpace ℂ (B a), ℂ) => g χ)
    ((transform a).apply_symm_apply (f.comp ⟨value a, (valueHomeo a).continuous⟩))

lemma transformInj {x y : B a} (h : ∀ χ : characterSpace ℂ (B a), χ x = χ y) : x = y :=
  CStar.transformBijective.injective (ContinuousMap.ext h)

/-- Step 3. The homomorphism. -/
noncomputable def Φ : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A where
  toFun f := calc₀ a f
  map_one' := congrArg Subtype.val
    (transformInj a (x := calc₀ a 1) (y := 1) fun χ => by rw [transformCalc, map_one]; rfl)
  map_zero' := congrArg Subtype.val
    (transformInj a (x := calc₀ a 0) (y := 0) fun χ => by rw [transformCalc, map_zero]; rfl)
  map_mul' f g := congrArg Subtype.val
    (transformInj a (x := calc₀ a (f * g)) (y := calc₀ a f * calc₀ a g) fun χ => by
      rw [map_mul, transformCalc, transformCalc, transformCalc]; rfl)
  map_add' f g := congrArg Subtype.val
    (transformInj a (x := calc₀ a (f + g)) (y := calc₀ a f + calc₀ a g) fun χ => by
      rw [map_add, transformCalc, transformCalc, transformCalc]; rfl)
  commutes' r := congrArg Subtype.val
    (transformInj a (x := calc₀ a (algebraMap ℂ _ r)) (y := algebraMap ℂ _ r) fun χ => by
      rw [transformCalc, AlgHomClass.commutes]; rfl)
  map_star' f := congrArg Subtype.val
    (transformInj a (x := calc₀ a (star f)) (y := star (calc₀ a f)) fun χ => by
      rw [CStar.charStar, transformCalc, transformCalc]; rfl)

/-- The function `f(z) = z` on the spectrum. -/
def ident : C(spectrum ℂ a, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩

lemma ΦIdent : Φ a (ident a) = a :=
  congrArg Subtype.val
    (transformInj a (x := calc₀ a (ident a)) (y := gen a) fun χ => transformCalc a _ χ)

/-- Step 3. The transform preserves norms, and all of the spectrum is reached. -/
lemma ΦNorm (f : C(spectrum ℂ a, ℂ)) : ‖Φ a f‖ = ‖f‖ := by
  have h : ‖Φ a f‖ = ‖gelfandTransform ℂ (B a) (calc₀ a f)‖ :=
    (CStar.transformNorm (calc₀ a f)).symm
  rw [h]
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun χ => ?_
    change ‖χ (calc₀ a f)‖ ≤ _
    rw [transformCalc]; exact f.norm_coe_le_norm _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => ?_
    obtain ⟨χ, rfl⟩ := valueSurjective a z
    rw [← transformCalc]
    exact (gelfandTransform ℂ (B a) (calc₀ a f)).norm_coe_le_norm χ

/-- Step 3. The spectrum consists of the values of the transform. -/
lemma ΦSpectrum (f : C(spectrum ℂ a, ℂ)) : spectrum ℂ (Φ a f) = Set.range f := by
  change spectrum ℂ ((calc₀ a f : B a) : A) = _
  rw [← sameSpectrum (B a) (closedB a)]
  ext z
  rw [CharacterSpace.mem_spectrum_iff_exists]
  constructor
  · rintro ⟨χ, rfl⟩; exact ⟨value a χ, (transformCalc a f χ).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨χ, rfl⟩ := valueSurjective a w
    exact ⟨χ, transformCalc a f χ⟩

omit [Nontrivial A] [IsStarNormal a] in
/-- Step 4. Polynomials in `z` and its conjugate are dense, by Stone and Weierstrass. -/
lemma unique {Ψ Ψ' : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A} (c : Continuous Ψ) (c' : Continuous Ψ')
    (h : Ψ (ident a) = Ψ' (ident a)) : Ψ = Ψ' := by
  let P : StarSubalgebra ℂ C(spectrum ℂ a, ℂ) := StarAlgebra.adjoin ℂ {ident a}
  have separates : P.toSubalgebra.SeparatesPoints := fun x y ne =>
    ⟨_, ⟨ident a, StarAlgebra.self_mem_adjoin_singleton ℂ _, rfl⟩, fun e => ne (Subtype.ext e)⟩
  have dense :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints P separates
  have le : P ≤ StarAlgHom.equalizer Ψ Ψ' :=
    StarAlgebra.adjoin_le (Set.singleton_subset_iff.2 h)
  refine StarAlgHom.ext fun f => ?_
  have hf : f ∈ P.topologicalClosure := by rw [dense]; trivial
  exact closure_minimal (s := (P : Set C(spectrum ℂ a, ℂ))) (t := {f | Ψ f = Ψ' f}) le
    (isClosed_eq c c') hf

omit [IsStarNormal a] in
/-- ana.banach-algebras.calculus.proof. Existence and uniqueness of the continuous homomorphism
that respects adjoints and sends `z` to `a`, with its norm and spectrum. -/
theorem calculus (ha : a * star a = star a * a) :
    ∃ Θ : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A,
      (Continuous Θ ∧ Θ (ident a) = a) ∧
      (∀ Ψ : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A, Continuous Ψ ∧ Ψ (ident a) = a → Ψ = Θ) ∧
      ∀ f, IsGreatest (Set.range fun z => ‖f z‖) ‖Θ f‖ ∧ spectrum ℂ (Θ f) = Set.range f := by
  have : IsStarNormal a := ⟨ha.symm⟩
  have cont : Continuous (Φ a) := (AddMonoidHomClass.isometry_of_norm _ (ΦNorm a)).continuous
  refine ⟨Φ a, ⟨cont, ΦIdent a⟩, fun Ψ h => unique a h.1 cont (h.2.trans (ΦIdent a).symm),
    fun f => ⟨?_, ΦSpectrum a f⟩⟩
  rw [ΦNorm]
  have : Nonempty (spectrum ℂ a) := (spectrum.nonempty a).to_subtype
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (f.continuous.norm.continuousOn)
  have top : ‖f‖ = ‖f w‖ := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => hw (Set.mem_univ z))
    (f.norm_coe_le_norm w)
  exact ⟨⟨w, top.symm⟩, by rintro _ ⟨z, rfl⟩; exact f.norm_coe_le_norm z⟩

end Arche.Lessons.BanachAlgebras.Calculus
