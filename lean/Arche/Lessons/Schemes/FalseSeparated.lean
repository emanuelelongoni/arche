import Arche.Lessons.Schemes.Separated

/-!
# The line with two origins

Certificate for `geo.schemes.false-separated.witness`: two copies of `Spec K[x]` glued along `D(x)`
by the identity `y ↦ x`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial Arche.Lessons.Schemes.Defs
  Arche.Lessons.Schemes.TwoCharts Arche.Lessons.Schemes.ProjectiveLine
  Arche.Lessons.Schemes.Separated

open scoped LaurentPolynomial TensorProduct

namespace Arche.Lessons.Schemes.FalseSeparated

variable (K : Type u) [Field K]

/-- Two affine lines glued along the complement of the origin by `y ↦ x`. -/
noncomputable def glued : Glued (incl K) (incl K) := (exists_glued _ _).some

/-- The line with two origins. -/
noncomputable def X2 : Scheme.{u} := (glued K).X

/-- The inclusion of `U = Spec K[x]`. -/
noncomputable def iU : line K ⟶ X2 K := (glued K).i

/-- The inclusion of `V = Spec K[y]`. -/
noncomputable def iV : line K ⟶ X2 K := (glued K).j

instance : IsOpenImmersion (iU K) := (glued K).isOpenImmersion_i

instance : IsOpenImmersion (iV K) := (glued K).isOpenImmersion_j

theorem exists_toSpec : ∃ π : X2 K ⟶ Spec (.of K), iU K ≫ π = lineTo K ∧ iV K ≫ π = lineTo K :=
  (glued K).exists_hom _ _ rfl

/-- The line with two origins as a scheme over `K`. -/
noncomputable def toSpec : X2 K ⟶ Spec (.of K) := (exists_toSpec K).choose

/-- The restrictions `O(U) → O(U ∩ V)` and `O(V) → O(U ∩ V)` are both `K[x] → K[x, x⁻¹]`. -/
theorem transition : ∃ (a : Γ(X2 K, (iU K).opensRange) →+* K[X])
    (b : Γ(X2 K, (iV K).opensRange) →+* K[X])
    (c : Γ(X2 K, (iU K).opensRange ⊓ (iV K).opensRange) →+* K[T;T⁻¹]),
    Function.Bijective a ∧ Function.Bijective b ∧ Function.Bijective c ∧
    (∀ s, c (res inf_le_left s) = toLaurent (a s)) ∧
    ∀ t, c (res inf_le_right t) = toLaurent (b t) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (toLaurent (R := K)))) :=
    inferInstanceAs (IsOpenImmersion (incl K))
  exact Glued.transition_spec (φ := CommRingCat.ofHom (toLaurent (R := K)))
    (ψ := CommRingCat.ofHom (toLaurent (R := K))) (glued K)

variable {K}

/-- `x⁻¹` is not a polynomial. -/
theorem T_neg_notMem (p : K[X]) : toLaurent p ≠ LaurentPolynomial.T (-1) := by
  intro h
  have h1 := coeff_toLaurent_neg p 1 one_ne_zero
  rw [h, LaurentPolynomial.T_apply] at h1
  simp at h1

/-- The image of `K[x] ⊗ K[y] → K[x, x⁻¹]` is `K[x]`, so the map is not surjective. -/
theorem not_surjective : ¬ Function.Surjective (mulMap (toSpec K)
    (inf_le_left : (iU K).opensRange ⊓ (iV K).opensRange ≤ _) inf_le_right) := by
  intro h
  obtain ⟨α, β, γ, hα, hβ, hγ, e1, e2⟩ := transition K
  set μ := mulMap (toSpec K) (inf_le_left : (iU K).opensRange ⊓ (iV K).opensRange ≤ _)
    inf_le_right with hμ
  have himage : ∀ z, ∃ p : K[X], γ (μ z) = toLaurent p := by
    let _ := alg (toSpec K) (iU K).opensRange
    let _ := alg (toSpec K) (iV K).opensRange
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, map_add, hp, hq, map_add]⟩
    | tmul a b =>
      refine ⟨α a * β b, ?_⟩
      refine (congrArg γ (mulMap_tm (toSpec K) _ _ a b)).trans ?_
      rw [map_mul, e1, e2, map_mul]
  obtain ⟨r, hr⟩ := hγ.2 (LaurentPolynomial.T (-1))
  obtain ⟨z, rfl⟩ := h r
  obtain ⟨p, hp⟩ := himage z
  exact T_neg_notMem p (hp.symm.trans hr)

variable (K)

/-- The origin of the affine line, the prime ideal `(x)`. -/
noncomputable def origin : line K := ⟨Ideal.span {X}, by
  rw [Ideal.span_singleton_prime X_ne_zero]; exact prime_X⟩

/-- The two origins are different points. -/
theorem origins_ne : iU K (origin K) ≠ iV K (origin K) := by
  intro h
  have h1 : iU K (origin K) ∈ ((glued K).i.opensRange ⊓ (glued K).j.opensRange : (X2 K).Opens) :=
    ⟨⟨_, rfl⟩, ⟨_, h.symm⟩⟩
  obtain ⟨w, hw⟩ := (glued K).inter.le h1
  have h2 : incl K w = origin K := (iU K).isOpenEmbedding.injective hw
  have h3 : incl K w ∈ {p : line K | (X : K[X]) ∉ p.asIdeal} := (range_incl K).le ⟨w, rfl⟩
  rw [h2] at h3
  exact h3 (Ideal.mem_span_singleton_self _)

/-- A global function is one polynomial `s = t`, so it has the same value at both origins. -/
theorem sections (r : Γ(X2 K, ⊤)) :
    poly.hom ((iU K).appTop r) = poly.hom ((iV K).appTop r) := by
  have h1 : (incl K).appTop ((iU K).appTop r) = (incl K).appTop ((iV K).appTop r) := by
    have := congrArg (fun φ => Scheme.Hom.appTop φ) (glued K).isPullback.w
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
    exact congrArg (fun φ => φ r) this
  have h2 := congrArg (Scheme.ΓSpecIso (.of K[T;T⁻¹])).hom h1
  have e := fun q => congrArg (fun φ => φ q)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (toLaurent (R := K))))
  exact toLaurent_injective ((e _).symm.trans (h2.trans (e _)))

/-- Every polynomial gives a global function. -/
theorem existsUnique_section (p : K[X]) : ∃! r : Γ(X2 K, ⊤),
    poly.hom ((iU K).appTop r) = p ∧ poly.hom ((iV K).appTop r) = p := by
  obtain ⟨r, ⟨h1, h2⟩, -⟩ := (glued K).existsUnique_section (poly.inv p) (poly.inv p) rfl
  have hi : Function.Injective (poly (A := K)).hom :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  have hp : poly.hom (poly.inv p) = p := Iso.inv_hom_id_apply poly p
  refine ⟨r, ⟨(congrArg poly.hom h1).trans hp, (congrArg poly.hom h2).trans hp⟩, fun r' h => ?_⟩
  exact (glued K).section_ext' ((hi (h.1.trans hp.symm)).trans h1.symm)
    ((hi (h.2.trans hp.symm)).trans h2.symm)

/-- Certifies `geo.schemes.false-separated.witness`: over every field `K` the line with two origins
is the union of two affine open sets with affine intersection and is not separated; its two origins
are different, and a global function is one polynomial on both pieces. -/
theorem main :
    (∃ (X : Scheme.{u}) (s : X ⟶ Spec (.of K)) (U V : X.Opens), U ⊔ V = ⊤ ∧ IsAffineOpen U ∧
      IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ ¬ IsSep s) ∧
    ((iU K).opensRange ⊔ (iV K).opensRange = ⊤ ∧
      Nonempty (((iU K).opensRange ⊓ (iV K).opensRange).toScheme ≅ Spec (.of K[T;T⁻¹])) ∧
      ¬ IsSep (toSpec K) ∧ iU K (origin K) ≠ iV K (origin K)) ∧
    (∀ r : Γ(X2 K, ⊤), poly.hom ((iU K).appTop r) = poly.hom ((iV K).appTop r)) ∧
    ∀ p : K[X], ∃! r : Γ(X2 K, ⊤),
      poly.hom ((iU K).appTop r) = p ∧ poly.hom ((iV K).appTop r) = p := by
  have hcov : (iU K).opensRange ⊔ (iV K).opensRange = ⊤ :=
    top_le_iff.1 fun x _ => (glued K).cover x
  have aU := isAffineOpen_opensRange (iU K)
  have aV := isAffineOpen_opensRange (iV K)
  have e : (incl K ≫ iU K).opensRange = (iU K).opensRange ⊓ (iV K).opensRange :=
    Opens.ext (glued K).inter.symm
  have aW : IsAffineOpen ((iU K).opensRange ⊓ (iV K).opensRange) := by
    rw [← e]; exact isAffineOpen_opensRange _
  have hs : ¬ IsSep (toSpec K) := by
    intro h
    have := (isSep_iff_cover (toSpec K)
      (fun b : Bool => bif b then (iU K).opensRange else (iV K).opensRange)
      (by rw [iSup_bool_eq]; exact hcov) (by rintro (_ | _); exacts [aV, aU])).1 h true false
    exact not_surjective this.2
  exact ⟨⟨X2 K, toSpec K, _, _, hcov, aU, aV, aW, hs⟩,
    ⟨hcov, ⟨(X2 K).isoOfEq e.symm ≪≫ (incl K ≫ iU K).isoOpensRange.symm⟩, hs, origins_ne K⟩,
    sections K, existsUnique_section K⟩

end Arche.Lessons.Schemes.FalseSeparated
