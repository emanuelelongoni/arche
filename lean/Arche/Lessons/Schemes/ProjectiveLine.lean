import Arche.Lessons.Schemes.TwoCharts
import Arche.Lessons.Schemes.Functor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The projective line

Certificate for `geo.schemes.projective-line.proof`. Two copies of `Spec A[x]` are glued along
`Spec A[x, x⁻¹]`, which is `D(x)` in the first by `x ↦ x` and `D(y)` in the second by `y ↦ x⁻¹`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
  Arche.Lessons.Schemes.Defs Arche.Lessons.Schemes.Functor Arche.Lessons.Schemes.TwoCharts

open LaurentPolynomial hiding C eval₂ eval₂_C

namespace Arche.Lessons.Schemes.ProjectiveLine

variable (A : Type u) [CommRing A]

/-- The affine line `Spec A[x]`. -/
noncomputable abbrev line : Scheme.{u} := Spec (.of A[X])

/-- The spectrum of `A[x, x⁻¹]`. -/
noncomputable abbrev punctured : Scheme.{u} := Spec (.of A[T;T⁻¹])

/-- The inclusion of `D(x)` given by `x ↦ x`. -/
noncomputable def incl : punctured A ⟶ line A := Spec.map (CommRingCat.ofHom toLaurent)

/-- The ring map `y ↦ x⁻¹`. -/
noncomputable def toLaurentInv : A[X] →+* A[T;T⁻¹] :=
  ((invert (R := A)).toAlgHom.toRingHom).comp toLaurent

/-- The inclusion of `D(y)` given by `y ↦ x⁻¹`. -/
noncomputable def inclInv : punctured A ⟶ line A := Spec.map (CommRingCat.ofHom (toLaurentInv A))

instance : IsOpenImmersion (incl A) :=
  IsOpenImmersion.of_isLocalization (R := A[X]) (S := A[T;T⁻¹]) (X : A[X])

/-- The image of the inclusion is `D(x)`. -/
theorem range_incl : Set.range (incl A) = {p : line A | (X : A[X]) ∉ p.asIdeal} :=
  PrimeSpectrum.localization_away_comap_range A[T;T⁻¹] (X : A[X])

/-- The automorphism `x ↦ x⁻¹` of the punctured line. -/
noncomputable def inv : punctured A ⟶ punctured A :=
  Spec.map (CommRingCat.ofHom (invert (R := A)).toAlgHom.toRingHom)

theorem inv_inv : inv A ≫ inv A = 𝟙 _ := by
  rw [inv, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext1
  exact RingHom.ext fun p => LaurentPolynomial.involutive_invert p

instance : IsIso (inv A) := ⟨inv A, inv_inv A, inv_inv A⟩

theorem inv_incl : inv A ≫ incl A = inclInv A := by
  rw [inv, incl, inclInv, ← Spec.map_comp]; rfl

instance : IsOpenImmersion (inclInv A) := by rw [← inv_incl]; infer_instance

theorem range_inclInv : Set.range (inclInv A) = {p : line A | (X : A[X]) ∉ p.asIdeal} := by
  rw [← range_incl, ← inv_incl]
  ext p
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨inv A q, rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨inv A q, ?_⟩
    have := congrArg (fun φ => φ q) (inv_inv A)
    exact congrArg (incl A) this

/-- The two pieces of the projective line, glued. -/
noncomputable def glued : Glued (incl A) (inclInv A) := (exists_glued _ _).some

/-- The projective line over `A`. -/
noncomputable def P1 : Scheme.{u} := (glued A).X

/-- The inclusion of `U = Spec A[x]`. -/
noncomputable def iU : line A ⟶ P1 A := (glued A).i

/-- The inclusion of `V = Spec A[y]`. -/
noncomputable def iV : line A ⟶ P1 A := (glued A).j

instance : IsOpenImmersion (iU A) := (glued A).isOpenImmersion_i

instance : IsOpenImmersion (iV A) := (glued A).isOpenImmersion_j

/-- The restrictions `O(U) → O(U ∩ V)` and `O(V) → O(U ∩ V)` are the ring maps
`A[x] → A[x, x⁻¹]`, `x ↦ x`, and `A[y] → A[x, x⁻¹]`, `y ↦ x⁻¹`. -/
theorem transition : ∃ (a : Γ(P1 A, (iU A).opensRange) →+* A[X])
    (b : Γ(P1 A, (iV A).opensRange) →+* A[X])
    (c : Γ(P1 A, (iU A).opensRange ⊓ (iV A).opensRange) →+* A[T;T⁻¹]),
    Function.Bijective a ∧ Function.Bijective b ∧ Function.Bijective c ∧
    (∀ s, c (res inf_le_left s) = toLaurent (a s)) ∧
    ∀ t, c (res inf_le_right t) = toLaurentInv A (b t) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (toLaurent (R := A)))) :=
    inferInstanceAs (IsOpenImmersion (incl A))
  exact Glued.transition_spec (φ := CommRingCat.ofHom (toLaurent (R := A)))
    (ψ := CommRingCat.ofHom (toLaurentInv A)) (glued A)

/-- The morphism of the affine line to `Spec A`. -/
noncomputable def lineTo : line A ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom C)

theorem exists_toSpec : ∃ π : P1 A ⟶ Spec (.of A), iU A ≫ π = lineTo A ∧ iV A ≫ π = lineTo A := by
  refine (glued A).exists_hom _ _ ?_
  rw [incl, inclInv, lineTo, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun a => ?_
  change toLaurent (C a) = invert (toLaurent (C a))
  rw [toLaurent_C, invert_C]

/-- The projective line as a scheme over `A`. -/
noncomputable def toSpec : P1 A ⟶ Spec (.of A) := (exists_toSpec A).choose

theorem iU_toSpec : iU A ≫ toSpec A = lineTo A := (exists_toSpec A).choose_spec.1
theorem iV_toSpec : iV A ≫ toSpec A = lineTo A := (exists_toSpec A).choose_spec.2

variable {A}

/-! ### Step 1: global functions -/

theorem coeff_toLaurent_nat (s : A[X]) (n : ℕ) : (toLaurent s).coeff (n : ℤ) = s.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective _ n

theorem coeff_toLaurent_neg (s : A[X]) (n : ℕ) (hn : n ≠ 0) :
    (toLaurent s).coeff (-(n : ℤ)) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨m, hm⟩
  have : (m : ℤ) = -(n : ℤ) := hm
  omega

/-- If `s(x) = t(x⁻¹)`, then `s` and `t` are the same constant: the powers of `x` are linearly
independent, the left side has no negative ones and the right side no positive ones. -/
theorem eq_const {s t : A[X]} (h : toLaurent s = toLaurentInv A t) :
    s = C (s.coeff 0) ∧ t = C (s.coeff 0) := by
  have hc : ∀ n : ℤ, (toLaurent s).coeff n = (toLaurent t).coeff (-n) := fun n => by
    rw [h]; exact invert_apply _ n
  have h0 : s.coeff 0 = t.coeff 0 := by
    have := hc 0
    rwa [neg_zero, ← Nat.cast_zero, coeff_toLaurent_nat, coeff_toLaurent_nat] at this
  constructor
  · ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [coeff_C, ite_eq_right hn, ← coeff_toLaurent_nat, hc, coeff_toLaurent_neg t n hn]
  · ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [h0]
    · have := hc (-(n : ℤ))
      rw [coeff_toLaurent_neg s n hn, neg_neg, coeff_toLaurent_nat] at this
      rw [coeff_C, ite_eq_right hn, ← this]

/-- The polynomial that a section of the affine line is. -/
noncomputable def poly : Γ(line A, ⊤) ≅ CommRingCat.of A[X] := Scheme.ΓSpecIso _

theorem sharp_lineTo (a : A) : poly.hom (sharp (lineTo A) a) = C a := by
  rw [lineTo, sharp_specMap]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of A[X])) (C a)

/-- Step 1, part (a). -/
theorem sharp_toSpec_bijective : Function.Bijective (sharp (toSpec A)) := by
  have hU : ∀ a, (iU A).appTop (sharp (toSpec A) a) = sharp (lineTo A) a := fun a => by
    rw [← iU_toSpec, sharp_comp]; rfl
  have hV : ∀ a, (iV A).appTop (sharp (toSpec A) a) = sharp (lineTo A) a := fun a => by
    rw [← iV_toSpec, sharp_comp]; rfl
  constructor
  · intro a b hab
    refine C_injective ?_
    rw [← sharp_lineTo, ← sharp_lineTo, ← hU, ← hU, hab]
  · intro r
    -- the pair `(s, t)` of the section `r`
    let s : A[X] := poly.hom ((iU A).appTop r)
    let t : A[X] := poly.hom ((iV A).appTop r)
    have hs : (iU A).appTop r = poly.inv s := (Iso.hom_inv_id_apply poly _).symm
    have ht : (iV A).appTop r = poly.inv t := (Iso.hom_inv_id_apply poly _).symm
    have hst : toLaurent s = toLaurentInv A t := by
      have h1 : (incl A).appTop ((iU A).appTop r) = (inclInv A).appTop ((iV A).appTop r) := by
        have := congrArg (fun φ => Scheme.Hom.appTop φ) (glued A).isPullback.w
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
        exact congrArg (fun φ => φ r) this
      have h2 := congrArg (Scheme.ΓSpecIso (.of A[T;T⁻¹])).hom h1
      have e1 := congrArg (fun φ => φ ((iU A).appTop r))
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (toLaurent (R := A))))
      have e2 := congrArg (fun φ => φ ((iV A).appTop r))
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (toLaurentInv A)))
      exact e1.symm.trans (h2.trans e2)
    obtain ⟨hs', ht'⟩ := eq_const hst
    have hC : ∀ a : A, sharp (lineTo A) a = poly.inv (C a) := fun a => by
      rw [← sharp_lineTo]; exact (Iso.hom_inv_id_apply poly _).symm
    refine ⟨s.coeff 0, (glued A).section_ext' ?_ ?_⟩
    · refine (hU _).trans ?_
      rw [hC, ← hs']; exact hs.symm
    · refine (hV _).trans ?_
      rw [hC, ← ht']; exact ht.symm

/-! ### Step 2: not affine -/

/-- Step 2, part (b). -/
theorem isAffine_iff : IsAffine (P1 A) ↔ Subsingleton A := by
  constructor
  · intro h
    by_contra hA
    rw [not_subsingleton_iff_nontrivial] at hA
    -- the morphism to `Spec A` is an isomorphism, by (a)
    have hc : IsIso (ofRingHom (𝟙 Γ(P1 A, ⊤))) :=
      (Functor.isAffine_iff _).1 ((isAffine_iff_exists_iso _).1 h)
    have hs : IsIso (sharp (toSpec A)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 sharp_toSpec_bijective
    have he : toSpec A = ofRingHom (𝟙 _) ≫ Spec.map (sharp (toSpec A)) :=
      sharp_injective (by rw [sharp_comp_specMap, sharp_ofRingHom, Category.comp_id])
    have hiso : IsIso (toSpec A) := by rw [he]; infer_instance
    have hinj : Function.Injective (lineTo A) := by
      rw [← iU_toSpec]
      have h1 : Function.Injective (toSpec A) := (toSpec A).isOpenEmbedding.injective
      have h2 : Function.Injective (iU A) := (glued A).i.isOpenEmbedding.injective
      intro x y hxy
      exact h2 (h1 hxy)
    -- the kernels of the evaluations at `0` and `1` modulo a maximal ideal
    obtain ⟨M, hM⟩ := Ideal.exists_maximal A
    let ev : A → A[X] →+* A ⧸ M := fun a => (Ideal.Quotient.mk M).comp (evalRingHom a)
    have hprime := hM.isPrime
    let P : A → line A := fun a =>
      ⟨RingHom.ker (ev a), RingHom.ker_isPrime _⟩
    have hP : ∀ a, lineTo A (P a) = ⟨M, hprime⟩ := fun a => by
      refine PrimeSpectrum.ext (Ideal.ext fun m => ?_)
      change ev a (C m) = 0 ↔ m ∈ M
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp [ev]
    have h01 : P 0 = P 1 := hinj ((hP 0).trans (hP 1).symm)
    have hx : (X : A[X]) ∈ (P 0).asIdeal := by change ev 0 X = 0; simp [ev]
    rw [h01] at hx
    have hx' : ev 1 X = 0 := hx
    rw [RingHom.comp_apply, coe_evalRingHom, eval_X, Ideal.Quotient.eq_zero_iff_mem] at hx'
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 hx')
  · intro h
    have : IsEmpty (line A) := by
      have : Subsingleton A[X] := inferInstance
      exact inferInstanceAs (IsEmpty (PrimeSpectrum A[X]))
    have : IsEmpty (P1 A) := ⟨fun x => ((glued A).cover x).elim
      (fun ⟨y, _⟩ => this.false y) fun ⟨y, _⟩ => this.false y⟩
    infer_instance

/-! ### Step 3: points over a field -/

variable (K : Type u) [Field K]

/-- The points of the projective line over `K` with values in `K`. -/
abbrev Pt : Type u := {u : Spec (.of K) ⟶ P1 K // u ≫ toSpec K = 𝟙 _}

/-- The point `x ↦ a` of the affine line. -/
noncomputable def evPt (a : K) : Spec (.of K) ⟶ line K := Spec.map (CommRingCat.ofHom (evalRingHom a))

variable {K}

theorem evPt_lineTo (a : K) : evPt K a ≫ lineTo K = 𝟙 _ := by
  rw [evPt, lineTo, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext b
  exact eval_C

/-- A morphism `Spec K ⟶ Spec K[x]` over `K` is given by the value of `x`. -/
theorem exists_evPt (v : Spec (.of K) ⟶ line K) (hv : v ≫ lineTo K = 𝟙 _) : ∃ a, v = evPt K a := by
  obtain ⟨ψ, rfl⟩ := ((Functor.main (P1 K) (.of K[X])).2.2.2.2.1 (.of K)).2 v
  refine ⟨ψ X, ?_⟩
  have h : CommRingCat.ofHom C ≫ ψ = 𝟙 (CommRingCat.of K) := by
    refine ((Functor.main (P1 K) (.of K)).2.2.2.2.1 (.of K)).1 ?_
    rw [Spec.map_comp, Spec.map_id]; exact hv
  rw [evPt]
  congr 1
  ext1
  refine Polynomial.ringHom_ext (fun b => ?_) ?_
  · exact (congrArg (fun φ => φ b) h).trans eval_C.symm
  · exact eval_X.symm

theorem evPt_injective : Function.Injective (evPt K) := by
  intro a b h
  have := ((Functor.main (P1 K) (.of K[X])).2.2.2.2.1 (.of K)).1 h
  have := congrArg (fun φ => φ (X : K[X])) this
  exact eval_X.symm.trans (this.trans eval_X)

/-- The point of `U` with `x ↦ a`. -/
noncomputable def ptU (a : K) : Pt K :=
  ⟨evPt K a ≫ iU K, by rw [Category.assoc, iU_toSpec, evPt_lineTo]⟩

/-- The point of `V` with `y ↦ b`. -/
noncomputable def ptV (b : K) : Pt K :=
  ⟨evPt K b ≫ iV K, by rw [Category.assoc, iV_toSpec, evPt_lineTo]⟩

/-- `Spec K` has one point, so a morphism goes to `U` or to `V`. -/
theorem pt_cases (u : Pt K) : (∃ a, u = ptU a) ∨ ∃ b, u = ptV b := by
  obtain ⟨u, hu⟩ := u
  have key : ∀ (k : line K ⟶ P1 K) [IsOpenImmersion k], k ≫ toSpec K = lineTo K →
      u default ∈ Set.range k → ∃ a, u = evPt K a ≫ k := by
    intro k _ hk h
    have hr : Set.range u ⊆ Set.range k := by
      rintro _ ⟨x, rfl⟩; rwa [Subsingleton.elim x default]
    have hf := IsOpenImmersion.lift_fac k u hr
    obtain ⟨a, ha⟩ := exists_evPt (IsOpenImmersion.lift k u hr)
      (by rw [← hk, ← Category.assoc, hf, hu])
    exact ⟨a, by rw [← ha, hf]⟩
  have : IsOpenImmersion (iU K) := (glued K).isOpenImmersion_i
  have : IsOpenImmersion (iV K) := (glued K).isOpenImmersion_j
  rcases (glued K).cover (u default) with h | h
  · obtain ⟨a, ha⟩ := key (iU K) (iU_toSpec K) h
    exact Or.inl ⟨a, Subtype.ext ha⟩
  · obtain ⟨b, hb⟩ := key (iV K) (iV_toSpec K) h
    exact Or.inr ⟨b, Subtype.ext hb⟩

theorem ptU_injective : Function.Injective (ptU (K := K)) := fun a b h => by
  have : IsOpenImmersion (iU K) := (glued K).isOpenImmersion_i
  exact evPt_injective ((cancel_mono (iU K)).1 (congrArg Subtype.val h))

theorem ptV_injective : Function.Injective (ptV (K := K)) := fun a b h => by
  have : IsOpenImmersion (iV K) := (glued K).isOpenImmersion_j
  exact evPt_injective ((cancel_mono (iV K)).1 (congrArg Subtype.val h))

/-- The point `x ↦ a` of `U` and the point `y ↦ b` of `V` are equal exactly if `a b = 1`. -/
theorem ptU_eq_ptV (a b : K) : ptU a = ptV b ↔ a * b = 1 := by
  constructor
  · intro h
    -- the common point lies in `U ∩ V = Spec K[x, x⁻¹]`
    have hw : evPt K a ≫ (glued K).i = evPt K b ≫ (glued K).j := congrArg Subtype.val h
    let v := (glued K).isPullback.lift _ _ hw
    have h1 : v ≫ incl K = evPt K a := (glued K).isPullback.lift_fst _ _ hw
    have h2 : v ≫ inclInv K = evPt K b := (glued K).isPullback.lift_snd _ _ hw
    obtain ⟨ψ, hψ⟩ := ((Functor.main (P1 K) (.of K[T;T⁻¹])).2.2.2.2.1 (.of K)).2 v
    rw [← hψ, incl, evPt, ← Spec.map_comp] at h1
    rw [← hψ, inclInv, evPt, ← Spec.map_comp] at h2
    have h3 := congrArg (fun φ => φ (X : K[X]))
      (((Functor.main (P1 K) (.of K[X])).2.2.2.2.1 (.of K)).1 h1)
    have h4 := congrArg (fun φ => φ (X : K[X]))
      (((Functor.main (P1 K) (.of K[X])).2.2.2.2.1 (.of K)).1 h2)
    have h5 : ψ (T 1) = a := by rw [← toLaurent_X]; exact h3.trans eval_X
    have h6 : ψ (T (-1)) = b := by
      rw [← invert_T, ← toLaurent_X]; exact h4.trans eval_X
    rw [← h5, ← h6, ← map_mul, ← T_add]
    simp
  · intro h
    let a' : Kˣ := ⟨a, b, h, (mul_comm b a).trans h⟩
    let v : Spec (.of K) ⟶ punctured K :=
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id K) a'))
    have h1 : v ≫ incl K = evPt K a := by
      rw [incl, evPt, ← Spec.map_comp]
      congr 1
      ext1
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · exact (eval₂_toLaurent _ _ _).trans (by simp)
      · exact (eval₂_toLaurent _ _ _).trans (by simp [a'])
    have h2 : v ≫ inclInv K = evPt K b := by
      rw [inclInv, evPt, ← Spec.map_comp]
      congr 1
      ext1
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · change LaurentPolynomial.eval₂ (RingHom.id K) a' (invert (toLaurent (C c))) = _
        rw [toLaurent_C, invert_C, LaurentPolynomial.eval₂_C]; simp
      · change LaurentPolynomial.eval₂ (RingHom.id K) a' (invert (toLaurent X)) = _
        rw [toLaurent_X, invert_T, eval₂_T]; simp [a']
    refine Subtype.ext ?_
    change evPt K a ≫ (glued K).i = evPt K b ≫ (glued K).j
    rw [← h1, ← h2, Category.assoc, Category.assoc, (glued K).isPullback.w]

/-- The line spanned by `(a, 1)`. -/
def lineU (a : K) : Projectivization K (K × K) := .mk K (a, 1) (by simp)

/-- The line spanned by `(1, b)`. -/
def lineV (b : K) : Projectivization K (K × K) := .mk K (1, b) (by simp)

theorem line_cases (L : Projectivization K (K × K)) : (∃ a, L = lineU a) ∨ ∃ b, L = lineV b := by
  induction L using Projectivization.ind with
  | h v hv =>
    obtain ⟨x, y⟩ := v
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx => hv (by rw [hx, hy]; rfl)
      exact Or.inr ⟨0, (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨x, by simp [hy]⟩⟩
    · exact Or.inl ⟨x / y, (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
        ⟨y, by simp [mul_div_cancel₀, hy]⟩⟩

theorem lineU_injective : Function.Injective (lineU (K := K)) := fun a b h => by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hc
  rw [← hc.1, hc.2, one_mul]

theorem lineV_injective : Function.Injective (lineV (K := K)) := fun a b h => by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hc
  rw [← hc.2, hc.1, one_mul]

/-- `(a, 1)` and `(1, b)` span the same line exactly if `a b = 1`. -/
theorem lineU_eq_lineV (a b : K) : lineU a = lineV b ↔ a * b = 1 := by
  rw [lineU, lineV, Projectivization.mk_eq_mk_iff']
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
  exact ⟨fun ⟨c, h1, h2⟩ => by rw [← h1, h2], fun h => ⟨a, rfl, h⟩⟩

/-- Two sets that are covered by two copies of `K` with the same identifications. -/
theorem exists_equiv {S α β : Type*} (p : S → α) (q : S → β) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : α ≃ β, ∀ x, e (p x) = q x := by
  have h1 : ∀ x, q (Function.surjInv hp (p x)) = q x := fun x =>
    (h _ _).1 (Function.surjInv_eq hp _)
  refine ⟨.ofBijective (fun z => q (Function.surjInv hp z)) ⟨fun z w hzw => ?_, fun w => ?_⟩, h1⟩
  · have := (h _ _).2 hzw
    rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at this
  · obtain ⟨x, rfl⟩ := hq w
    exact ⟨p x, h1 x⟩

/-- Step 3, part (c). -/
theorem exists_equiv_lines (K : Type u) [Field K] : ∃ e : Pt K ≃ Projectivization K (K × K),
    (∀ a, e (ptU a) = lineU a) ∧ ∀ b, e (ptV b) = lineV b := by
  obtain ⟨e, he⟩ := exists_equiv (S := K ⊕ K) (Sum.elim ptU ptV) (Sum.elim lineU lineV)
    (fun u => (pt_cases u).elim (fun ⟨a, h⟩ => ⟨.inl a, h.symm⟩) fun ⟨b, h⟩ => ⟨.inr b, h.symm⟩)
    (fun u => (line_cases u).elim (fun ⟨a, h⟩ => ⟨.inl a, h.symm⟩) fun ⟨b, h⟩ => ⟨.inr b, h.symm⟩)
    (by
      rintro (a | a) (b | b)
      · exact ptU_injective.eq_iff.trans lineU_injective.eq_iff.symm
      · exact (ptU_eq_ptV a b).trans (lineU_eq_lineV a b).symm
      · exact eq_comm.trans ((ptU_eq_ptV b a).trans ((lineU_eq_lineV b a).symm.trans eq_comm))
      · exact ptV_injective.eq_iff.trans lineV_injective.eq_iff.symm)
  exact ⟨e, fun a => he (.inl a), fun b => he (.inr b)⟩

/-- Certifies `geo.schemes.projective-line.proof`: the gluing, and parts (a), (b), (c). -/
theorem main :
    (∀ (A : Type u) [CommRing A],
      (Set.range (incl A) = {p : line A | (X : A[X]) ∉ p.asIdeal} ∧
        Set.range (inclInv A) = {p : line A | (X : A[X]) ∉ p.asIdeal} ∧
        IsPullback (incl A) (inclInv A) (iU A) (iV A)) ∧
      Function.Bijective (sharp (toSpec A)) ∧ (IsAffine (P1 A) ↔ Subsingleton A)) ∧
    ∀ (K : Type u) [Field K], ∃ e : Pt K ≃ Projectivization K (K × K),
      (∀ a, e (ptU a) = lineU a) ∧ ∀ b, e (ptV b) = lineV b :=
  ⟨fun A _ => ⟨⟨range_incl A, range_inclInv A, (glued A).isPullback⟩, sharp_toSpec_bijective,
    isAffine_iff⟩, fun K _ => exists_equiv_lines K⟩

end Arche.Lessons.Schemes.ProjectiveLine
