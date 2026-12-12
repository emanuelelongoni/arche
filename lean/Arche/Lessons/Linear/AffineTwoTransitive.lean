import Mathlib

/-!
Certificates for the affine two-transitivity criterion and the affine-line holomorph boundary.

The affine group with linear part in `H` is modelled as the subgroup of Mathlib's group
`V ≃ᵃ[F] V` of affine automorphisms whose linear part lies in `H`. Two-transitivity is stated
with explicit quantifiers over ordered pairs of distinct points.
-/

namespace Arche.Lessons.Linear.AffineTwoTransitive

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The affine automorphisms of `V` whose linear part lies in `H`. -/
def affineGroup (H : Subgroup (V ≃ₗ[F] V)) : Subgroup (V ≃ᵃ[F] V) :=
  H.comap AffineEquiv.linearHom

/-- Source: grp.linear.affine-group-with-linear-part. The elements are exactly the maps
`v ↦ h v + b` with `h ∈ H`. -/
theorem mem_affineGroup_iff (H : Subgroup (V ≃ₗ[F] V)) (f : V ≃ᵃ[F] V) :
    f ∈ affineGroup H ↔ ∃ h ∈ H, ∃ b : V, ∀ v, f v = h v + b := by
  constructor
  · intro hf
    refine ⟨f.linear, hf, f 0, fun v => ?_⟩
    have := f.map_vadd (0 : V) v
    simpa using this
  · rintro ⟨h, hh, b, hf⟩
    have hb : f 0 = b := by simpa using hf 0
    have : f.linear = h := by
      ext v
      have := f.map_vadd (0 : V) v
      simp only [vadd_eq_add, add_zero] at this
      rw [hf v, hb] at this
      exact (add_right_cancel this).symm
    change f.linear ∈ H
    rw [this]
    exact hh

/-- The composite `t_{x'} ∘ h ∘ t_{-x}` used in the criterion. -/
def throughZero (h : V ≃ₗ[F] V) (x x' : V) : V ≃ᵃ[F] V :=
  (AffineEquiv.constVAdd F V (-x)).trans (h.toAffineEquiv.trans (AffineEquiv.constVAdd F V x'))

theorem throughZero_apply (h : V ≃ₗ[F] V) (x x' v : V) :
    throughZero h x x' v = h (v - x) + x' := by
  simp [throughZero, sub_eq_neg_add, add_comm]

theorem throughZero_mem (H : Subgroup (V ≃ₗ[F] V)) {h : V ≃ₗ[F] V} (hh : h ∈ H) (x x' : V) :
    throughZero h x x' ∈ affineGroup H := by
  rw [mem_affineGroup_iff]
  refine ⟨h, hh, x' - h x, fun v => ?_⟩
  rw [throughZero_apply, map_sub]
  abel

/-- Source: grp.linear.affine-stabiliser-of-zero, part 1. Translations lie in the group for
every `H` and carry any point to any other. -/
theorem translationsTransitive (H : Subgroup (V ≃ₗ[F] V)) (v w : V) :
    ∃ f ∈ affineGroup H, f v = w := by
  refine ⟨throughZero 1 v w, throughZero_mem H H.one_mem v w, ?_⟩
  rw [throughZero_apply]
  simp

/-- Source: grp.linear.affine-stabiliser-of-zero, part 2. An element fixes `0` exactly when it
is an element of `H`, acting linearly. -/
theorem stabiliserOfZero (H : Subgroup (V ≃ₗ[F] V)) (f : V ≃ᵃ[F] V) :
    (f ∈ affineGroup H ∧ f 0 = 0) ↔ ∃ h ∈ H, ∀ v, f v = h v := by
  rw [mem_affineGroup_iff]
  constructor
  · rintro ⟨⟨h, hh, b, hf⟩, h0⟩
    have hb : b = 0 := by simpa [hf 0] using h0
    exact ⟨h, hh, fun v => by simpa [hb] using hf v⟩
  · rintro ⟨h, hh, hf⟩
    exact ⟨⟨h, hh, 0, fun v => by simpa using hf v⟩, by simpa using hf 0⟩

/-- Source: grp.linear.affine-stabiliser-of-zero, part 3. An element fixes `p` exactly when it
is `v ↦ h (v - p) + p` for some `h ∈ H`. -/
theorem stabiliserOfPoint (H : Subgroup (V ≃ₗ[F] V)) (f : V ≃ᵃ[F] V) (p : V) :
    (f ∈ affineGroup H ∧ f p = p) ↔ ∃ h ∈ H, ∀ v, f v = h (v - p) + p := by
  rw [mem_affineGroup_iff]
  constructor
  · rintro ⟨⟨h, hh, b, hf⟩, hp⟩
    refine ⟨h, hh, fun v => ?_⟩
    have hb : b = p - h p := by rw [hf p] at hp; exact eq_sub_of_add_eq' hp
    rw [hf v, hb, map_sub]
    abel
  · rintro ⟨h, hh, hf⟩
    refine ⟨⟨h, hh, p - h p, fun v => ?_⟩, by simpa using hf p⟩
    rw [hf v, map_sub]
    abel

/-- Source: grp.linear.affine-two-transitive-criterion and its proof through the stabiliser
of zero. The affine group with linear part in `H` carries any ordered pair of distinct points to
any other exactly when `H` carries any non-zero vector to any other. -/
theorem affineTwoTransitiveCriterion (H : Subgroup (V ≃ₗ[F] V)) :
    (∀ x y x' y' : V, x ≠ y → x' ≠ y' → ∃ f ∈ affineGroup H, f x = x' ∧ f y = y') ↔
      (∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h v = w) := by
  constructor
  · intro h2 v w hv hw
    obtain ⟨f, hf, f0, fv⟩ := h2 0 v 0 w hv.symm hw.symm
    obtain ⟨h, hh, hfh⟩ := (stabiliserOfZero H f).mp ⟨hf, f0⟩
    exact ⟨h, hh, by rw [← hfh v, fv]⟩
  · intro h1 x y x' y' hxy hxy'
    obtain ⟨h, hh, hv⟩ := h1 (y - x) (y' - x') (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxy'.symm)
    refine ⟨throughZero h x x', throughZero_mem H hh x x', ?_, ?_⟩
    · rw [throughZero_apply]; simp
    · rw [throughZero_apply, hv]; abel

/-- The vector-to-vector step: an invertible linear map carries any non-zero vector to any
other. Mathlib proves it for every vector space by extending a map between two lines. -/
theorem linearEquivTransitiveOnNonzero (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ h : V ≃ₗ[F] V, h v = w := by
  let e : (F ∙ v) ≃ₗ[F] (F ∙ w) :=
    (LinearEquiv.toSpanNonzeroSingleton F V v hv).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton F V w hw
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, ?_⟩
  have hv1 : LinearEquiv.toSpanNonzeroSingleton F V v hv 1 = ⟨v, Submodule.mem_span_singleton_self v⟩ :=
    LinearEquiv.toSpanNonzeroSingleton_one F V v hv
  have he : e ⟨v, Submodule.mem_span_singleton_self v⟩ = ⟨w, Submodule.mem_span_singleton_self w⟩ := by
    rw [← hv1]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact LinearEquiv.toSpanNonzeroSingleton_one F V w hw
  have := hg ⟨v, Submodule.mem_span_singleton_self v⟩
  rw [he] at this
  exact this.symm

/-- Source: grp.linear.affine-general-linear-two-transitive. Stated for the coordinate space
`Fin n → F`; the linear parts are all invertible linear maps. -/
theorem affineGeneralLinearTwoTransitive (n : ℕ) (x y x' y' : Fin n → F)
    (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∃ f ∈ affineGroup (⊤ : Subgroup ((Fin n → F) ≃ₗ[F] (Fin n → F))), f x = x' ∧ f y = y' :=
  (affineTwoTransitiveCriterion ⊤).mpr
    (fun v w hv hw => by
      obtain ⟨h, hh⟩ := linearEquivTransitiveOnNonzero (F := F) v w hv hw
      exact ⟨h, Subgroup.mem_top h, hh⟩)
    x y x' y' hxy hxy'

/-- Source: grp.linear.eg-affine-criterion-over-f5-and-f4, item 3. Over a prime field every
additive map is multiplication by its value at `1`. -/
theorem additiveMapOfPrimeFieldIsScalar (p : ℕ) [Fact p.Prime] (φ : ZMod p →+ ZMod p)
    (x : ZMod p) : φ x = φ 1 * x := by
  have hx : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  rw [hx, ← nsmul_one (x.val), map_nsmul, nsmul_eq_mul, mul_comm]
  simp

/-- Source: grp.linear.false-affine-line-is-holomorph-for-prime-powers.witness. In a field with
four elements, squaring is an additive automorphism that is not multiplication by any element. -/
theorem squaringOnFieldOfFourNotScalar (K : Type*) [Field K] [Fintype K]
    (hK : Fintype.card K = 4) :
    ∃ φ : K ≃+ K, (∀ x, φ x = x ^ 2) ∧ ∀ a : K, ∃ x, φ x ≠ a * x := by
  classical
  have h4 : (4 : K) = 0 := by
    have := FiniteField.cast_card_eq_zero K
    rw [hK] at this
    exact_mod_cast this
  have h2 : (2 : K) = 0 := by
    have : (2 : K) * 2 = 0 := by rw [← h4]; norm_num
    exact mul_self_eq_zero.mp this
  have hadd : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    linear_combination (x * y) * h2
  have hinj : Function.Injective (fun x : K => x ^ 2) := by
    intro x y hxy
    have hxy' : x ^ 2 = y ^ 2 := hxy
    have : (x - y) ^ 2 = 0 := by
      linear_combination hxy' + (y ^ 2 - x * y) * h2
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  let e : K ≃ K := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨{ e with map_add' := hadd }, fun x => rfl, fun a => ?_⟩
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have ha : a = 1 := by
    have := hcon 1
    change (1 : K) ^ 2 = a * 1 at this
    simpa using this.symm
  have hall : ∀ x : K, x = 0 ∨ x = 1 := by
    intro x
    have := hcon x
    change x ^ 2 = a * x at this
    rw [ha, one_mul] at this
    have h0 : x * (x - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hle : Fintype.card K ≤ 2 := by
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := by
      intro x _
      rcases hall x with h | h <;> simp [h]
    calc Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ ({0, 1} : Finset K).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  omega

end Arche.Lessons.Linear.AffineTwoTransitive
