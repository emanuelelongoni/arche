import Arche.Lessons.Transcendental.ClosedExtension
import Arche.Lessons.InfiniteSets.Algebraic
import Mathlib.FieldTheory.PrimeField
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.Cardinal

/-!
# Steinitz's classification of large closed fields (`fld.transcendental.steinitz.proof`)

The prime field of `L` is the smallest subfield `⊥ : Subfield L`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Transcendental.Steinitz

open IntermediateField Cardinal Arche.Lessons.Transcendental.Basis

universe u v w

/-! ### Step 1 -/

/-- Step 1. The elements of `F(S)` are quotients of polynomials in elements of `S`. -/
theorem card_adjoin_le {F L : Type v} [Field F] [Field L] [Algebra F L] [Countable F]
    (S : Set L) : #(adjoin F S) ≤ max #S ℵ₀ := by
  have hP : #(MvPolynomial S F) ≤ max #S ℵ₀ :=
    MvPolynomial.cardinalMk_le_max.trans (max_le
      (max_le ((mk_le_aleph0 (α := F)).trans (le_max_right _ _)) (le_max_left _ _))
      (le_max_right _ _))
  choose r s h using fun x : adjoin F S => (mem_adjoin_iff F (x : L)).mp x.2
  have hinj : Function.Injective fun x => (r x, s x) := by
    intro x y hxy
    rw [Prod.mk.injEq] at hxy
    exact Subtype.ext (by rw [h x, h y, hxy.1, hxy.2])
  calc #(adjoin F S) ≤ #(MvPolynomial S F × MvPolynomial S F) := mk_le_of_injective hinj
    _ = #(MvPolynomial S F) * #(MvPolynomial S F) := by simp
    _ ≤ max #S ℵ₀ * max #S ℵ₀ := mul_le_mul' hP hP
    _ = max #S ℵ₀ := mul_eq_self (le_max_right _ _)

/-- Step 1. A nonzero polynomial has finitely many roots. -/
theorem finite_roots {E L : Type*} [Field E] [Field L] [Algebra E L] (p : Polynomial E) :
    {x : L | p ≠ 0 ∧ Polynomial.aeval x p = 0}.Finite :=
  (p.rootSet_finite L).subset fun _ hx => Polynomial.mem_rootSet.mpr hx

/-- Step 1. Every element of `L` is one of the finitely many roots of a nonzero polynomial over
`F(S)`, so `|L| ≤ max(|S|, ℵ₀)`. -/
theorem card_le {F L : Type v} [Field F] [Field L] [Algebra F L] [Countable F] {S : Set L}
    (hS : ∀ x : L, IsAlgebraic (adjoin F S) x) : #L ≤ max #S ℵ₀ := by
  let E := adjoin F S
  have hE : #(Polynomial E) ≤ max #S ℵ₀ :=
    Polynomial.cardinalMk_le_max.trans (max_le (card_adjoin_le S) (le_max_right _ _))
  let R : Polynomial E → Set L := fun p => {x | p ≠ 0 ∧ Polynomial.aeval x p = 0}
  have hR : ∀ p, (R p).Finite := fun p => finite_roots p
  have hall : (⋃ p, R p) = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨p, hp, h0⟩ := hS x
    exact Set.mem_iUnion.mpr ⟨p, hp, h0⟩
  calc #L = #(⋃ p, R p) := by rw [hall, mk_univ]
    _ ≤ sum fun p => #(R p) := mk_iUnion_le_sum_mk
    _ ≤ sum fun _ : Polynomial E => ℵ₀ := sum_le_sum _ _ fun p => (hR p).mk_lt_aleph0.le
    _ = #(Polynomial E) * ℵ₀ := by simp
    _ ≤ max #S ℵ₀ * max #S ℵ₀ := mul_le_mul' hE (le_max_right _ _)
    _ = max #S ℵ₀ := mul_eq_self (le_max_right _ _)

/-- Step 1 in the form of the prose. -/
theorem counting {F L : Type v} [Field F] [Field L] [Algebra F L] [Countable F] {S : Set L}
    (hS : ∀ x : L, IsAlgebraic (adjoin F S) x) :
    (S.Infinite → #L ≤ #S) ∧ (S.Finite → Countable L) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.to_subtype
    exact (card_le hS).trans (max_eq_left (aleph0_le_mk S)).le
  · exact mk_le_aleph0_iff.mp ((card_le hS).trans (max_le h.mk_lt_aleph0.le le_rfl))

/-! ### Step 2 -/

/-- The prime field is a copy of `ℚ` or of `ℤ/p`. -/
theorem prime_field (L : Type v) [Field L] :
    (ringChar L = 0 → Nonempty ((⊥ : Subfield L) ≃+* ℚ)) ∧
    ∀ p : ℕ, ringChar L = p → p ≠ 0 → Nonempty ((⊥ : Subfield L) ≃+* ZMod p) := by
  refine ⟨fun h => ?_, fun p h hp => ?_⟩
  · have : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp h
    exact ⟨Subfield.botEquivRat L⟩
  · subst h
    have : Fact (ringChar L).Prime := ⟨(CharP.char_is_prime_or_zero L _).resolve_right hp⟩
    let := ZMod.algebra L (ringChar L)
    exact ⟨Subfield.botEquivZMod L (ringChar L)⟩

theorem prime_field_countable (L : Type v) [Field L] : Countable (⊥ : Subfield L) := by
  by_cases h : ringChar L = 0
  · obtain ⟨e⟩ := (prime_field L).1 h
    exact e.injective.countable
  · obtain ⟨e⟩ := (prime_field L).2 _ rfl h
    have : NeZero (ringChar L) := ⟨h⟩
    exact e.injective.countable

/-- Step 2 over any countable field. A transcendence basis of an uncountable field has the size
of the field. -/
theorem card_basis {F L : Type v} [Field F] [Field L] [Algebra F L] [Countable F]
    [Uncountable L] {B : Set L} (hB : IsTranscendenceBasis F ((↑) : B → L)) : #B = #L := by
  obtain ⟨h1, h2⟩ := counting (isBasis_iff.mp hB).2
  have hinf : B.Infinite := fun hf => not_countable_iff.mpr ‹_› (h2 hf)
  exact le_antisymm (mk_set_le B) (h1 hinf)

/-! ### Step 3 -/

/-- Step 3, part (b), for fields in any two universes. -/
theorem classification {L : Type v} {M : Type w} [Field L] [Field M] [IsAlgClosed L]
    [IsAlgClosed M] [Uncountable L] [Uncountable M] (hchar : ringChar L = ringChar M)
    (hcard : lift.{w} #L = lift.{v} #M) : Nonempty (L ≃+* M) := by
  have := prime_field_countable L
  have := prime_field_countable M
  obtain ⟨B, hB⟩ := exists_basis_univ (⊥ : Subfield L) L
  obtain ⟨C, hC⟩ := exists_basis_univ (⊥ : Subfield M) M
  have hσ : Nonempty ((⊥ : Subfield L) ≃+* (⊥ : Subfield M)) := by
    by_cases h : ringChar L = 0
    · obtain ⟨e⟩ := (prime_field L).1 h
      obtain ⟨e'⟩ := (prime_field M).1 (hchar ▸ h)
      exact ⟨e.trans e'.symm⟩
    · obtain ⟨e⟩ := (prime_field L).2 _ rfl h
      obtain ⟨e'⟩ := (prime_field M).2 _ hchar.symm h
      exact ⟨e.trans e'.symm⟩
  obtain ⟨σ⟩ := hσ
  have hβ : Nonempty (B ≃ C) := lift_mk_eq'.mp (by rw [card_basis hB, card_basis hC, hcard])
  obtain ⟨β⟩ := hβ
  obtain ⟨τ, -⟩ := ClosedExtension.closed_extension hB hC σ β
  exact ⟨τ⟩

/-! ### Step 4 -/

section closure
variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- The field of all elements of `Ω` that are algebraic over `K(S)`. -/
noncomputable def relClosure (K : Type u) {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) : IntermediateField K Ω :=
  (algebraicClosure (adjoin K S) Ω).restrictScalars K

theorem mem_relClosure {S : Set Ω} {x : Ω} :
    x ∈ relClosure K S ↔ IsAlgebraic (adjoin K S) x := mem_algebraicClosure_iff

/-- A polynomial over this field has a root in `Ω`, and the root is algebraic over `K(S)`. -/
theorem relClosure_closed [IsAlgClosed Ω] (S : Set Ω) : IsAlgClosed (relClosure K S) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap (relClosure K S) Ω) p
    hp.degree_pos.ne'
  have hzR : z ∈ relClosure K S := mem_relClosure.mpr
    (Degree.isAlgebraic_through (adjoin K S) (R := relClosure K S)
      (fun r => mem_relClosure.mp r.2) ⟨p, hp.ne_zero, hz⟩)
  refine ⟨⟨z, hzR⟩, Subtype.ext ?_⟩
  rw [← Polynomial.eval₂_id]
  change algebraMap (relClosure K S) Ω _ = _
  rw [Polynomial.hom_eval₂]
  exact hz

/-- An independent set `S` is a transcendence basis of the field of all elements that are
algebraic over `K(S)`. -/
theorem relClosure_basis {S : Set Ω} (hS : AlgebraicIndependent K ((↑) : S → Ω)) :
    IsTranscendenceBasis K
      ((↑) : ↥((↑) ⁻¹' S : Set (relClosure K S)) → relClosure K S) := by
  set A := relClosure K S
  set S' : Set A := (↑) ⁻¹' S
  have himg : (Subtype.val '' S' : Set Ω) = S := by
    ext s
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hs =>
      ⟨⟨s, mem_relClosure.mpr (isAlgebraic_mem hs)⟩, hs, rfl⟩⟩
  refine isBasis_iff.mpr ⟨AlgebraicIndependent.of_comp A.val ?_, fun x => ?_⟩
  · exact hS.comp (fun s : S' => (⟨s, s.2⟩ : S)) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun s : S => (s : Ω)) h))
  · obtain ⟨p, hp, h0⟩ := mem_relClosure.mp x.2
    have he : adjoin K S = lift (adjoin K S') := by rw [lift_adjoin, himg]
    let i : adjoin K S →+* adjoin K S' :=
      ((equivOfEq he).trans (liftAlgEquiv (adjoin K S')).symm).toRingEquiv.toRingHom
    refine ⟨p.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hp, ?_⟩
    apply (algebraMap A Ω).injective
    rw [map_zero, ← h0, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    rfl

end closure

/-- Step 4, part (c). -/
theorem countable_fields : ∃ L₀ L₁ : Subfield ℂ, Countable L₀ ∧ Countable L₁ ∧
    IsAlgClosed L₀ ∧ IsAlgClosed L₁ ∧ IsEmpty (L₀ ≃+* L₁) := by
  -- a transcendental number
  obtain ⟨t, ht⟩ : ∃ t : ℂ, Transcendental ℚ t := by
    obtain ⟨-, -, h⟩ := InfiniteSets.Algebraic.cantor
    by_contra! hn
    refine h (Set.countable_empty.mono fun x hx => hx ?_)
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hn (x : ℂ))
  have ht1 : AlgebraicIndependent ℚ ((↑) : ↥({t} : Set ℂ) → ℂ) :=
    (algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set ℂ))).mpr ht
  have h0 : AlgebraicIndependent ℚ ((↑) : ↥(∅ : Set ℂ) → ℂ) := algebraicIndependent_empty
  have hb0 := relClosure_basis h0
  have hb1 := relClosure_basis ht1
  refine ⟨(relClosure ℚ ∅).toSubfield, (relClosure ℚ {t}).toSubfield, ?_, ?_,
    relClosure_closed ∅, relClosure_closed {t}, ⟨fun e => ?_⟩⟩
  · exact (counting (isBasis_iff.mp hb0).2).2
      ((Set.finite_empty).preimage Subtype.val_injective.injOn)
  · exact (counting (isBasis_iff.mp hb1).2).2
      ((Set.finite_singleton t).preimage Subtype.val_injective.injOn)
  · -- an isomorphism carries the empty basis to `L₁`
    let e' : relClosure ℚ (∅ : Set ℂ) ≃ₐ[ℚ] relClosure ℚ ({t} : Set ℂ) :=
      AlgEquiv.ofCommutes e fun q => map_ratCast e q
    have halg : ∀ x : relClosure ℚ (∅ : Set ℂ), IsAlgebraic ℚ x := by
      have h := (isBasis_iff.mp hb0).2
      intro x
      have hx := h x
      rw [Set.preimage_empty, adjoin_empty] at hx
      exact hx.restrictScalars ℚ
    have hb1' : IsTranscendenceBasis ℚ
        ((↑) : ↥(∅ : Set (relClosure ℚ ({t} : Set ℂ))) → relClosure ℚ ({t} : Set ℂ)) :=
      isBasis_iff.mpr ⟨algebraicIndependent_empty, fun x => by
        have := (halg (e'.symm x)).algHom e'.toAlgHom
        simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at this
        exact this.tower_top _⟩
    have hc := card_eq hb1' hb1
    rw [mk_eq_zero, eq_comm, mk_eq_zero_iff] at hc
    exact hc.false ⟨⟨t, mem_relClosure.mpr (isAlgebraic_mem rfl)⟩, rfl⟩

/-- `fld.transcendental.steinitz.proof`. (a) A transcendence basis of an uncountable field over
its prime field has the size of the field. (b) Uncountable algebraically closed fields with the
same characteristic and the same size are isomorphic. (c) There are two countable algebraically
closed subfields of `ℂ` that are not isomorphic. -/
theorem steinitz :
    (∀ (L : Type v) [Field L] [Uncountable L] (B : Set L),
      IsTranscendenceBasis (⊥ : Subfield L) ((↑) : B → L) → #B = #L) ∧
    (∀ (L : Type v) (M : Type w) [Field L] [Field M] [IsAlgClosed L] [IsAlgClosed M]
      [Uncountable L] [Uncountable M], ringChar L = ringChar M →
      lift.{w} #L = lift.{v} #M → Nonempty (L ≃+* M)) ∧
    ∃ L₀ L₁ : Subfield ℂ, Countable L₀ ∧ Countable L₁ ∧
      IsAlgClosed L₀ ∧ IsAlgClosed L₁ ∧ IsEmpty (L₀ ≃+* L₁) := by
  refine ⟨fun L _ _ B hB => ?_, fun L M _ _ _ _ _ _ h1 h2 => classification h1 h2,
    countable_fields⟩
  have := prime_field_countable L
  exact card_basis hB

/-- The remark after the statement: an algebraically closed field of characteristic `0` with the
size of `ℝ` is isomorphic to `ℂ`. -/
theorem isomorphic_complex {L : Type v} [Field L] [IsAlgClosed L] [CharZero L]
    (h : #L = lift.{v} #ℝ) : Nonempty (L ≃+* ℂ) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hu : Uncountable L := by
    rw [← aleph0_lt_mk_iff, h, mk_real]
    simpa using aleph0_lt_continuum
  refine classification ?_ ?_
  · rw [ringChar.eq_zero, ringChar.eq_zero]
  · rw [h, mk_real, mk_complex]
    simp

end Arche.Lessons.Transcendental.Steinitz
