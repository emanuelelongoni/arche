import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Tactic

/-! # Inertia groups generate the Galois group (`nt.kronecker-weber.inertia.proof`)

`Q.inertia Gal(K/ℚ)` is the group of all `σ` with `σ x - x ∈ Q` for all integers `x` of `K`. -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Inertia

open NumberField Ideal

section Two

variable (K' K : Type*) [Field K'] [NumberField K'] [Field K] [NumberField K] [Algebra K' K]
  [IsGalois ℚ K'] [IsGalois ℚ K]

/-- The number of elements of an inertia group is the exponent `e(Q | p)`. -/
theorem card_inertia (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    Nat.card (Q.inertia Gal(K/ℚ)) = Q.ramificationIdx ℤ := by
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  rw [card_inertia_eq_ramificationIdxIn (Q.under ℤ) Q,
    ramificationIdxIn_eq_ramificationIdx (Q.under ℤ) Q Gal(K/ℚ)]

omit [IsGalois ℚ K'] [IsGalois ℚ K] in
/-- The same over the smaller field: the inertia group for `K / K'` has `e(Q | Q')` elements. -/
theorem card_inertia_rel [IsGalois K' K] (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    Nat.card (Q.inertia Gal(K/K')) = Q.ramificationIdx (𝓞 K') := by
  have := IsGaloisGroup.of_isFractionRing Gal(K/K') (𝓞 K') (𝓞 K) K' K
  rw [card_inertia_eq_ramificationIdxIn (Q.under (𝓞 K')) Q,
    ramificationIdxIn_eq_ramificationIdx (Q.under (𝓞 K')) Q Gal(K/K')]

omit [IsGalois ℚ K] in
theorem restrict_smul (σ : Gal(K/ℚ)) (x : 𝓞 K') :
    algebraMap (𝓞 K') (𝓞 K) (AlgEquiv.restrictNormalHom K' σ • x) =
      σ • algebraMap (𝓞 K') (𝓞 K) x := by
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormal_commutes σ K' (x : K')

omit [IsGalois ℚ K] in
/-- Step 1, first half: the image of `I` lies in `I'`. -/
theorem map_le (Q : Ideal (𝓞 K)) :
    (Q.inertia Gal(K/ℚ)).map (AlgEquiv.restrictNormalHom K') ≤
      (Q.under (𝓞 K')).inertia Gal(K'/ℚ) := by
  rintro _ ⟨σ, hσ, rfl⟩ x
  change algebraMap (𝓞 K') (𝓞 K) _ ∈ Q
  rw [map_sub, restrict_smul]
  exact hσ _

omit [IsGalois ℚ K] in
/-- Step 1, the kernel of `I → I'` is the inertia group of `Q` for `K / K'`. -/
theorem card_ker [IsGalois K' K] (Q : Ideal (𝓞 K)) :
    Nat.card (((AlgEquiv.restrictNormalHom K').comp (Q.inertia Gal(K/ℚ)).subtype).ker) =
      Nat.card (Q.inertia Gal(K/K')) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun τ => ⟨⟨τ.1.restrictScalars ℚ, fun x => τ.2 x⟩, ?_⟩)
    ⟨?_, ?_⟩)
  · rw [MonoidHom.mem_ker]
    ext x
    apply (algebraMap K' K).injective
    exact (AlgEquiv.restrictNormal_commutes _ K' x).trans (τ.1.commutes x)
  · intro a b h
    ext x
    exact congrArg (fun t => t.1.1 x) h
  · rintro ⟨⟨σ, hσ⟩, h⟩
    refine ⟨⟨AlgEquiv.ofCommutes σ.toRingEquiv fun x => ?_, fun x => hσ x⟩, ?_⟩
    · have := AlgEquiv.restrictNormal_commutes σ K' x
      have h' : σ.restrictNormal K' = 1 := h
      rw [h'] at this
      exact this.symm
    · rfl

/-- **Part (a)** of `nt.kronecker-weber.inertia`: the restriction maps the inertia group of `Q`
onto the inertia group of `Q' = Q ∩ K'`. The image has `e(Q|p) / e(Q|Q') = e(Q'|p)` elements. -/
theorem partA (Q : Ideal (𝓞 K)) [Q.IsPrime] :
    (Q.inertia Gal(K/ℚ)).map (AlgEquiv.restrictNormalHom K') =
      (Q.under (𝓞 K')).inertia Gal(K'/ℚ) := by
  have : IsGalois K' K := IsGalois.tower_top_of_isGalois ℚ K' K
  apply Subgroup.eq_of_le_of_card_ge (map_le K' K Q)
  set f := (AlgEquiv.restrictNormalHom K').comp (Q.inertia Gal(K/ℚ)).subtype with hf
  have h1 : f.range = (Q.inertia Gal(K/ℚ)).map (AlgEquiv.restrictNormalHom K') := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype]
  have h2 : Nat.card f.ker * Nat.card f.range = Nat.card (Q.inertia Gal(K/ℚ)) := by
    rw [← Subgroup.card_mul_index f.ker, Subgroup.index_ker]
  have h3 := ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K')) Q
  rw [card_ker, card_inertia_rel, card_inertia, h3, mul_comm] at h2
  rw [← h1, card_inertia]
  exact (Nat.eq_of_mul_eq_mul_right (Q.ramificationIdx_pos (𝓞 K')) h2).ge

end Two

section One

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- A prime number is unramified if and only if the inertia groups above it are trivial. -/
theorem unramified_iff {p : ℕ} : Algebra.IsUnramifiedIn (𝓞 K) (span {(p : ℤ)}) ↔
    ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime], Q.LiesOver (span {(p : ℤ)}) → Q.inertia Gal(K/ℚ) = ⊥ := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  refine forall_congr' fun Q => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← card_inertia, Subgroup.card_eq_one]

/-- The subgroup that the inertia groups of all prime ideals `Q ≠ 0` generate. -/
def gen : Subgroup Gal(K/ℚ) := ⨆ Q : {Q : Ideal (𝓞 K) // Q.IsPrime ∧ Q ≠ ⊥}, Q.1.inertia Gal(K/ℚ)

open Pointwise in
omit [IsGalois ℚ K] in
/-- Step 2: `H` is normal, since `τ I τ⁻¹` is the inertia group of `τ(Q)`. -/
theorem gen_normal : (gen K).Normal := by
  refine ⟨fun g hg τ => ?_⟩
  suffices (gen K).map (MulAut.conj τ : Gal(K/ℚ) →* Gal(K/ℚ)) ≤ gen K from this ⟨g, hg, rfl⟩
  rw [gen, Subgroup.map_iSup]
  refine iSup_le fun Q => ?_
  rw [← inertia_smul]
  have := Q.2.1
  refine le_iSup (fun Q : {Q : Ideal (𝓞 K) // Q.IsPrime ∧ Q ≠ ⊥} => Q.1.inertia Gal(K/ℚ))
    ⟨τ • Q.1, inferInstance, fun h => Q.2.2 ?_⟩
  rw [← inv_smul_smul τ Q.1, h]
  simp

/-- **Part (b)** of `nt.kronecker-weber.inertia`: the inertia groups generate the Galois group. -/
theorem partB : gen K = ⊤ := by
  have := gen_normal K
  let K' := IntermediateField.fixedField (gen K)
  have : IsGalois ℚ K' := IsGalois.of_fixedField_normal_subgroup (gen K)
  -- all inertia groups of `K'` are trivial
  have h1 (Q' : Ideal (𝓞 K')) [Q'.IsPrime] (h0 : Q' ≠ ⊥) : Q'.inertia Gal(K'/ℚ) = ⊥ := by
    obtain ⟨Q, hQ, hQ'⟩ := (inferInstance : Nonempty (Q'.primesOver (𝓞 K)))
    have hover := hQ'.over
    rw [hover, ← partA K' K Q, eq_bot_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [Subgroup.mem_bot]
    have hσ' : σ ∈ gen K :=
      le_iSup (fun Q : {Q : Ideal (𝓞 K) // Q.IsPrime ∧ Q ≠ ⊥} => Q.1.inertia Gal(K/ℚ))
        ⟨Q, hQ, fun h => h0 (by rw [hover, h]; exact under_bot _ _)⟩ hσ
    exact (AlgEquiv.restrictNormal_eq_one_iff K' σ).2 fun x hx => hx ⟨σ, hσ'⟩
  -- so no prime number is ramified in `K'`, and `K' = ℚ`
  have h2 : Module.finrank ℚ K' = 1 := by
    by_contra h
    obtain ⟨p, hp, h⟩ := exists_not_isUnramifiedIn (𝒪 := 𝓞 K') h
    refine h ((unramified_iff K').2 fun Q' _ hQ' => h1 Q' fun h0 => ?_)
    have := hQ'.over
    rw [h0, under_bot, span_singleton_eq_bot] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have h3 : K' = ⊥ := IntermediateField.finrank_eq_one_iff.1 h2
  rw [← IntermediateField.fixingSubgroup_fixedField (gen K)]
  change K'.fixingSubgroup = ⊤
  rw [h3, IntermediateField.fixingSubgroup_bot]

/-- **Part (c)**, first sentence: for a commutative group the inertia group depends only on `p`. -/
theorem partC_unique (hG : ∀ a b : Gal(K/ℚ), a * b = b * a) (p : ℕ) (Q₁ Q₂ : Ideal (𝓞 K))
    [Q₁.IsPrime] [Q₂.IsPrime] [Q₁.LiesOver (span {(p : ℤ)})] [Q₂.LiesOver (span {(p : ℤ)})] :
    Q₁.inertia Gal(K/ℚ) = Q₂.inertia Gal(K/ℚ) := by
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  obtain ⟨τ, rfl⟩ := exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) Q₁ Q₂ Gal(K/ℚ)
  rw [inertia_smul]
  ext σ
  rw [Subgroup.mem_map]
  constructor
  · exact fun h => ⟨σ, h, by simp [hG τ σ]⟩
  · rintro ⟨ρ, h, rfl⟩
    simpa [hG τ ρ] using h

end One

section Composite

variable {Ω : Type*} [Field Ω] [CharZero Ω] (K₁ K₂ : IntermediateField ℚ Ω)
  [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ K₂] [IsGalois ℚ K₁] [IsGalois ℚ K₂]

omit [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ K₂] in
/-- Restriction maps the group of `K₁K₂` injectively to the product. -/
theorem restrict_injective (E : IntermediateField ℚ Ω) (hE : E = K₁ ⊔ K₂)
    [Algebra K₁ E] [Algebra K₂ E]
    (h₁ : ∀ x : K₁, ((algebraMap K₁ E x : E) : Ω) = x)
    (h₂ : ∀ x : K₂, ((algebraMap K₂ E x : E) : Ω) = x)
    (σ : Gal(E/ℚ)) (s₁ : AlgEquiv.restrictNormalHom K₁ σ = 1)
    (s₂ : AlgEquiv.restrictNormalHom K₂ σ = 1) : σ = 1 := by
  have key : E ≤ IntermediateField.map E.val (IntermediateField.fixedField (Subgroup.zpowers σ)) := by
    have fix {x : E} (hx : σ x = x) : (x : Ω) ∈
        IntermediateField.map E.val (IntermediateField.fixedField (Subgroup.zpowers σ)) := by
      refine ⟨x, ?_, rfl⟩
      rintro ⟨g, hg⟩
      have : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(E/ℚ) x := by
        rw [Subgroup.zpowers_le]; exact hx
      exact this hg
    conv_lhs => rw [hE]
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [show x = _ from (h₁ ⟨x, hx⟩).symm]
      refine fix ?_
      have := AlgEquiv.restrictNormal_commutes σ K₁ ⟨x, hx⟩
      rw [show σ.restrictNormal K₁ = 1 from s₁] at this
      exact this.symm
    · rw [show x = _ from (h₂ ⟨x, hx⟩).symm]
      refine fix ?_
      have := AlgEquiv.restrictNormal_commutes σ K₂ ⟨x, hx⟩
      rw [show σ.restrictNormal K₂ = 1 from s₂] at this
      exact this.symm
  ext x
  obtain ⟨y, hy, hyx⟩ := key x.2
  have : y = x := Subtype.ext hyx
  subst this
  exact congrArg _ (hy ⟨σ, Subgroup.mem_zpowers σ⟩)

/-- **Part (c)**, second sentence: `K₁K₂` is a Galois extension of `ℚ` with a commutative group,
and a prime number that is unramified in both fields is unramified in `K₁K₂`. -/
theorem partC (c₁ : ∀ a b : Gal(K₁/ℚ), a * b = b * a) (c₂ : ∀ a b : Gal(K₂/ℚ), a * b = b * a) :
    ∃ _ : IsGalois ℚ (K₁ ⊔ K₂ : IntermediateField ℚ Ω),
      (∀ a b : Gal((K₁ ⊔ K₂ : IntermediateField ℚ Ω)/ℚ), a * b = b * a) ∧
      ∀ p : ℕ, Algebra.IsUnramifiedIn (𝓞 K₁) (span {(p : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 K₂) (span {(p : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 (K₁ ⊔ K₂ : IntermediateField ℚ Ω)) (span {(p : ℤ)}) := by
  have hG : IsGalois ℚ (K₁ ⊔ K₂ : IntermediateField ℚ Ω) := inferInstance
  refine ⟨hG, ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = K₁ ⊔ K₂ := ⟨_, rfl⟩
  rw [← hE] at hG ⊢
  have : FiniteDimensional ℚ E := by rw [hE]; infer_instance
  let : Algebra K₁ E := (IntermediateField.inclusion (hE ▸ le_sup_left : K₁ ≤ E)).toAlgebra
  let : Algebra K₂ E := (IntermediateField.inclusion (hE ▸ le_sup_right : K₂ ≤ E)).toAlgebra
  have : NumberField K₁ := ⟨⟩
  have : NumberField K₂ := ⟨⟩
  have : NumberField E := ⟨⟩
  have inj := restrict_injective K₁ K₂ E hE (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro a b
    rw [← mul_inv_eq_one]
    apply inj
    · rw [map_mul, map_inv, map_mul, map_mul, c₁ (AlgEquiv.restrictNormalHom K₁ a),
        mul_inv_cancel]
    · rw [map_mul, map_inv, map_mul, map_mul, c₂ (AlgEquiv.restrictNormalHom K₂ a),
        mul_inv_cancel]
  · intro p u₁ u₂
    rw [unramified_iff] at u₁ u₂ ⊢
    intro Q _ hQ
    rw [eq_bot_iff]
    intro σ hσ
    have o₁ : (Q.under (𝓞 K₁)).LiesOver (span {(p : ℤ)}) := LiesOver.tower_bot Q _ _
    have o₂ : (Q.under (𝓞 K₂)).LiesOver (span {(p : ℤ)}) := LiesOver.tower_bot Q _ _
    refine inj σ ?_ ?_
    · rw [← Subgroup.mem_bot, ← u₁ _ o₁, ← partA K₁ E Q]
      exact ⟨σ, hσ, rfl⟩
    · rw [← Subgroup.mem_bot, ← u₂ _ o₂, ← partA K₂ E Q]
      exact ⟨σ, hσ, rfl⟩

end Composite

/-- `nt.kronecker-weber.inertia.proof`. All parts of `nt.kronecker-weber.inertia` together. -/
theorem inertia (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    -- (a)
    (∀ (K' : IntermediateField ℚ K) [IsGalois ℚ K'] (Q : Ideal (𝓞 K)) [Q.IsPrime],
      (Q.inertia Gal(K/ℚ)).map (AlgEquiv.restrictNormalHom K') =
        (Q.under (𝓞 K')).inertia Gal(K'/ℚ)) ∧
    -- (b)
    (⨆ Q : {Q : Ideal (𝓞 K) // Q.IsPrime ∧ Q ≠ ⊥}, Q.1.inertia Gal(K/ℚ)) = ⊤ ∧
    -- (c)
    ((∀ a b : Gal(K/ℚ), a * b = b * a) → ∀ (p : ℕ) (Q₁ Q₂ : Ideal (𝓞 K)) [Q₁.IsPrime]
      [Q₂.IsPrime] [Q₁.LiesOver (span {(p : ℤ)})] [Q₂.LiesOver (span {(p : ℤ)})],
      Q₁.inertia Gal(K/ℚ) = Q₂.inertia Gal(K/ℚ)) ∧
    (∀ {Ω : Type*} [Field Ω] [CharZero Ω] (K₁ K₂ : IntermediateField ℚ Ω)
      [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ K₂] [IsGalois ℚ K₁] [IsGalois ℚ K₂],
      (∀ a b : Gal(K₁/ℚ), a * b = b * a) → (∀ a b : Gal(K₂/ℚ), a * b = b * a) →
      ∃ _ : IsGalois ℚ (K₁ ⊔ K₂ : IntermediateField ℚ Ω),
        (∀ a b : Gal((K₁ ⊔ K₂ : IntermediateField ℚ Ω)/ℚ), a * b = b * a) ∧
        ∀ p : ℕ, Algebra.IsUnramifiedIn (𝓞 K₁) (span {(p : ℤ)}) →
          Algebra.IsUnramifiedIn (𝓞 K₂) (span {(p : ℤ)}) →
          Algebra.IsUnramifiedIn (𝓞 (K₁ ⊔ K₂ : IntermediateField ℚ Ω)) (span {(p : ℤ)})) :=
  ⟨fun K' _ Q _ => partA K' K Q, partB K, fun h p Q₁ Q₂ _ _ _ _ => partC_unique K h p Q₁ Q₂,
    fun K₁ K₂ _ _ _ _ c₁ c₂ => partC K₁ K₂ c₁ c₂⟩

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Inertia
