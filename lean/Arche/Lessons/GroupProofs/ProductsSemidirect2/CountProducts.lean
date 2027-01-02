import Arche.Lessons.Products.SemidirectIsomorphismCriterion

/-!
The semidirect products of `N` by `H`, counted by the orbits of `Aut(N) × Aut(H)` on
`Hom(H, Aut(N))`. The relation `equivalentActions φ ψ` is the relation (E) of
`grp.products.equivalent-actions`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.CountProducts

open Arche.Lessons.Products.SemidirectIsomorphismCriterion
open Arche.Lessons.Products.InternalSemidirectProducts

universe u v
variable (N : Type u) (H : Type v) [Group N] [Group H]

/-- The action `(α, β) · φ : k ↦ α ∘ φ (β⁻¹ k) ∘ α⁻¹`. -/
@[reducible] def homAction : MulAction (MulAut N × MulAut H) (H →* MulAut N) where
  smul p φ := ((MulAut.conj p.1).toMonoidHom.comp φ).comp (p.2⁻¹ : MulAut H).toMonoidHom
  one_smul φ := by ext h n; rfl
  mul_smul p q φ := by ext h n; rfl

attribute [local instance] homAction

variable {N H}

theorem smul_apply (p : MulAut N × MulAut H) (φ : H →* MulAut N) (k : H) :
    (p • φ) k = p.1 * φ (p.2⁻¹ k) * p.1⁻¹ := rfl

theorem equivalent_iff {φ ψ : H →* MulAut N} :
    equivalentActions φ ψ ↔ ∃ p : MulAut N × MulAut H, p • φ = ψ := by
  constructor
  · rintro ⟨α, β, e⟩
    refine ⟨(α, β), ?_⟩
    ext k n
    change α (φ (β.symm k) (α.symm n)) = ψ k n
    rw [e, β.apply_symm_apply, α.apply_symm_apply]
  · rintro ⟨⟨α, β⟩, rfl⟩
    refine ⟨α, β, fun h n => ?_⟩
    change _ = α (φ (β.symm (β h)) (α.symm (α n)))
    rw [β.symm_apply_apply, α.symm_apply_apply]

theorem orbitRel_iff {φ ψ : H →* MulAut N} :
    MulAction.orbitRel (MulAut N × MulAut H) _ φ ψ ↔ equivalentActions φ ψ := by
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨p, e⟩
    exact criterionEquivalentActionsSymmetric (equivalent_iff.2 ⟨p, e⟩)
  · intro h
    exact equivalent_iff.1 (criterionEquivalentActionsSymmetric h)

variable (N H)

/-- The set of orbits. -/
abbrev Orbits := MulAction.orbitRel.Quotient (MulAut N × MulAut H) (H →* MulAut N)

/-- The relation `N ⋊[φ] H ≅ N ⋊[ψ] H`. -/
def isoSetoid : Setoid (H →* MulAut N) where
  r φ ψ := Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H))
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The set of isomorphism classes of the groups `N ⋊[φ] H`. -/
abbrev IsoClasses := Quotient (isoSetoid N H)

/-- Every orbit goes to one isomorphism class. -/
def toIsoClass : Orbits N H → IsoClasses N H :=
  Quotient.map id fun _ _ h => by
    obtain ⟨α, β, e⟩ := orbitRel_iff.1 h
    exact ⟨criterionIsoByFormula _ _ α β e⟩

theorem toIsoClass_surjective : Function.Surjective (toIsoClass N H) := by
  rintro ⟨φ⟩
  exact ⟨Quotient.mk _ φ, rfl⟩

/-- The complements of the normal factor are conjugate in every product `N ⋊[ψ] H`. -/
def ComplementsConjugate : Prop :=
  ∀ (ψ : H →* MulAut N) (K : Subgroup (N ⋊[ψ] H)),
    (SemidirectProduct.inl : N →* N ⋊[ψ] H).range.IsComplement' K →
    ∃ g : N ⋊[ψ] H, K.map (MulAut.conj g).toMonoidHom =
      (SemidirectProduct.inr : H →* N ⋊[ψ] H).range

variable {N H}

/-- Part 2: the converse of the criterion makes the map injective. -/
theorem toIsoClass_injective [Finite N] [Finite H] (cop : (Nat.card N).Coprime (Nat.card H))
    (h : (∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k) ∨ ComplementsConjugate N H) :
    Function.Injective (toIsoClass N H) := by
  rintro ⟨φ⟩ ⟨ψ⟩ e
  have iso : Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) := Quotient.exact e
  refine Quotient.sound (orbitRel_iff.2 ?_)
  rcases h with ⟨p, k, hp, card⟩ | conj
  · have : Fact p.Prime := ⟨hp⟩
    exact (criterionCoprimeWithPrimePowerActor φ ψ p k card cop).1 iso
  · refine (criterionConverseWithConjugateComplements φ ψ cop fun K meet full => ?_).1 iso
    exact conj ψ K (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 meet)
      ((internalFactorisesIffFullProduct _ K).1 full))

variable (N) in
/-- The cyclic subgroups of `Aut(N)` whose order divides `m`. For `m ≠ 0` they are finite, because
`Nat.card` of an infinite group is `0`. -/
abbrev CyclicSubgroups (m : ℕ) := {C : Subgroup (MulAut N) // IsCyclic C ∧ Nat.card C ∣ m}

variable (N) in
/-- Conjugacy of these subgroups in `Aut(N)`. -/
def conjSetoid (m : ℕ) : Setoid (CyclicSubgroups N m) where
  r C D := ∃ α : MulAut N, C.1.map (MulAut.conj α).toMonoidHom = D.1
  iseqv := by
    refine ⟨fun C => ⟨1, ?_⟩, ?_, ?_⟩
    · rw [map_one]; exact Subgroup.map_id _
    · rintro C D ⟨α, e⟩
      refine ⟨α⁻¹, ?_⟩
      rw [← e, Subgroup.map_map, map_inv]
      convert Subgroup.map_id C.1
      ext1 x
      exact (MulAut.conj α).symm_apply_apply x
    · rintro C D E ⟨α, e⟩ ⟨β, f⟩
      refine ⟨β * α, ?_⟩
      rw [← f, ← e, Subgroup.map_map, map_mul]
      rfl

section Cyclic

variable [Finite H] [IsCyclic H]

/-- The image of an action of a cyclic group of order `m`. -/
def image (φ : H →* MulAut N) : CyclicSubgroups N (Nat.card H) :=
  ⟨φ.range, isCyclic_of_surjective _ φ.rangeRestrict_surjective, Subgroup.card_range_dvd φ⟩

theorem conj_image_iff (φ ψ : H →* MulAut N) :
    equivalentActions φ ψ ↔ conjSetoid N (Nat.card H) (image φ) (image ψ) := by
  let c : CommGroup H := IsCyclic.commGroup
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
  have gen : Subgroup.zpowers x = ⊤ := Subgroup.eq_top_iff' _ |>.2 hx
  exact ⟨@criterionEquivalentActionsConjugateImages N H _ c φ ψ, fun ⟨α, e⟩ =>
    @criterionFiniteCyclicByChangingGenerator N H _ c φ ψ _ x gen α e⟩

/-- Part 3: `φ ↦ φ(H)` on the orbits. -/
noncomputable def toConjClass : Orbits N H → Quotient (conjSetoid N (Nat.card H)) :=
  Quotient.map image fun φ ψ h => (conj_image_iff φ ψ).1 (orbitRel_iff.1 h)

theorem toConjClass_bijective : Function.Bijective (toConjClass (N := N) (H := H)) := by
  constructor
  · rintro ⟨φ⟩ ⟨ψ⟩ e
    exact Quotient.sound (orbitRel_iff.2 ((conj_image_iff φ ψ).2 (Quotient.exact e)))
  · rintro ⟨C, cyc, dvd⟩
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := C)
    obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
    have ord : orderOf (γ : MulAut N) ∣ orderOf x := by
      rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hγ,
        orderOf_eq_card_of_forall_mem_zpowers hx]
      exact dvd
    let φ : H →* MulAut N := monoidHomOfForallMemZpowers hx ord
    have at_x : φ x = γ := monoidHomOfForallMemZpowers_apply_gen hx ord
    refine ⟨Quotient.mk _ φ, congrArg (Quotient.mk _) (Subtype.ext ?_)⟩
    change φ.range = C
    have gen : Subgroup.zpowers x = ⊤ := Subgroup.eq_top_iff' _ |>.2 hx
    rw [MonoidHom.range_eq_map, ← gen, MonoidHom.map_zpowers, at_x]
    have : (Subgroup.zpowers γ).map C.subtype = C := by
      rw [(Subgroup.eq_top_iff' _).2 hγ, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rwa [MonoidHom.map_zpowers] at this

end Cyclic

/-- Certifies
`grp.products.count-semidirect-products.proof-orbits-onto-isomorphism-classes`. -/
theorem orbitsOntoIsomorphismClasses (N : Type u) (H : Type v) [Group N] [Group H] :
    -- 1. The orbit of `φ` goes to the class of `N ⋊[φ] H`; this map is onto.
    ((∀ φ : H →* MulAut N, toIsoClass N H (Quotient.mk _ φ) = Quotient.mk _ φ) ∧
      Function.Surjective (toIsoClass N H) ∧
      Cardinal.mk (IsoClasses N H) ≤ Cardinal.mk (Orbits N H)) ∧
    -- 2. The coprime case.
    (Finite N → Finite H → (Nat.card N).Coprime (Nat.card H) →
      (∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k) ∨ ComplementsConjugate N H →
      Function.Bijective (toIsoClass N H) ∧ Finite (Orbits N H) ∧
        Nat.card (IsoClasses N H) = Nat.card (Orbits N H)) ∧
    -- 3. A finite cyclic group `H` of order `m`.
    (∀ m : ℕ, Finite H → IsCyclic H → Nat.card H = m →
      ∃ f : Orbits N H → Quotient (conjSetoid N m), Function.Bijective f ∧
        ∀ φ : H →* MulAut N, ∃ C : CyclicSubgroups N m,
          C.1 = φ.range ∧ f (Quotient.mk _ φ) = Quotient.mk _ C) := by
  refine ⟨⟨fun _ => rfl, toIsoClass_surjective N H,
    Cardinal.mk_le_of_surjective (toIsoClass_surjective N H)⟩, ?_, ?_⟩
  · intro _ _ cop h
    have bij : Function.Bijective (toIsoClass N H) :=
      ⟨toIsoClass_injective cop h, toIsoClass_surjective N H⟩
    have : Finite (MulAut N) := Finite.of_injective (fun e => (e : N → N)) DFunLike.coe_injective
    have : Finite (H →* MulAut N) :=
      Finite.of_injective (fun e => (e : H → MulAut N)) DFunLike.coe_injective
    exact ⟨bij, inferInstance, (Nat.card_congr (Equiv.ofBijective _ bij)).symm⟩
  · rintro _ _ _ rfl
    exact ⟨toConjClass, toConjClass_bijective, fun φ => ⟨image φ, rfl, rfl⟩⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect2.CountProducts
