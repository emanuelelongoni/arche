import Arche.Lessons.PGroups.FrattiniQuotient

/-!
# Central products, and central products of extraspecial groups
-/

namespace Arche.Lessons.PGroups.CentralProducts

open Subgroup
open scoped commutatorElement

universe u v

/-! ## The external central product -/

/-- The data of an external central product: central subgroups `A ≤ Z(G)` and `B ≤ Z(H)` and an
isomorphism `θ : A → B`. -/
structure Amalgam (G : Type u) (H : Type v) [Group G] [Group H] where
  A : Subgroup G
  B : Subgroup H
  hA : A ≤ center G
  hB : B ≤ center H
  θ : A ≃* B

namespace Amalgam

variable {G : Type u} {H : Type v} [Group G] [Group H] (m : Amalgam G H)

/-- The subgroup `D_θ` of the pairs `(a, θ(a)⁻¹)`. -/
def D : Subgroup (G × H) where
  carrier := {x | ∃ a : m.A, x = ((a : G), ((m.θ a : H))⁻¹)}
  one_mem' := ⟨1, Prod.ext rfl (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a * b, Prod.ext rfl ?_⟩
    -- here `B` is commutative
    have hc := mem_center_iff.1 (m.hB (m.θ a).2) (m.θ b : H)
    simp only [Prod.mk_mul_mk, map_mul, coe_mul]
    rw [← mul_inv_rev, hc]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by simp⟩

theorem D_le_center : m.D ≤ (center G).prod (center H) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨m.hA a.2, (center H).inv_mem (m.hB (m.θ a).2)⟩

instance : m.D.Normal where
  conj_mem := by
    rintro _ ⟨a, rfl⟩ ⟨g, h⟩
    refine ⟨a, Prod.ext ?_ ?_⟩
    · change g * a * g⁻¹ = a
      rw [mem_center_iff.1 (m.hA a.2) g, mul_inv_cancel_right]
    · change h * (m.θ a : H)⁻¹ * h⁻¹ = (m.θ a : H)⁻¹
      rw [mem_center_iff.1 (inv_mem (m.hB (m.θ a).2)) h, mul_inv_cancel_right]

/-- The central product `G ∘_θ H = (G × H)/D_θ`. -/
abbrev Product := (G × H) ⧸ m.D

/-- `g ↦ (g, e)D_θ`. -/
def left : G →* m.Product := (QuotientGroup.mk' m.D).comp (MonoidHom.inl G H)

/-- `h ↦ (e, h)D_θ`. -/
def right : H →* m.Product := (QuotientGroup.mk' m.D).comp (MonoidHom.inr G H)

theorem left_injective : Function.Injective m.left := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff ((g, 1) : G × H)).1 hg
  have h2 : (m.θ a : H) = 1 := inv_eq_one.1 (congrArg Prod.snd ha).symm
  have h3 : a = 1 := m.θ.injective (by rw [map_one]; exact Subtype.ext h2)
  rw [show g = a from congrArg Prod.fst ha, h3]; rfl

theorem right_injective : Function.Injective m.right := by
  refine (injective_iff_map_eq_one _).2 fun h hh => ?_
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff ((1, h) : G × H)).1 hh
  have h3 : a = 1 := Subtype.ext (congrArg Prod.fst ha).symm
  rw [show h = (m.θ a : H)⁻¹ from congrArg Prod.snd ha, h3]; simp

theorem commute (g : G) (h : H) : m.left g * m.right h = m.right h * m.left g := by
  change QuotientGroup.mk' m.D ((g, 1) * (1, h)) = QuotientGroup.mk' m.D ((1, h) * (g, 1))
  simp

theorem mk_eq (g : G) (h : H) : ((g, h) : G × H) = (m.left g * m.right h : m.Product) := by
  change _ = QuotientGroup.mk' m.D ((g, 1) * (1, h))
  simp

/-- `(g, e)D = (e, h)D` exactly when `g = a` is in `A` and `h = θ(a)`. -/
theorem left_eq_right (g : G) (h : H) : m.left g = m.right h ↔ ∃ a : m.A, g = a ∧ h = m.θ a := by
  have : m.left g = m.right h ↔ (g, h⁻¹) ∈ m.D := by
    rw [eq_comm]
    refine (QuotientGroup.eq (a := ((1, h) : G × H)) (b := (g, 1))).trans ?_
    simp
  rw [this]
  exact exists_congr fun a => by simp [Prod.ext_iff]

theorem left_range_inf : m.left.range ⊓ m.right.range = m.A.map m.left := by
  ext x
  constructor
  · rintro ⟨⟨g, rfl⟩, h, hh⟩
    obtain ⟨a, rfl, -⟩ := (m.left_eq_right g h).1 hh.symm
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, m.θ ⟨a, ha⟩, ((m.left_eq_right _ _).2 ⟨⟨a, ha⟩, rfl, rfl⟩).symm⟩

theorem map_eq_map : m.A.map m.left = m.B.map m.right := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨m.θ ⟨a, ha⟩, (m.θ ⟨a, ha⟩).2, ((m.left_eq_right _ _).2 ⟨⟨a, ha⟩, rfl, rfl⟩).symm⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨m.θ.symm ⟨b, hb⟩, (m.θ.symm ⟨b, hb⟩).2, (m.left_eq_right _ _).2 ⟨_, rfl, ?_⟩⟩
    rw [MulEquiv.apply_symm_apply]

theorem card_D : Nat.card m.D = Nat.card m.A := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : m.A => (⟨((a : G), ((m.θ a : H))⁻¹), a, rfl⟩ : m.D)) ⟨fun a b h => ?_, ?_⟩)).symm
  · exact Subtype.ext (congrArg (fun z : m.D => (z : G × H).1) h)
  · rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩

theorem card_mul : Nat.card m.Product * Nat.card m.A = Nat.card G * Nat.card H := by
  rw [← m.card_D, ← Nat.card_prod G H]
  exact (card_eq_card_quotient_mul_card_subgroup m.D).symm

end Amalgam

/-! ## The internal central product -/

/-- `P` is the internal central product of `H` and `K`: `P = HK`, and `H` and `K` commute
elementwise. -/
structure IsInternal {P : Type u} [Group P] (H K : Subgroup P) : Prop where
  mul : ∀ x : P, ∃ h ∈ H, ∃ k ∈ K, x = h * k
  comm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h

namespace IsInternal

variable {P : Type u} [Group P] {H K : Subgroup P} (i : IsInternal H K)
include i

theorem inf_le_center : H ⊓ K ≤ center P := by
  rintro a ⟨haH, haK⟩
  refine mem_center_iff.2 fun x => ?_
  obtain ⟨h, hh, k, hk, rfl⟩ := i.mul x
  rw [mul_assoc, ← i.comm a haH k hk, ← mul_assoc, i.comm h hh a haK, mul_assoc]

/-- The multiplication map `H × K → P`. -/
def μ (i : IsInternal H K) : H × K →* P where
  toFun x := x.1 * x.2
  map_one' := by simp
  map_mul' x y := by
    change (x.1 * y.1 : P) * (x.2 * y.2) = x.1 * x.2 * (y.1 * y.2)
    rw [mul_assoc, ← mul_assoc (y.1 : P), i.comm _ y.1.2 _ x.2.2, mul_assoc, mul_assoc]

theorem μ_apply (h : H) (k : K) : i.μ (h, k) = h * k := rfl

theorem μ_surjective : Function.Surjective i.μ := fun x => by
  obtain ⟨h, hh, k, hk, rfl⟩ := i.mul x
  exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

/-- `H` and `K` with `A = B = H ∩ K` and `θ` the identity. -/
def amalgam (i : IsInternal H K) : Amalgam H K where
  A := (H ⊓ K).subgroupOf H
  B := (H ⊓ K).subgroupOf K
  hA := fun _ ha => mem_center_iff.2 fun x => Subtype.ext (mem_center_iff.1 (i.inf_le_center ha) x)
  hB := fun _ ha => mem_center_iff.2 fun x => Subtype.ext (mem_center_iff.1 (i.inf_le_center ha) x)
  θ :=
    { toFun := fun a => ⟨⟨a.1.1, a.2.2⟩, a.2⟩
      invFun := fun a => ⟨⟨a.1.1, a.2.1⟩, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

theorem ker_μ : i.μ.ker = i.amalgam.D := by
  ext ⟨h, k⟩
  constructor
  · intro e
    have e : (h : P) * k = 1 := e
    have hk : (h : P) = (k : P)⁻¹ := eq_inv_of_mul_eq_one_left e
    have hK : (h : P) ∈ K := by rw [hk]; exact inv_mem k.2
    exact ⟨⟨h, h.2, hK⟩, Prod.ext rfl (Subtype.ext (eq_inv_of_mul_eq_one_right e))⟩
  · rintro ⟨a, ha⟩
    have h1 : h = a := congrArg Prod.fst ha
    have h2 : (k : P) = (a : H).1⁻¹ := congrArg (fun z : H × K => (z.2 : P)) ha
    change (h : P) * k = 1
    rw [h1, h2, mul_inv_cancel]

/-- The first isomorphism theorem: `(H × K)/D_θ ≃ P`. -/
noncomputable def iso : i.amalgam.Product ≃* P :=
  (QuotientGroup.quotientMulEquivOfEq i.ker_μ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective i.μ i.μ_surjective)

theorem iso_mk (h : H) (k : K) : i.iso ((h, k) : H × K) = h * k := rfl

theorem card_mul : Nat.card P * Nat.card (H ⊓ K : Subgroup P) = Nat.card H * Nat.card K := by
  rw [← i.amalgam.card_mul, Nat.card_congr i.iso.toEquiv]
  congr 1
  exact (Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv).symm

theorem normal_left : H.Normal := ⟨fun x hx g => by
  obtain ⟨h, hh, k, hk, rfl⟩ := i.mul g
  -- conjugation by `k` fixes `x`, conjugation by `h` preserves `H`
  have : h * k * x * (h * k)⁻¹ = h * x * h⁻¹ := by
    rw [mul_assoc h, ← i.comm x hx k hk]; group
  rw [this]
  exact mul_mem (mul_mem hh hx) (inv_mem hh)⟩

theorem symm : IsInternal K H where
  mul x := by
    obtain ⟨h, hh, k, hk, rfl⟩ := i.mul x
    exact ⟨k, hk, h, hh, i.comm h hh k hk⟩
  comm k hk h hh := (i.comm h hh k hk).symm

end IsInternal

/-- In an internal central product of any finite number of factors each factor is normal. -/
theorem normal_factor {P : Type u} [Group P] {n : ℕ} (H : Fin n → Subgroup P)
    (h1 : ∀ x : P, ∃ h : Fin n → P, (∀ i, h i ∈ H i) ∧ x = (List.ofFn h).prod)
    (h2 : ∀ i j, i ≠ j → ∀ a ∈ H i, ∀ b ∈ H j, a * b = b * a) (i : Fin n) : (H i).Normal := by
  -- every factor conjugates `H i` into itself, so every product does
  have key (j : Fin n) (a : P) (ha : a ∈ H j) (x : P) (hx : x ∈ H i) : a * x * a⁻¹ ∈ H i := by
    by_cases e : j = i
    · subst e; exact mul_mem (mul_mem ha hx) (inv_mem ha)
    · rwa [h2 j i e a ha x hx, mul_inv_cancel_right]
  have prod : ∀ l : List P, (∀ a ∈ l, ∃ j, a ∈ H j) → ∀ x ∈ H i, l.prod * x * l.prod⁻¹ ∈ H i := by
    intro l
    induction l with
    | nil => intro _ x hx; simpa using hx
    | cons a l ih =>
      intro hl x hx
      obtain ⟨j, hj⟩ := hl a (by simp)
      have := key j a hj _ (ih (fun b hb => hl b (by simp [hb])) x hx)
      rw [List.prod_cons]
      convert this using 1
      group
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨h, hh, rfl⟩ := h1 g
  refine prod _ (fun a ha => ?_) x hx
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' h a).1 ha
  exact ⟨j, hh j⟩

theorem Amalgam.isInternal {G : Type u} {H : Type v} [Group G] [Group H] (m : Amalgam G H) :
    IsInternal m.left.range m.right.range where
  mul x := by
    induction x using QuotientGroup.induction_on with | H x =>
    exact ⟨_, ⟨x.1, rfl⟩, _, ⟨x.2, rfl⟩, m.mk_eq x.1 x.2⟩
  comm := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact m.commute g h

/-- `grp.pgroups.central-product.proof-multiplication-map-and-its-kernel`, which proves
`grp.pgroups.central-product-factor-properties`. The first part is on the external central product,
the second on the internal one with two factors, the third says that each factor is normal for any
number of factors. -/
theorem factor_properties :
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (m : Amalgam G H),
      m.D ≤ (center G).prod (center H) ∧
      Function.Injective m.left ∧ Function.Injective m.right ∧
      (∀ g h, m.left g * m.right h = m.right h * m.left g) ∧
      (∀ x : m.Product, ∃ g h, x = m.left g * m.right h) ∧
      m.left.range ⊓ m.right.range = m.A.map m.left ∧
      m.left.range ⊓ m.right.range = m.B.map m.right ∧
      (∀ a : m.A, m.left a = m.right (m.θ a)) ∧
      m.left.range.Normal ∧ m.right.range.Normal ∧
      (Finite G → Finite H → Nat.card m.Product = Nat.card G * Nat.card H / Nat.card m.A)) ∧
    (∀ (P : Type u) [Group P] (H K : Subgroup P),
      (∀ x : P, ∃ h ∈ H, ∃ k ∈ K, x = h * k) → (∀ h ∈ H, ∀ k ∈ K, h * k = k * h) →
      H ⊓ K ≤ center P ∧
      (∃ μ : H × K →* P, (∀ h k, μ (h, k) = h * k) ∧ Function.Surjective μ ∧
        ∀ h k, (h, k) ∈ μ.ker ↔ ∃ a ∈ H ⊓ K, (h : P) = a ∧ (k : P) = a⁻¹) ∧
      (∃ m : Amalgam H K, m.A = (H ⊓ K).subgroupOf H ∧ m.B = (H ⊓ K).subgroupOf K ∧
        (∀ a : m.A, ((m.θ a : K) : P) = ((a : H) : P)) ∧
        ∃ e : m.Product ≃* P, ∀ (h : H) (k : K), e ((h, k) : H × K) = h * k) ∧
      H.Normal ∧ K.Normal ∧
      (Finite P → Nat.card P = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup P))) ∧
    ∀ (P : Type u) [Group P] (n : ℕ) (H : Fin n → Subgroup P),
      (∀ x : P, ∃ h : Fin n → P, (∀ i, h i ∈ H i) ∧ x = (List.ofFn h).prod) →
      (∀ i j, i ≠ j → ∀ a ∈ H i, ∀ b ∈ H j, a * b = b * a) → ∀ i, (H i).Normal := by
  refine ⟨?_, ?_, fun P _ n H => normal_factor H⟩
  · intro G H _ _ m
    refine ⟨m.D_le_center, m.left_injective, m.right_injective, m.commute, fun x => ?_,
      m.left_range_inf, m.left_range_inf.trans m.map_eq_map,
      fun a => (m.left_eq_right _ _).2 ⟨a, rfl, rfl⟩, m.isInternal.normal_left,
      m.isInternal.symm.normal_left, fun _ _ => ?_⟩
    · induction x using QuotientGroup.induction_on with | H x => exact ⟨x.1, x.2, m.mk_eq x.1 x.2⟩
    · exact (Nat.div_eq_of_eq_mul_left Nat.card_pos m.card_mul.symm).symm
  · intro P _ H K h1 h2
    have i : IsInternal H K := ⟨h1, h2⟩
    refine ⟨i.inf_le_center, ⟨i.μ, i.μ_apply, i.μ_surjective, fun h k => ?_⟩,
      ⟨i.amalgam, rfl, rfl, fun _ => rfl, i.iso, i.iso_mk⟩, i.normal_left, i.symm.normal_left,
      fun _ => (Nat.div_eq_of_eq_mul_left Nat.card_pos i.card_mul.symm).symm⟩
    rw [i.ker_μ]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨(a : H), a.2, congrArg (fun z : H × K => (z.1 : P)) ha,
        congrArg (fun z : H × K => (z.2 : P)) ha⟩
    · rintro ⟨a, ha, e1, e2⟩
      exact ⟨⟨⟨a, ha.1⟩, ha⟩, Prod.ext (Subtype.ext e1) (Subtype.ext e2)⟩

/-! ## Extraspecial groups -/

/-- A finite `p`-group is extraspecial if its centre, its derived subgroup and its Frattini subgroup
are equal and of order `p`. -/
structure IsExtraspecial (p : ℕ) (G : Type*) [Group G] : Prop where
  finite : Finite G
  pGroup : IsPGroup p G
  derived : commutator G = center G
  frattini : frattini G = center G
  card : Nat.card (center G) = p

/-- Being extraspecial passes to isomorphic groups. -/
theorem IsExtraspecial.congr {p : ℕ} {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    (h : IsExtraspecial p G) : IsExtraspecial p H := by
  have := h.finite
  have hc : (center G).map e.toMonoidHom = center H := by
    ext x
    rw [mem_map_equiv, mem_center_iff, mem_center_iff]
    exact ⟨fun H y => by simpa using congrArg e (H (e.symm y)),
      fun H y => e.injective (by simpa using H (e y))⟩
  have hs : Function.Surjective e.toMonoidHom := e.surjective
  refine ⟨Finite.of_equiv G e.toEquiv, h.pGroup.of_equiv e, ?_, ?_, ?_⟩
  · rw [← hc, ← h.derived, commutator_def, commutator_def, map_commutator, map_top_of_surjective _ hs]
  · rw [← hc, ← h.frattini]
    refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap.2
      (frattini_le_comap_frattini_of_surjective hs))
    rw [mem_map_equiv]
    exact frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective hx
  · rw [← hc, ← h.card]
    exact (Nat.card_congr ((center G).equivMapOfInjective _ e.injective).toEquiv).symm

section Extraspecial

variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [Group P] {H K : Subgroup P}

/-- A commutator of `P` splits into its `H`-part and its `K`-part. -/
theorem commutator_split (i : IsInternal H K) {h h' k k' : P} (hh : h ∈ H) (hh' : h' ∈ H)
    (hk : k ∈ K) (hk' : k' ∈ K) : ⁅h * k, h' * k'⁆ = ⁅h, h'⁆ * ⁅k, k'⁆ := by
  have := map_commutatorElement i.μ (⟨h, hh⟩, ⟨k, hk⟩) (⟨h', hh'⟩, ⟨k', hk'⟩)
  exact this.symm

/-- The internal form of the theorem. -/
theorem extraspecial_internal (i : IsInternal H K) (eH : IsExtraspecial p H)
    (eK : IsExtraspecial p K) (hH : H ⊓ K = (center H).map H.subtype)
    (hK : H ⊓ K = (center K).map K.subtype) :
    IsExtraspecial p P ∧ center P = H ⊓ K ∧ Nat.card P = Nat.card H * Nat.card K / p := by
  have := eH.finite
  have := eK.finite
  have fin : Finite P := Finite.of_surjective _ i.μ_surjective
  have cZ : Nat.card (H ⊓ K : Subgroup P) = p := by
    rw [hH, ← eH.card]
    exact (Nat.card_congr ((center H).equivMapOfInjective _ H.subtype_injective).toEquiv).symm
  have cP := i.card_mul
  have pP : IsPGroup p P := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 eH.pGroup
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 eK.pGroup
    refine IsPGroup.of_card_dvd_pow (n := a + b) ?_
    rw [pow_add, ← ha, ← hb, ← cP]
    exact Dvd.intro _ rfl
  -- the centre
  have hcen : center P = H ⊓ K := by
    refine le_antisymm (fun x hx => ?_) i.inf_le_center
    obtain ⟨h, hh, k, hk, rfl⟩ := i.mul x
    have hc := mem_center_iff.1 hx
    refine mul_mem ?_ ?_
    · rw [hH]
      refine ⟨⟨h, hh⟩, mem_center_iff.2 fun h' => Subtype.ext ?_, rfl⟩
      change (h' : P) * h = h * h'
      have e := hc h'
      rw [mul_assoc h, ← i.comm h' h'.2 k hk, ← mul_assoc, ← mul_assoc] at e
      exact mul_right_cancel e
    · rw [hK]
      refine ⟨⟨k, hk⟩, mem_center_iff.2 fun k' => Subtype.ext ?_, rfl⟩
      change (k' : P) * k = k * k'
      have e := hc k'
      rw [← mul_assoc, ← i.comm h hh k' k'.2, mul_assoc, mul_assoc] at e
      exact mul_left_cancel e
  -- the derived subgroup
  have hder : commutator P = H ⊓ K := by
    refine le_antisymm (Subgroup.commutator_le.2 fun x _ y _ => ?_) ?_
    · obtain ⟨h, hh, k, hk, rfl⟩ := i.mul x
      obtain ⟨h', hh', k', hk', rfl⟩ := i.mul y
      rw [commutator_split i hh hh' hk hk']
      refine mul_mem ?_ ?_
      · rw [hH, ← eH.derived]
        exact ⟨⁅⟨h, hh⟩, ⟨h', hh'⟩⁆, commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩
      · rw [hK, ← eK.derived]
        exact ⟨⁅⟨k, hk⟩, ⟨k', hk'⟩⁆, commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩
    · rw [hH, ← eH.derived, commutator_def, map_commutator]
      exact commutator_mono le_top le_top
  -- the Frattini subgroup
  have hpow (x : P) : x ^ p ∈ H ⊓ K := by
    obtain ⟨h, hh, k, hk, rfl⟩ := i.mul x
    rw [(show Commute h k from i.comm h hh k hk).mul_pow]
    refine mul_mem ?_ ?_
    · rw [hH, ← eH.frattini]
      exact ⟨⟨h, hh⟩ ^ p, FrattiniQuotient.pow_mem_frattini eH.pGroup _, rfl⟩
    · rw [hK, ← eK.frattini]
      exact ⟨⟨k, hk⟩ ^ p, FrattiniQuotient.pow_mem_frattini eK.pGroup _, rfl⟩
  have hfra : _root_.frattini P = H ⊓ K := by
    have : (H ⊓ K).Normal := hcen ▸ inferInstance
    exact le_antisymm (FrattiniQuotient.frattini_le (p := p) _ hpow hder.le)
      (hder ▸ FrattiniQuotient.commutator_le_frattini pP)
  refine ⟨⟨fin, pP, hder.trans hcen.symm, hfra.trans hcen.symm, by rw [hcen, cZ]⟩, hcen, ?_⟩
  rw [cZ] at cP
  exact (Nat.div_eq_of_eq_mul_left hp.out.pos cP.symm).symm

/-- The image of the centre of `G` is the centre of the image, for an injective homomorphism. -/
theorem map_center_range {G : Type v} [Group G] (f : G →* P) (hf : Function.Injective f) :
    (center G).map f = (center f.range).map f.range.subtype := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨f g, g, rfl⟩, mem_center_iff.2 ?_, rfl⟩
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (by simpa using congrArg f (mem_center_iff.1 hg y))
  · rintro ⟨⟨_, g, rfl⟩, hg, rfl⟩
    refine ⟨g, mem_center_iff.2 fun y => hf ?_, rfl⟩
    simpa using congrArg Subtype.val (mem_center_iff.1 hg ⟨f y, y, rfl⟩)

end Extraspecial

/-- `grp.pgroups.central-product-of-extraspecial-groups.proof-test-against-each-factor`. -/
theorem extraspecial {p : ℕ} [hp : Fact p.Prime] :
    (∀ (P : Type u) [Group P] (H K : Subgroup P), IsInternal H K → IsExtraspecial p H →
      IsExtraspecial p K → H ⊓ K = (center H).map H.subtype → H ⊓ K = (center K).map K.subtype →
      IsExtraspecial p P ∧ center P = H ⊓ K ∧ Nat.card P = Nat.card H * Nat.card K / p) ∧
    ∀ (G : Type u) (H : Type v) [Group G] [Group H], IsExtraspecial p G → IsExtraspecial p H →
      ∀ θ : center G ≃* center H,
        let m : Amalgam G H := ⟨center G, center H, le_rfl, le_rfl, θ⟩
        IsExtraspecial p m.Product ∧ Nat.card m.Product = Nat.card G * Nat.card H / p := by
  refine ⟨fun P _ H K i eH eK hH hK => extraspecial_internal i eH eK hH hK, ?_⟩
  intro G H _ _ eG eH θ m
  have e1 : G ≃* m.left.range := MonoidHom.ofInjective m.left_injective
  have e2 : H ≃* m.right.range := MonoidHom.ofInjective m.right_injective
  have := extraspecial_internal m.isInternal (eG.congr e1) (eH.congr e2)
    (m.left_range_inf.trans (map_center_range _ m.left_injective))
    ((m.left_range_inf.trans m.map_eq_map).trans (map_center_range _ m.right_injective))
  refine ⟨this.1, ?_⟩
  rw [this.2.2, ← Nat.card_congr e1.toEquiv, ← Nat.card_congr e2.toEquiv]

end Arche.Lessons.PGroups.CentralProducts
