import Mathlib

/-! Certificates for the order-`pq` criterion, change of generator, and witnesses. -/

namespace Arche.Lessons.Products.OrderPQ

open Subgroup
open scoped SemidirectProduct

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 3.
Here the existence direction uses Cauchy's theorem in place of counting roots. -/
theorem existsUnitOrder_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (∃ t : (ZMod q)ˣ, orderOf t = p) ↔ p ∣ q - 1 := by
  rw [← ZMod.card_units q]
  constructor
  · rintro ⟨t, rfl⟩
    exact orderOf_dvd_card
  · exact exists_prime_orderOf_dvd_card p

/-- Source: grp.products.order-pq-semidirect-nonabelian-unique.
Mathlib's coordinate congruence implements the same change of acting coordinates as the proof. -/
def changeActingGroup {N H : Type*} [Group N] [Group H]
    {φ ψ : H →* MulAut N} (e : H ≃* H) (h : φ = ψ.comp e.toMonoidHom) :
    N ⋊[φ] H ≃* N ⋊[ψ] H :=
  SemidirectProduct.congr (MulEquiv.refl N) e (fun g => by subst φ; ext x; rfl)

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 1.
The scalar automorphism identification is already available in Mathlib. -/
def unitAut (n : ℕ) : (ZMod n)ˣ ≃* MulAut (Multiplicative (ZMod n)) :=
  ((MulAutMultiplicative (ZMod n)).trans (ZMod.AddAutEquivUnits n).toMultiplicative).symm

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 1.
The multiplicative tag turns the additive generator into a multiplicative generator. -/
private theorem mem_generator_powers {n : ℕ} [NeZero n] (x : Multiplicative (ZMod n)) :
    x ∈ zpowers (Multiplicative.ofAdd (1 : ZMod n)) := by
  refine ⟨(x.toAdd.val : ℤ), ?_⟩
  change Multiplicative.ofAdd ((x.toAdd.val : ℤ) • (1 : ZMod n)) = x
  rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 1. -/
private theorem order_generator (n : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n :=
  ZMod.addOrderOf_one n

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 1.
This constructs the action whose value on the generator is multiplication by the unit. -/
noncomputable def multiplierAction {m n : ℕ} [NeZero m]
    (t : (ZMod n)ˣ) (ht : orderOf t ∣ m) :
    Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)) :=
  monoidHomOfForallMemZpowers mem_generator_powers (by
    rwa [(unitAut n).orderOf_eq, order_generator])

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 1. -/
theorem multiplierAction_generator {m n : ℕ} [NeZero m]
    (t : (ZMod n)ˣ) (ht : orderOf t ∣ m) :
    multiplierAction t ht (Multiplicative.ofAdd (1 : ZMod m)) = unitAut n t :=
  monoidHomOfForallMemZpowers_apply_gen _ _

/-- Source: grp.products.order-pq-semidirect-nonabelian-unique.
Finite cyclic groups have a unique subgroup of each possible order. -/
theorem existsMultiplierPower {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {s t : (ZMod q)ˣ} (hs : orderOf s = p) (ht : orderOf t = p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ k.Coprime p ∧ s = t ^ k := by
  have he : zpowers s = zpowers t :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hs, ht])
  have hm : s ∈ zpowers t := he ▸ mem_zpowers s
  obtain ⟨k, hk, hpow⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [Finset.mem_range, ht] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [← hpow] at hs
    exact (Fact.out : p.Prime).ne_one hs.symm
  have hcop : p.Coprime k :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)
  exact ⟨k, by omega, hk, hcop.symm, hpow.symm⟩

/-- Source: grp.products.metacyclic-equal-multiplier-subgroups and
grp.products.order-pq-semidirect-nonabelian-unique.
For every admissible exponent, the isomorphism acts by that scalar on the acting coordinate. -/
noncomputable def multiplierReindex {m n : ℕ} [NeZero m]
    {s t : (ZMod n)ˣ} (hs : orderOf s ∣ m) (ht : orderOf t ∣ m)
    {k : ℕ} (hcop : k.Coprime m) (hpow : s = t ^ k) :
    Multiplicative (ZMod n) ⋊[multiplierAction s hs] Multiplicative (ZMod m)
      ≃* Multiplicative (ZMod n) ⋊[multiplierAction t ht] Multiplicative (ZMod m) := by
  let e := unitAut m (ZMod.unitOfCoprime k hcop)
  refine changeActingGroup e ((MonoidHom.eq_iff_eq_on_generator mem_generator_powers _ _).mpr ?_)
  have he : e (Multiplicative.ofAdd (1 : ZMod m)) =
      (Multiplicative.ofAdd (1 : ZMod m)) ^ k := by
    change Multiplicative.ofAdd (((ZMod.unitOfCoprime k hcop : (ZMod m)ˣ) : ZMod m) * 1) =
      Multiplicative.ofAdd (k • (1 : ZMod m))
    rw [mul_one, ZMod.coe_unitOfCoprime, nsmul_one]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he, map_pow,
    multiplierAction_generator, multiplierAction_generator, hpow, map_pow]

/-- Source: grp.products.order-pq-semidirect-nonabelian-unique.
The prime-order products are isomorphic by changing the acting generator. -/
theorem multiplierProductsIso {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {s t : (ZMod q)ˣ} (hs : orderOf s = p) (ht : orderOf t = p) :
    Nonempty (Multiplicative (ZMod q) ⋊[multiplierAction s hs.dvd] Multiplicative (ZMod p)
      ≃* Multiplicative (ZMod q) ⋊[multiplierAction t ht.dvd] Multiplicative (ZMod p)) := by
  obtain ⟨k, _, _, hcop, hpow⟩ := existsMultiplierPower hs ht
  exact ⟨multiplierReindex hs.dvd ht.dvd hcop hpow⟩

/-- Source: grp.products.order-pq-semidirect-nonabelian-unique.
There is exactly one exponent in the stated interval. -/
theorem uniqueMultiplierPower {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {s t : (ZMod q)ˣ} (hs : orderOf s = p) (ht : orderOf t = p) :
    ∃! k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ s = t ^ k := by
  obtain ⟨k, hpos, hlt, _, hpow⟩ := existsMultiplierPower hs ht
  refine ⟨k, ⟨hpos, by omega, hpow⟩, ?_⟩
  rintro j ⟨_, hj, hjpow⟩
  have he := (pow_inj_mod (x := t)).mp (hjpow.symm.trans hpow)
  rw [ht, Nat.mod_eq_of_lt (by omega : j < p), Nat.mod_eq_of_lt hlt] at he
  exact he

/-- Source: grp.products.metacyclic-equal-multiplier-subgroups.
The proof uses the exponent-lifting step of the cyclic acting group criterion directly,
via surjectivity of reduction on units. -/
theorem equalMultiplierSubgroups {m n : ℕ} [NeZero m] [NeZero n]
    {s t : (ZMod n)ˣ} (ht : orderOf t ∣ m) (he : zpowers s = zpowers t) :
    ∃ r : ℕ, r.Coprime m ∧ s = t ^ r := by
  have hst : s ∈ zpowers t := he ▸ mem_zpowers s
  have hts : t ∈ zpowers s := he.symm ▸ mem_zpowers t
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hst)
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hts)
  have hc : k.Coprime (orderOf t) := by
    apply Nat.coprime_of_mul_modEq_one l
    apply (pow_eq_pow_iff_modEq (x := t)).mp
    rw [pow_mul, hk, hl, pow_one]
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective ht (ZMod.unitOfCoprime k hc)
  let r := (u : ZMod m).val
  refine ⟨r, ZMod.val_coe_unit_coprime u, ?_⟩
  have hr := congrArg (fun v : (ZMod (orderOf t))ˣ => (v : ZMod (orderOf t))) hu
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime] at hr
  exact hk.symm.trans (pow_eq_pow_iff_modEq.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hr).symm)

/-- Source: grp.products.metacyclic-equal-multiplier-subgroups.
Once a unit exponent is lifted, multiplier reindexing gives the isomorphism. -/
theorem equalMultiplierSubgroupsIso {m n : ℕ} [NeZero m] [NeZero n]
    {s t : (ZMod n)ˣ} (hs : orderOf s ∣ m) (ht : orderOf t ∣ m)
    (he : zpowers s = zpowers t) :
    Nonempty (Multiplicative (ZMod n) ⋊[multiplierAction s hs] Multiplicative (ZMod m)
      ≃* Multiplicative (ZMod n) ⋊[multiplierAction t ht] Multiplicative (ZMod m)) := by
  obtain ⟨r, hcop, hpow⟩ := equalMultiplierSubgroups ht he
  exact ⟨multiplierReindex hs ht hcop hpow⟩

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, part 2.
Commuting the two canonical factors forces the action to fix every normal element. -/
theorem semidirectCommutative_iff {N H : Type*} [CommGroup N] [CommGroup H]
    (φ : H →* MulAut N) :
    (∀ a b : N ⋊[φ] H, a * b = b * a) ↔ φ = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    apply MulEquiv.ext
    intro n
    have hc := congrArg SemidirectProduct.left
      (h (SemidirectProduct.inr g) (SemidirectProduct.inl n))
    simpa using hc
  · rintro rfl a b
    apply (SemidirectProduct.mulEquivProd (N := N) (G := H)).injective
    simp [map_mul, mul_comm]

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, parts 1 and 3.
Over a prime acting modulus, every nontrivial generator image has order exactly `p`. -/
theorem existsNontrivialAction_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (∃ φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)), φ ≠ 1) ↔
      p ∣ q - 1 := by
  rw [← existsUnitOrder_iff p q]
  constructor
  · rintro ⟨φ, hφ⟩
    let g := Multiplicative.ofAdd (1 : ZMod p)
    have hne : φ g ≠ 1 := by
      intro h
      exact hφ ((MonoidHom.eq_iff_eq_on_generator mem_generator_powers _ _).mpr h)
    have hord := orderOf_map_dvd φ g
    rw [order_generator] at hord
    exact ⟨(unitAut q).symm (φ g), (unitAut q).symm.orderOf_eq _ |>.trans
      (orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.mp hord) hne)⟩
  · rintro ⟨t, ht⟩
    refine ⟨multiplierAction t ht.dvd, fun h => ?_⟩
    have he := multiplierAction_generator t ht.dvd
    rw [h] at he
    have ht1 : t = 1 := (unitAut q).injective (by simpa using he.symm)
    exact (Fact.out : p.Prime).ne_one (by simpa [ht1] using ht.symm)

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion, parts 2 and 4.
The existence claim is expressed by an action and two elements that fail to commute. -/
theorem existsNoncommutativeProduct_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (∃ φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)),
      ¬ ∀ a b : Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p), a * b = b * a) ↔
      p ∣ q - 1 := by
  simpa only [semidirectCommutative_iff] using existsNontrivialAction_iff p q

/-- Source: grp.products.false-nonabelian-pq-always-exists.witness.
This specializes the general action criterion to the order-15 witness. -/
theorem orderFifteenActionTrivial
    (φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 5))) : φ = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra h
  exact (by decide : ¬ 3 ∣ 5 - 1) ((existsNontrivialAction_iff 3 5).mp ⟨φ, h⟩)

/-- Source: grp.products.false-multiplier-order-determines-group.witness.
The three indicated units have order two and their cyclic subgroups are pairwise distinct. -/
theorem modulusFifteenMultiplierWitness :
    let a : (ZMod 15)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let b : (ZMod 15)ˣ := ZMod.unitOfCoprime 11 (by decide)
    let c : (ZMod 15)ˣ := ZMod.unitOfCoprime 14 (by decide)
    orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf c = 2 ∧
      zpowers a ≠ zpowers b ∧ zpowers a ≠ zpowers c ∧ zpowers b ≠ zpowers c := by
  dsimp only
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let a : (ZMod 15)ˣ := ZMod.unitOfCoprime 4 (by decide)
  let b : (ZMod 15)ˣ := ZMod.unitOfCoprime 11 (by decide)
  let c : (ZMod 15)ˣ := ZMod.unitOfCoprime 14 (by decide)
  have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
  have hc : orderOf c = 2 := orderOf_eq_prime (by decide) (by decide)
  have different (u v : (ZMod 15)ˣ) (hu : u ≠ 1) (huv : u ≠ v) (hv : orderOf v = 2) :
      zpowers u ≠ zpowers v := by
    intro h
    have hm : u ∈ zpowers v := h ▸ mem_zpowers u
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
    rw [Finset.mem_range, hv] at hi
    interval_cases i
    · exact hu (by simpa using he.symm)
    · exact huv (by simpa using he.symm)
  exact ⟨ha, hb, hc, different a b (by decide) (by decide) hb,
    different a c (by decide) (by decide) hc,
    different b c (by decide) (by decide) hc⟩

/-- Source: grp.products.affine-subgroup-conjugacy-classes.
Model the affine maps as translation and multiplier coordinates with the same product. -/
def affineMultiplierAction {q : ℕ} (U : Subgroup (ZMod q)ˣ) :
    U →* MulAut (Multiplicative (ZMod q)) :=
  (unitAut q).toMonoidHom.comp U.subtype

/-- Source: grp.products.affine-subgroup-conjugacy-classes.
This gives the exact class sets by testing membership of a second affine map.
The proof writes the conjugacy relation as `g * a = b * g` in coordinates.
Class cardinalities and counts are outside this declaration. -/
theorem affineConjugate_iff {q : ℕ} [Fact q.Prime] (U : Subgroup (ZMod q)ˣ)
    (b b' : ZMod q) (c c' : U) :
    IsConj
      (⟨Multiplicative.ofAdd b, c⟩ : Multiplicative (ZMod q) ⋊[affineMultiplierAction U] U)
      ⟨Multiplicative.ofAdd b', c'⟩ ↔
      c = c' ∧ (c = 1 → ∃ u : U, b' = ((u.val : (ZMod q)ˣ) : ZMod q) * b) := by
  let a : Multiplicative (ZMod q) ⋊[affineMultiplierAction U] U :=
    ⟨Multiplicative.ofAdd b, c⟩
  let a' : Multiplicative (ZMod q) ⋊[affineMultiplierAction U] U :=
    ⟨Multiplicative.ofAdd b', c'⟩
  change IsConj a a' ↔ _
  rw [isConj_iff]
  simp only [mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨⟨z, u⟩, h⟩
    have hr : u * c = c' * u := congrArg SemidirectProduct.right h
    have hc : c = c' := mul_left_cancel (hr.trans (mul_comm c' u))
    refine ⟨hc, fun h1 => ⟨u, ?_⟩⟩
    have hl := congrArg (fun x => Multiplicative.toAdd (SemidirectProduct.left x)) h
    change z.toAdd + (u.val : ZMod q) * b = b' + (c'.val : ZMod q) * z.toAdd at hl
    have h1' : c' = 1 := hc.symm.trans h1
    rw [h1'] at hl
    have he : z.toAdd + (u.val : ZMod q) * b = b' + z.toAdd := by simpa using hl
    rw [add_comm z.toAdd] at he
    exact (add_right_cancel he).symm
  · rintro ⟨rfl, h⟩
    have makeConjugate (z : ZMod q) (u : U)
        (hz : z + (u.val : ZMod q) * b = b' + (c.val : ZMod q) * z) :
        ∃ g, g * a = a' * g := by
      refine ⟨⟨Multiplicative.ofAdd z, u⟩, SemidirectProduct.ext ?_ ?_⟩
      · exact congrArg Multiplicative.ofAdd hz
      · exact mul_comm u c
    by_cases hc : c = 1
    · obtain ⟨u, rfl⟩ := h hc
      exact makeConjugate 0 u (by simp)
    · have hne : 1 - (c.val : ZMod q) ≠ 0 := by
        intro hzero
        exact hc (Subtype.ext (Units.ext (sub_eq_zero.mp hzero).symm))
      let z := (b' - b) / (1 - (c.val : ZMod q))
      have hz : z * (1 - (c.val : ZMod q)) = b' - b := div_mul_cancel₀ _ hne
      apply makeConjugate z 1
      change z + 1 * b = b' + (c.val : ZMod q) * z
      linear_combination hz

end Arche.Lessons.Products.OrderPQ
