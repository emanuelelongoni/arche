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

/-- Source: grp.products.metacyclic-equal-multiplier-subgroups.proof-apply-the-cyclic-acting-group-criterion.
Lift a generator exponent from the common image order to the acting group order. -/
private theorem liftPower {G : Type*} [Group G] {m : ℕ} [NeZero m]
    {s t : G} (ht : orderOf t ∣ m) (he : zpowers s = zpowers t) :
    ∃ r : ℕ, r.Coprime m ∧ s = t ^ r := by
  classical
  have ft := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, NeZero.pos m, orderOf_dvd_iff_pow_eq_one.mp ht⟩
  have hs : orderOf s = orderOf t := by rw [← Nat.card_zpowers, ← Nat.card_zpowers, he]
  have fs := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, NeZero.pos m, orderOf_dvd_iff_pow_eq_one.mp (hs ▸ ht : orderOf s ∣ m)⟩
  have hst : s ∈ zpowers t := he ▸ mem_zpowers s
  have hts : t ∈ zpowers s := he.symm ▸ mem_zpowers t
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (ft.mem_zpowers_iff_mem_range_orderOf.mp hst)
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (fs.mem_zpowers_iff_mem_range_orderOf.mp hts)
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
The proof uses the exponent-lifting step of the cyclic acting group criterion directly,
via surjectivity of reduction on units. -/
theorem equalMultiplierSubgroups {m n : ℕ} [NeZero m] [NeZero n]
    {s t : (ZMod n)ˣ} (ht : orderOf t ∣ m) (he : zpowers s = zpowers t) :
    ∃ r : ℕ, r.Coprime m ∧ s = t ^ r := by
  exact liftPower ht he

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

open Multiplicative

/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion.proof-element-of-order-p-among-units.
Evaluate the action at the canonical natural representative. -/
private theorem actionAt {m n : ℕ} [NeZero m]
    (φ : Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)))
    {u : (ZMod n)ˣ} (hu : φ (ofAdd 1) = unitAut n u) (j : ZMod m) :
    φ (ofAdd j) = unitAut n (u ^ j.val) := by
  have hj : ofAdd j = (ofAdd (1 : ZMod m)) ^ j.val := by
    change ofAdd j = ofAdd (j.val • (1 : ZMod m))
    rw [nsmul_one, ZMod.natCast_zmod_val]
  rw [hj, map_pow, hu, map_pow]

/-- Sources: grp.products.order-pq-semidirect-nonabelian-unique.proof-uniqueness-by-changing-the-generator
and grp.products.metacyclic-equal-multiplier-subgroups.proof-apply-the-cyclic-acting-group-criterion.
The pair map for every admissible change of generator. -/
private theorem pairChange {m n : ℕ} [NeZero m] {s t : (ZMod n)ˣ}
    (hs : orderOf s ∣ m) (ht : orderOf t ∣ m) {k : ℕ}
    (hc : k.Coprime m) (hk : s = t ^ k) :
    ∃ e : Multiplicative (ZMod n) ⋊[multiplierAction s hs] Multiplicative (ZMod m)
        ≃* Multiplicative (ZMod n) ⋊[multiplierAction t ht] Multiplicative (ZMod m),
      ∀ g, e g = ⟨g.left, g.right ^ k⟩ := by
  classical
  -- bijection: grp.homs.aut-of-cyclic via ZMod.AddAutEquivUnits and ZMod.unitOfCoprime.
  let θ : Multiplicative (ZMod n) ⋊[multiplierAction s hs] Multiplicative (ZMod m) →
      Multiplicative (ZMod n) ⋊[multiplierAction t ht] Multiplicative (ZMod m) :=
    fun g => ⟨g.left, g.right ^ k⟩
  have bij : Function.Bijective (fun j : Multiplicative (ZMod m) => j ^ k) := by
    have eq : (fun j : Multiplicative (ZMod m) => j ^ k) =
        ⇑(unitAut m (ZMod.unitOfCoprime k hc)) := by
      funext j
      change ofAdd (k • j.toAdd) = ofAdd ((ZMod.unitOfCoprime k hc : ZMod m) * j.toAdd)
      rw [ZMod.coe_unitOfCoprime, nsmul_eq_mul]
    rw [eq]
    exact MulEquiv.bijective _
  have hθ : Function.Bijective θ := by
    constructor
    · intro a b h
      have hl := congrArg SemidirectProduct.left h
      have hr := congrArg SemidirectProduct.right h
      exact SemidirectProduct.ext hl (bij.1 hr)
    · rintro ⟨y, j⟩
      obtain ⟨l, rfl⟩ := bij.2 j
      exact ⟨⟨y, l⟩, rfl⟩
  -- homomorphism (core): compare the two Mathlib SemidirectProduct multiplication rules.
  have mul : ∀ a b, θ (a * b) = θ a * θ b := by
    intro a b
    have key : t ^ (k * a.right.toAdd.val) = s ^ a.right.toAdd.val := by
      rw [pow_mul, ← hk]
    have compat : multiplierAction t ht (a.right ^ k) = multiplierAction s hs a.right := by
      let j := a.right.toAdd
      change multiplierAction t ht (ofAdd j ^ k) = multiplierAction s hs (ofAdd j)
      rw [map_pow, actionAt _ (multiplierAction_generator t ht),
        actionAt _ (multiplierAction_generator s hs), ← map_pow, ← pow_mul,
        Nat.mul_comm j.val, key]
    apply SemidirectProduct.ext
    · change a.left * multiplierAction s hs a.right b.left =
        a.left * multiplierAction t ht (a.right ^ k) b.left
      rw [compat]
    · exact mul_pow a.right b.right k
  exact ⟨{ Equiv.ofBijective θ hθ with map_mul' := mul }, fun _ => rfl⟩

/-- Source: grp.products.order-pq-semidirect-nonabelian-unique.proof-uniqueness-by-changing-the-generator. -/
theorem uniquenessByChangingTheGenerator {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {s t : (ZMod q)ˣ} (hs : orderOf s = p) (ht : orderOf t = p) :
    ∃ k : ℕ, (1 ≤ k ∧ k ≤ p - 1 ∧ s = t ^ k) ∧
      (∀ j : ℕ, 1 ≤ j ∧ j ≤ p - 1 ∧ s = t ^ j → j = k) ∧
      ∃ e : Multiplicative (ZMod q) ⋊[multiplierAction s hs.dvd] Multiplicative (ZMod p)
          ≃* Multiplicative (ZMod q) ⋊[multiplierAction t ht.dvd] Multiplicative (ZMod p),
        ∀ g, e g = ⟨g.left, g.right ^ k⟩ := by
  -- power: cyclic units (ZMod.isCyclic_units_prime), IsCyclic.subgroup_eq_iff_card_eq,
  -- then pow_inj_mod in uniqueMultiplierPower.
  obtain ⟨k, hk, uniq⟩ := uniqueMultiplierPower hs ht
  -- bijection: the nonzero representative is prime to p.
  have hc := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hk.1 (by have := hk.2.1; omega : k < p))).symm
  -- homomorphism: pairChange proves bijectivity then compares the coordinates.
  exact ⟨k, hk, uniq, pairChange hs.dvd ht.dvd hc hk.2.2⟩


/-- Source: grp.products.metacyclic-equal-multiplier-subgroups.proof-apply-the-cyclic-acting-group-criterion.
The image of a cyclic group is generated by the generator image. -/
private theorem rangeGenerator {H G : Type*} [Group H] [Group G] {x : H}
    (hx : ∀ a, a ∈ zpowers x) (φ : H →* G) : φ.range = zpowers (φ x) := by
  rw [MonoidHom.range_eq_map, ← (zpowers x).eq_top_iff'.mpr hx, MonoidHom.map_zpowers]

/-- Source: grp.products.metacyclic-equal-multiplier-subgroups.proof-apply-the-cyclic-acting-group-criterion.
quoted result: grp.products.semidirect-cyclic-acting-group, part 2 (exponent conclusion). -/
private theorem conjugateImageExponent {H N : Type*} [Group H] [Finite H] [Group N]
    {x : H} (hx : ∀ a, a ∈ zpowers x) (φ ψ : H →* MulAut N) (α : MulAut N)
    (h : φ.range.map (MulAut.conj α).toMonoidHom = ψ.range) :
    ∃ k : ℕ, k.Coprime (Nat.card H) ∧ ψ x ^ k = α * φ x * α⁻¹ := by
  rw [rangeGenerator hx φ, rangeGenerator hx ψ, MonoidHom.map_zpowers,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨k, hc, hk⟩ := liftPower ((orderOf_map_dvd ψ x).trans (orderOf_dvd_natCard x)) h
  exact ⟨k, hc, hk.symm⟩

-- Check that the displayed residue generates every unit by its first n powers.
private theorem byGenerator (n a : ℕ) [NeZero n] (ha : a.Coprime n)
    (test : ∀ i : Fin n, i.val.Coprime n → ∃ j : Fin n, (a : ZMod n) ^ j.val = i.val) :
    IsCyclic (ZMod n)ˣ := by
  refine ⟨ZMod.unitOfCoprime a ha, fun x => ?_⟩
  obtain ⟨j,hj⟩ := test ⟨x.val.val,x.val.val_lt⟩ (ZMod.val_coe_unit_coprime x)
  refine ⟨(j.val : ℤ), ?_⟩
  dsimp only at hj ⊢
  rw [zpow_natCast]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, hj, ZMod.natCast_zmod_val]

private theorem fourSquares (n : ℕ) [NeZero n] (card : n.totient = 4)
    (test : ∀ i : Fin n, i.val.Coprime n → (i.val : ZMod n) ^ 2 = 1) :
    ¬ IsCyclic (ZMod n)ˣ := by
  intro h
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have sq : x ^ 2 = 1 := by
    have e := test ⟨x.val.val,x.val.val_lt⟩ (ZMod.val_coe_unit_coprime x)
    apply Units.ext
    simpa using e
  have hd := orderOf_dvd_iff_pow_eq_one.mpr sq
  rw [orderOf_eq_card_of_forall_mem_zpowers hx, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, card] at hd
  exact (by decide : ¬ 4 ∣ 2) hd

private theorem threeInvolutions : ¬ IsCyclic (ZMod 15)ˣ := by
  let a := ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 15)
  let b := ZMod.unitOfCoprime 11 (by decide : Nat.Coprime 11 15)
  let c := ZMod.unitOfCoprime 14 (by decide : Nat.Coprime 14 15)
  have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
  have hc : orderOf c = 2 := orderOf_eq_prime (by decide) (by decide)
  intro h
  have same (x : (ZMod 15)ˣ) (hx : orderOf x = 2) : x ∈ zpowers a := by
    have e : zpowers x = zpowers a := IsCyclic.subgroup_eq_iff_card_eq.mpr
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, ha])
    rw [← e]; exact mem_zpowers x
  have card : Nat.card (zpowers a) = 2 := by rw [Nat.card_zpowers, ha]
  let u : zpowers a := ⟨a,mem_zpowers a⟩
  let v : zpowers a := ⟨b,same b hb⟩
  let w : zpowers a := ⟨c,same c hc⟩
  obtain ⟨y,_,uniq⟩ := (Nat.card_eq_two_iff' u).mp card
  have e : v = w := (uniq v (fun e => (by decide : b ≠ a) (congrArg Subtype.val e))).trans (uniq w (fun e => (by decide : c ≠ a) (congrArg Subtype.val e))).symm
  exact (by decide : b ≠ c) (congrArg Subtype.val e)

private theorem smallCyclicUnits (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 15) :
    IsCyclic (ZMod n)ˣ ↔ n ∉ ({8, 12, 15} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rintro (rfl | rfl | rfl)
    · exact fourSquares 8 (by decide) (by decide) h
    · exact fourSquares 12 (by decide) (by decide) h
    · exact threeInvolutions h
  · intro h
    interval_cases n
    · exact byGenerator 1 1 (by decide) (by decide)
    · exact byGenerator 2 1 (by decide) (by decide)
    · exact byGenerator 3 2 (by decide) (by decide)
    · exact byGenerator 4 3 (by decide) (by decide)
    · exact byGenerator 5 2 (by decide) (by decide)
    · exact byGenerator 6 5 (by decide) (by decide)
    · exact byGenerator 7 3 (by decide) (by decide)
    · omega
    · exact byGenerator 9 2 (by decide) (by decide)
    · exact byGenerator 10 3 (by decide) (by decide)
    · exact byGenerator 11 2 (by decide) (by decide)
    · omega
    · exact byGenerator 13 2 (by decide) (by decide)
    · exact byGenerator 14 3 (by decide) (by decide)
    · omega

-- Step 1: the integer congruence gives an explicit inverse k^(m-1).
def integerMultiplier {m n : ℕ} [NeZero m] (k : ℤ)
    (h : k ^ m ≡ 1 [ZMOD (n : ℤ)]) : (ZMod n)ˣ := by
  have inv : (k : ZMod n) * (k : ZMod n) ^ (m - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos m), ← Int.cast_pow]
    simpa using (ZMod.intCast_eq_intCast_iff _ _ n).mpr h
  exact ⟨k, (k : ZMod n) ^ (m - 1), inv, (mul_comm _ _).trans inv⟩

theorem integerMultiplierOrder {m n : ℕ} [NeZero m] (k : ℤ)
    (h : k ^ m ≡ 1 [ZMOD (n : ℤ)]) : orderOf (integerMultiplier k h) ∣ m := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (k : ZMod n) ^ m = 1
  simpa using (ZMod.intCast_eq_intCast_iff _ _ n).mpr h

-- For negative r as well, reduction modulo m preserves both powers.
private theorem integerPairChange {m n : ℕ} [NeZero m] {s t : (ZMod n)ˣ}
    (hs : orderOf s ∣ m) (ht : orderOf t ∣ m) (r : ℤ)
    (hc : IsCoprime r (m : ℤ)) (hr : s = t ^ r) :
    ∃ e : Multiplicative (ZMod n) ⋊[multiplierAction s hs] Multiplicative (ZMod m)
        ≃* Multiplicative (ZMod n) ⋊[multiplierAction t ht] Multiplicative (ZMod m),
      ∀ g, e g = ⟨g.left, g.right ^ r⟩ := by
  let k := (r : ZMod m).val
  have eq : (k : ZMod m) = (r : ZMod m) := ZMod.natCast_zmod_val _
  have cop : k.Coprime m := by
    rw [← ZMod.isUnit_iff_coprime, eq]
    apply isCoprime_zero_right.mp
    simpa using hc.map (Int.castRingHom (ZMod m))
  have modr : (k : ℤ) ≡ r [ZMOD (m : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ m).mp (by simpa using eq)
  have reduce {G : Type} [Group G] (x : G) (d : orderOf x ∣ m) : x ^ k = x ^ r := by
    rw [← zpow_natCast]
    exact zpow_eq_zpow_iff_modEq.mpr (modr.of_dvd (Int.natCast_dvd_natCast.mpr d))
  obtain ⟨e,he⟩ := pairChange hs ht cop (hr.trans (reduce t ht).symm)
  refine ⟨e,fun g => ?_⟩
  have d : orderOf g.right ∣ m := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using _root_.orderOf_dvd_natCard g.right
  rw [he, reduce g.right d]

/-- Source: grp.products.metacyclic-equal-multiplier-subgroups.proof-apply-the-cyclic-acting-group-criterion.
The corollary is independent of the equal-subgroup hypothesis of the main implication. -/
theorem applyTheCyclicActingGroupCriterion {m n : ℕ} [NeZero m] [NeZero n]
    (k k' : ℤ) (hk : k ^ m ≡ 1 [ZMOD (n : ℤ)]) (hk' : k' ^ m ≡ 1 [ZMOD (n : ℤ)]) :
    let s := integerMultiplier k hk
    let t := integerMultiplier k' hk'
    let hs := integerMultiplierOrder k hk
    let ht := integerMultiplierOrder k' hk'
    let φ := multiplierAction s hs
    let ψ := multiplierAction t ht
    let S := Multiplicative (ZMod n) ⋊[φ] Multiplicative (ZMod m)
    let T := Multiplicative (ZMod n) ⋊[ψ] Multiplicative (ZMod m)
    (zpowers s = zpowers t →
      φ.range = ψ.range ∧ (∃ r : ℤ, IsCoprime r (m : ℤ) ∧ s = t ^ r) ∧
      (∀ r : ℤ, IsCoprime r (m : ℤ) → s = t ^ r → ∃ e : S ≃* T, ∀ g, e g = ⟨g.left, g.right ^ r⟩) ∧
      Nonempty (S ≃* T)) ∧
    (IsCyclic (ZMod n)ˣ → orderOf s = orderOf t →
      zpowers s = zpowers t ∧ Nonempty (S ≃* T)) ∧
    (IsCyclic (ZMod n)ˣ ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p l : ℕ,
      p.Prime ∧ Odd p ∧ 1 ≤ l ∧ (n = p ^ l ∨ n = 2 * p ^ l)) ∧
    (n ≤ 15 → (IsCyclic (ZMod n)ˣ ↔ n ∉ ({8, 12, 15} : Set ℕ))) := by
  intro s t hs ht φ ψ S T
  -- actions: grp.homs.aut-of-cyclic via unitAut, with generator images μ_s and μ_t.
  have actions (u : (ZMod n)ˣ) (hu : orderOf u ∣ m) :
      (multiplierAction u hu).range = (zpowers u).map (unitAut n).toMonoidHom := by
    rw [rangeGenerator mem_generator_powers, multiplierAction_generator,
      MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom]
  -- same-image
  have same (he : zpowers s = zpowers t) : φ.range = ψ.range := by
    rw [actions s hs, actions t ht, he]
  -- exponent (core): apply the quoted action theorem with α = 1.
  have exponent (he : zpowers s = zpowers t) : ∃ r : ℕ, r.Coprime m ∧ s = t ^ r := by
    obtain ⟨r, hc, hr⟩ := conjugateImageExponent mem_generator_powers φ ψ 1 (by
      rw [same he]
      have idc : (MulAut.conj (1 : MulAut (Multiplicative (ZMod n)))).toMonoidHom =
          MonoidHom.id _ := by ext a; simp
      rw [idc, Subgroup.map_id])
    refine ⟨r, by simpa [Nat.card_eq_fintype_card, ZMod.card] using hc, (unitAut n).injective ?_⟩
    simpa [φ, ψ, multiplierAction_generator, map_pow] using hr.symm
  -- any-exponent: first the bijection, then the product comparison in pairChange.
  have integerExp (he : zpowers s = zpowers t) : ∃ r : ℤ, IsCoprime r (m : ℤ) ∧ s = t ^ r := by
    obtain ⟨r,hc,hr⟩ := exponent he
    exact ⟨r, Nat.isCoprime_iff_coprime.mpr hc, by rw [zpow_natCast, hr]⟩
  have anyExp (r : ℤ) (hc : IsCoprime r (m : ℤ)) (hr : s = t ^ r) :
      ∃ e : S ≃* T, ∀ g, e g = ⟨g.left, g.right ^ r⟩ := integerPairChange hs ht r hc hr
  have iso (he : zpowers s = zpowers t) : Nonempty (S ≃* T) := by
    obtain ⟨r, hc, hr⟩ := integerExp he
    exact ⟨(anyExp r hc hr).choose⟩
  -- corollary: grp.foundations.subgroups-of-cyclic via IsCyclic.subgroup_eq_iff_card_eq.
  refine ⟨fun he => ⟨same he, integerExp he, anyExp, iso he⟩, ?_,
    by simpa only [NeZero.ne n, false_or] using ZMod.isCyclic_units_iff n, smallCyclicUnits n (NeZero.pos n)⟩
  intro hcyc hord
  have he : zpowers s = zpowers t :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hord])
  exact ⟨he, iso he⟩


/-- Source: grp.products.order-pq-semidirect-nonabelian-criterion.proof-element-of-order-p-among-units.
All four parts, including the product law and counts on both sides of the correspondence. -/
theorem elementOfOrderPAmongUnits (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    let H := Multiplicative (ZMod p)
    let N := Multiplicative (ZMod q)
    let A := H →* MulAut N
    let x := ofAdd (1 : ZMod p)
    let R := {t : (ZMod q)ˣ // t ^ p = 1 ∧ t ≠ 1}
    let D := {φ : A // φ ≠ 1}
    (∀ φ : A, ∃! t : (ZMod q)ˣ, φ x = unitAut q t) ∧
    (∀ t : (ZMod q)ˣ, t ^ p = 1 → ∃! φ : A, φ x = unitAut q t) ∧
    (∀ (φ : A) (t : (ZMod q)ˣ), φ x = unitAut q t →
      t ^ p = 1 ∧ (φ = 1 ↔ t = 1) ∧
      (∀ j : ZMod p, φ (ofAdd j) = unitAut q (t ^ j.val)) ∧
      ∀ a b : N ⋊[φ] H, a * b =
        ⟨ofAdd (a.left.toAdd + ((t ^ a.right.toAdd.val : (ZMod q)ˣ) : ZMod q) * b.left.toAdd),
          a.right * b.right⟩) ∧
    (∀ t : (ZMod q)ˣ, t ^ p = 1 → t ≠ 1 → orderOf t = p) ∧
    (∀ φ : A, (∀ a b : N ⋊[φ] H, a * b = b * a) ↔ φ = 1) ∧
    Nat.card {t : (ZMod q)ˣ // t ^ p = 1} = p.gcd (q - 1) ∧
    (∃ e : D ≃ R, ∀ φ, φ.val x = unitAut q (e φ).val) ∧
    Nat.card R = (if p ∣ q - 1 then p - 1 else 0) ∧
    Nat.card D = Nat.card R ∧
    ((∃ φ : A, φ ≠ 1) ↔ p ∣ q - 1) ∧
    (p ∣ q - 1 → Nat.card {t : (ZMod q)ˣ // orderOf t = p} = p - 1 ∧
      ∀ (t : (ZMod q)ˣ) (ht : orderOf t = p),
        ¬ ∀ a b : N ⋊[multiplierAction t ht.dvd] H, a * b = b * a) ∧
    (¬ p ∣ q - 1 → (∀ φ : A, φ = 1 ∧ Nonempty (N ⋊[φ] H ≃* N × H)) ∧
      Nat.card (N × H) = p * q ∧ (IsCyclic (N × H) ↔ p ≠ q)) := by
  classical
  intro H N A x R D
  have hp := (Fact.out : p.Prime)
  -- actions: grp.homs.aut-of-cyclic via ZMod.AddAutEquivUnits in unitAut.
  let u (φ : A) := (unitAut q).symm (φ x)
  have gen (φ : A) : φ x = unitAut q (u φ) := ((unitAut q).apply_symm_apply _).symm
  have root (φ : A) (t : (ZMod q)ˣ) (h : φ x = unitAut q t) : t ^ p = 1 := by
    have hd := orderOf_map_dvd φ x
    rw [h, (unitAut q).orderOf_eq, order_generator] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  -- grp.homs.homs-from-cyclic via monoidHomOfForallMemZpowers in multiplierAction
  -- and MonoidHom.eq_iff_eq_on_generator.
  have ext (φ ψ : A) : φ = ψ ↔ φ x = ψ x :=
    MonoidHom.eq_iff_eq_on_generator mem_generator_powers _ _
  have trivial (φ : A) (t : (ZMod q)ˣ) (h : φ x = unitAut q t) : φ = 1 ↔ t = 1 := by
    rw [ext, h, MonoidHom.one_apply, (unitAut q).map_eq_one_iff]
  have ord (t : (ZMod q)ˣ) (h : t ^ p = 1) (hne : t ≠ 1) : orderOf t = p :=
    orderOf_eq_prime h hne
  refine ⟨fun φ => ⟨u φ, gen φ, fun t h => (unitAut q).injective (h.symm.trans (gen φ))⟩,
    ?_, ?_, ord, ?_⟩
  · intro t h
    let ht := orderOf_dvd_iff_pow_eq_one.mpr h
    exact ⟨multiplierAction t ht, multiplierAction_generator t ht,
      fun φ he => (ext _ _).mpr (he.trans (multiplierAction_generator t ht).symm)⟩
  · intro φ t h
    refine ⟨root φ t h, trivial φ t h, actionAt φ h, ?_⟩
    -- grp.products.semidirect-product: Mathlib SemidirectProduct multiplication.
    intro a b
    refine SemidirectProduct.ext ?_ rfl
    change a.left * φ (ofAdd a.right.toAdd) b.left = _
    rw [actionAt φ h]
    rfl
  -- abelian-iff-trivial: grp.products.semidirect-abelian-iff.
  refine ⟨fun φ => semidirectCommutative_iff φ, ?_⟩
  -- count-roots (core): restrict the generator correspondence away from the identity.
  let e : D ≃ R := {
    toFun := fun φ => ⟨u φ.val, root _ _ (gen φ.val), (trivial _ _ (gen φ.val)).not.mp φ.property⟩
    invFun := fun t =>
      let ht := orderOf_dvd_iff_pow_eq_one.mpr t.property.1
      ⟨multiplierAction t.val ht,
        (trivial _ _ (multiplierAction_generator t.val ht)).not.mpr t.property.2⟩
    left_inv := fun φ => Subtype.ext ((ext _ _).mpr
      ((multiplierAction_generator (u φ.val)
        (orderOf_dvd_iff_pow_eq_one.mpr (root _ _ (gen φ.val)))).trans (gen φ.val).symm))
    right_inv := fun t => Subtype.ext ((unitAut q).injective
      ((gen _).symm.trans (multiplierAction_generator t.val
        (orderOf_dvd_iff_pow_eq_one.mpr t.property.1)))) }
  -- grp.foundations.primitive-root-mod-p: ZMod.isCyclic_units_prime and ZMod.card_units.
  -- IsCyclic.card_powMonoidHom_ker counts exactly the solutions t^p = 1.
  have roots : Nat.card {t : (ZMod q)ˣ // t ^ p = 1} = p.gcd (q - 1) := by
    change Nat.card (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ).ker = _
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units, Nat.gcd_comm]
  have count : Nat.card R = if p ∣ q - 1 then p - 1 else 0 := by
    let one : {t : (ZMod q)ˣ // t ^ p = 1} := ⟨1, one_pow _⟩
    have remove := Fintype.card_subtype_compl (fun t => t = one)
    rw [Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      roots] at remove
    have erase : Nat.card R = p.gcd (q - 1) - 1 := by
      refine Eq.trans (Nat.card_congr ?_) remove
      exact ⟨fun t => ⟨⟨t.val, t.property.1⟩, fun h => t.property.2 (congrArg Subtype.val h)⟩,
        fun t => ⟨t.val.val, t.val.property, fun h => t.property (Subtype.ext h)⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [erase]
    split
    · rename_i h
      rw [Nat.gcd_eq_left h]
    · rename_i h
      rw [(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one]
  have existsAction : (∃ φ : A, φ ≠ 1) ↔ p ∣ q - 1 := by
    have pos : 0 < Nat.card R ↔ Nonempty R := Nat.card_pos_iff.trans (and_iff_left inferInstance)
    rw [← nonempty_subtype, e.nonempty_congr, ← pos, count]
    have := hp.two_le
    split <;> omega
  refine ⟨roots, ⟨e, fun φ => gen φ.val⟩, count, Nat.card_congr e, existsAction, ?_, ?_⟩
  -- two-cases
  · intro hd
    have ne (t : (ZMod q)ˣ) (ht : orderOf t = p) : t ≠ 1 := by
      rintro rfl
      exact hp.ne_one (by simpa using ht.symm)
    constructor
    · refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_))
        (count.trans (ite_eq_left hd))
      exact ⟨fun ht => ⟨orderOf_dvd_iff_pow_eq_one.mp ht.dvd, ne t ht⟩,
        fun h => ord t h.1 h.2⟩
    · intro t ht
      rw [semidirectCommutative_iff, trivial _ _ (multiplierAction_generator t ht.dvd)]
      exact ne t ht
  · intro hd
    refine ⟨?_, ?_, ?_⟩
    · intro φ
      have h : φ = 1 := Classical.byContradiction fun hn => hd (existsAction.mp ⟨φ, hn⟩)
      -- grp.products.semidirect-direct-iff-trivial-action.
      exact ⟨h, by rw [h]; exact ⟨SemidirectProduct.mulEquivProd⟩⟩
    · simp [N, H, Nat.card_eq_fintype_card, ZMod.card, Nat.mul_comm]
    · -- grp.products.crt via Group.isCyclic_prod_iff and Nat.coprime_primes.
      rw [Group.isCyclic_prod_iff]
      simp [N, H, Nat.card_eq_fintype_card, ZMod.card,
        Nat.coprime_primes (Fact.out : q.Prime) hp, ne_comm,
        show IsAddCyclic (ZMod q) from inferInstance,
        show IsAddCyclic (ZMod p) from inferInstance]

end Arche.Lessons.Products.OrderPQ
