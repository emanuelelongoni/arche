import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Foundations.MixedSheet

namespace Arche.Lessons.Cosets.QuotientGroup

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

def CosetMultiplicationWellDefined (H : Subgroup G) : Prop :=
  ∀ a a' b b' : G, a • (H : Set G) = a' • (H : Set G) →
    b • (H : Set G) = b' • (H : Set G) →
    (a * b) • (H : Set G) = (a' * b') • (H : Set G)

-- grp.cosets.coset-multiplication-well-defined.proof-change-representatives
theorem cosetMultiplicationByChangingRepresentatives (H : Subgroup G) :
    H.Normal → CosetMultiplicationWellDefined H := by
  intro normal a a' b b' ea eb
  let : H.Normal := normal
  have hn := ((leftCoset_eq_iff H).mp ea)
  have hn' := ((leftCoset_eq_iff H).mp eb)
  let n := a⁻¹ * a'
  let n' := b⁻¹ * b'
  have ea' : a' = a * n := by simp [n]
  have eb' : b' = b * n' := by simp [n']
  let n'' := b⁻¹ * n * b
  have ⟨eq, mem⟩ := (NormalSubgroups.movePastNormalBySolving H b (n := n) hn).2
  apply (leftCoset_eq_iff H).mpr
  rw [ea', eb']
  have rearrange : (a * n) * (b * n') = (a * b) * (n'' * n') := by
    calc
      _ = a * (n * b) * n' := by simp only [mul_assoc]
      _ = _ := by
        have move : n * b = b * n'' := eq
        simpa only [mul_assoc] using congrArg (fun z : G => a * z * n') move
  rw [rearrange, inv_mul_cancel_left]
  exact H.mul_mem mem hn'

theorem cosetMultiplicationSpecialCaseForcesNormal (H : Subgroup G)
    (test : ∀ h ∈ H, ∀ b : G, b • (H : Set G) = (h * b) • (H : Set G)) :
    H.Normal where
  conj_mem h hh g := by
    have mem := (leftCoset_eq_iff H).mp (test h hh g⁻¹)
    simpa only [inv_inv, mul_assoc] using mem

theorem cosetMultiplicationIffNormalByChangingRepresentatives (H : Subgroup G) :
    CosetMultiplicationWellDefined H ↔ H.Normal := by
  refine ⟨fun well => cosetMultiplicationSpecialCaseForcesNormal H ?_,
    cosetMultiplicationByChangingRepresentatives H⟩
  intro h hh b
  have eq : (1 : G) • (H : Set G) = h • (H : Set G) :=
    (leftCoset_eq_iff H).mpr (by simpa using hh)
  simpa only [one_mul] using well 1 h b b eq rfl

def MultiplicationCompatible {M : Type*} [Monoid M] (R : Setoid M) : Prop :=
  ∀ ⦃a a' b b' : M⦄, R.r a a' → R.r b b' → R.r (a * b) (a' * b')

def multiplyBlocks {M : Type*} [Monoid M] (R : Setoid M) (compatible : MultiplicationCompatible R) :
    Quotient R → Quotient R → Quotient R :=
  Quotient.map₂ (· * ·) fun _ _ h1 _ _ h2 => compatible h1 h2

theorem compatibleBlocksMonoidAxioms {M : Type*} [Monoid M] (R : Setoid M)
    (compatible : MultiplicationCompatible R) :
    let op := multiplyBlocks R compatible
    let e : Quotient R := Quotient.mk R 1
    (∀ a b c, op (op a b) c = op a (op b c)) ∧ (∀ a, op e a = a ∧ op a e = a) := by
  intro op e
  constructor
  · intro a b c
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    rename_i a b c
    change Quotient.mk R ((a * b) * c) = Quotient.mk R (a * (b * c))
    rw [mul_assoc]
  · intro a
    induction a using Quotient.inductionOn
    rename_i a
    change Quotient.mk R (1 * a) = Quotient.mk R a ∧ Quotient.mk R (a * 1) = Quotient.mk R a
    simp

theorem compatibleBlocksGroupInverses (R : Setoid G) (compatible : MultiplicationCompatible R)
    (a : G) :
    multiplyBlocks R compatible (Quotient.mk R a⁻¹) (Quotient.mk R a) = Quotient.mk R 1 ∧
    multiplyBlocks R compatible (Quotient.mk R a) (Quotient.mk R a⁻¹) = Quotient.mk R 1 := by
  change Quotient.mk R (a⁻¹ * a) = Quotient.mk R 1 ∧ Quotient.mk R (a * a⁻¹) = Quotient.mk R 1
  simp

-- grp.cosets.compatible-partition-is-normal-cosets.proof-block-of-the-identity
def quotientIdentityBlock (R : Setoid G) (compatible : MultiplicationCompatible R) : Subgroup G where
  carrier := {x | R.r x 1}
  one_mem' := R.refl 1
  mul_mem' {x y} hx hy := by
    exact (mul_one (1 : G)) ▸ compatible hx hy
  inv_mem' {x} hx := by
    apply R.symm
    simpa only [inv_mul_cancel, mul_one] using compatible (R.refl x⁻¹) hx

theorem compatibleIdentityBlockNormal (R : Setoid G) (compatible : MultiplicationCompatible R) :
    (quotientIdentityBlock R compatible).Normal where
  conj_mem x hx g := by
    have left := compatible (R.refl g) (show R.r x 1 from hx)
    have both := compatible left (R.refl g⁻¹)
    change R.r (g * x * g⁻¹) 1
    simpa only [mul_one, mul_inv_cancel] using both

theorem compatibleBlocksAreNormalCosets (R : Setoid G) (compatible : MultiplicationCompatible R) :
    let H := quotientIdentityBlock R compatible
    H.Normal ∧ ∀ a b, R.r a b ↔ b ∈ a • (H : Set G) := by
  intro H
  refine ⟨compatibleIdentityBlockNormal R compatible, fun a b => ?_⟩
  rw [mem_leftCoset_iff]
  change R.r a b ↔ R.r (a⁻¹ * b) 1
  constructor
  · intro h
    apply R.symm
    simpa only [inv_mul_cancel] using compatible (R.refl a⁻¹) h
  · intro h
    apply R.symm
    simpa only [mul_inv_cancel_left, mul_one] using compatible (R.refl a) h

theorem normalCosetPartitionCompatible (H : Subgroup G) [normal : H.Normal] :
    MultiplicationCompatible (_root_.QuotientGroup.leftRel H) := by
  intro a a' b b' ha hb
  have ab := cosetMultiplicationByChangingRepresentatives H normal a a' b b'
    ((leftCoset_eq_iff H).mpr (_root_.QuotientGroup.leftRel_apply.mp ha))
    ((leftCoset_eq_iff H).mpr (_root_.QuotientGroup.leftRel_apply.mp hb))
  exact _root_.QuotientGroup.leftRel_apply.mpr ((leftCoset_eq_iff H).mp ab)

-- grp.cosets.quotient-group.proof-set-product-of-cosets
theorem quotientCosetSetProduct (H : Subgroup G) [normal : H.Normal] (a b : G) :
    (a • (H : Set G)) * (b • (H : Set G)) = (a * b) • (H : Set G) :=
  NormalSubgroups.normalCosetProductsByAssociativity H (eq_cosets_of_normal H normal) a b

-- grp.cosets.coset-multiplication-well-defined.proof-through-compatible-partitions
theorem cosetMultiplicationIffNormalByCompatiblePartitions (H : Subgroup G) :
    CosetMultiplicationWellDefined H ↔ H.Normal := by
  constructor
  · intro well
    let R := _root_.QuotientGroup.leftRel H
    have comp : MultiplicationCompatible R := by
      intro a a' b b' h k
      exact _root_.QuotientGroup.leftRel_apply.mpr ((leftCoset_eq_iff H).mp (well a a' b b'
        ((leftCoset_eq_iff H).mpr (_root_.QuotientGroup.leftRel_apply.mp h))
        ((leftCoset_eq_iff H).mpr (_root_.QuotientGroup.leftRel_apply.mp k))))
    have equal : quotientIdentityBlock R comp = H := by
      ext x
      change _root_.QuotientGroup.leftRel H x 1 ↔ x ∈ H
      rw [_root_.QuotientGroup.leftRel_apply, mul_one, inv_mem_iff]
    rw [← equal]
    exact compatibleIdentityBlockNormal R comp
  · intro normal a a' b b' ea eb
    let : H.Normal := normal
    have hit : a' * b' ∈ (a' • (H : Set G)) * (b' • (H : Set G)) :=
      Set.mem_mul.mpr ⟨a', by simpa using mem_leftCoset a' H.one_mem,
        b', by simpa using mem_leftCoset b' H.one_mem, rfl⟩
    rw [← ea, ← eb, quotientCosetSetProduct H] at hit
    exact (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff _).mp hit)

section

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.quotient-group.proof-axioms-descend
theorem quotientAxiomsFromRepresentatives (N : Subgroup G) [N.Normal] :
    (∀ a b c : G ⧸ N, (a * b) * c = a * (b * c)) ∧
    (∀ a : G, (1 : G ⧸ N) * a = (a : G ⧸ N) ∧ (a : G ⧸ N) * 1 = a) ∧
    (∀ a : G, (a⁻¹ : G) * (a : G ⧸ N) = 1 ∧ (a : G ⧸ N) * (a⁻¹ : G) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective N y
    obtain ⟨c, rfl⟩ := _root_.QuotientGroup.mk'_surjective N z
    change ((a * b * c : G) : G ⧸ N) = ((a * (b * c) : G) : G ⧸ N)
    rw [mul_assoc]
  · intro a
    change (((1 * a : G) : G ⧸ N) = a) ∧ (((a * 1 : G) : G ⧸ N) = a)
    simp
  · intro a
    change (((a⁻¹ * a : G) : G ⧸ N) = 1) ∧ (((a * a⁻¹ : G) : G ⧸ N) = 1)
    rw [inv_mul_cancel, mul_inv_cancel]
    exact ⟨rfl, rfl⟩

theorem quotientPowerByInduction (N : Subgroup G) [N.Normal] (a : G) (k : ℕ) :
    (a : G ⧸ N) ^ k = (a ^ k : G) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    rfl

theorem quotientIntegerPowerByInverses (N : Subgroup G) [N.Normal] (a : G) (k : ℤ) :
    (a : G ⧸ N) ^ k = (a ^ k : G) := by
  cases k with
  | ofNat n =>
    change (a : G ⧸ N) ^ (n : ℤ) = ((a ^ (n : ℤ) : G) : G ⧸ N)
    simpa only [zpow_natCast] using quotientPowerByInduction N a n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, quotientPowerByInduction N]
    rfl

theorem quotientCosetEqualIffRightFactor (N : Subgroup G) [N.Normal] (a b : G) :
    ((a : G ⧸ N) = b ↔ a⁻¹ * b ∈ N) ∧
    ((a : G ⧸ N) = b ↔ ∃ n ∈ N, b = a * n) := by
  have eq := (_root_.QuotientGroup.eq (s := N) (a := a) (b := b))
  refine ⟨eq, eq.trans ⟨?_, ?_⟩⟩
  · intro h
    exact ⟨a⁻¹ * b, h, (mul_inv_cancel_left a b).symm⟩
  · rintro ⟨n, hn, rfl⟩
    rwa [inv_mul_cancel_left]

-- Proof B uses associativity of subsets, then checks the identity coset and
-- inverse coset using the set-product formula.
-- grp.cosets.quotient-group.proof-set-product-of-cosets
theorem quotientSetProductAxioms (N : Subgroup G) [N.Normal] (a b c : G) :
    ((a • (N : Set G)) * (b • (N : Set G))) * (c • (N : Set G)) =
      (a • (N : Set G)) * ((b • (N : Set G)) * (c • (N : Set G))) ∧
    ((N : Set G) * (a • (N : Set G)) = a • (N : Set G) ∧
      (a • (N : Set G)) * (N : Set G) = a • (N : Set G)) ∧
    (((a⁻¹ • (N : Set G)) * (a • (N : Set G))) = (N : Set G) ∧
      (a • (N : Set G)) * (a⁻¹ • (N : Set G)) = (N : Set G)) := by
  refine ⟨mul_assoc _ _ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [one_smul, one_mul] using quotientCosetSetProduct N (1 : G) a
  · simpa only [one_smul, mul_one] using quotientCosetSetProduct N a (1 : G)
  · simpa only [one_smul, inv_mul_cancel] using quotientCosetSetProduct N a⁻¹ a
  · simpa only [one_smul, mul_inv_cancel] using quotientCosetSetProduct N a a⁻¹

-- grp.cosets.order-in-quotient.proof-coset-power-is-the-identity-coset
theorem quotientPowerOneIff (N : Subgroup G) [N.Normal] (g : G) (k : ℤ) :
    (g : G ⧸ N) ^ k = 1 ↔ g ^ k ∈ N := by
  rw [quotientIntegerPowerByInverses]
  exact _root_.QuotientGroup.eq_one_iff _

theorem quotientNatPowerOneIff (N : Subgroup G) [N.Normal] (g : G) (k : ℕ) :
    (g : G ⧸ N) ^ k = 1 ↔ g ^ k ∈ N := by
  rw [quotientPowerByInduction]
  exact _root_.QuotientGroup.eq_one_iff _

theorem quotientOrderByPowerMembership (N : Subgroup G) [N.Normal] (g : G) :
    (∀ m : ℕ, orderOf (g : G ⧸ N) ∣ m ↔ g ^ m ∈ N) ∧
    (∀ k : ℕ, 0 < k → (orderOf (g : G ⧸ N) = k ↔
      g ^ k ∈ N ∧ ∀ j : ℕ, j < k → 0 < j → g ^ j ∉ N)) := by
  refine ⟨fun m => orderOf_dvd_iff_pow_eq_one.trans (quotientNatPowerOneIff N g m), ?_⟩
  intro k hk
  rw [orderOf_eq_iff hk, quotientNatPowerOneIff N g k]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun _ => forall_congr' fun _ => not_congr (quotientNatPowerOneIff N g j)

theorem quotientOrderDividesOriginalByPower (N : Subgroup G) [N.Normal] (g : G) :
    orderOf (g : G ⧸ N) ∣ orderOf g := by
  apply (quotientOrderByPowerMembership N g).1 (orderOf g) |>.mpr
  rw [pow_orderOf_eq_one]
  exact N.one_mem

theorem quotientOrderDividesFiniteIndex (N : Subgroup G) [N.Normal] [N.FiniteIndex] (g : G) :
    orderOf (g : G ⧸ N) ∣ N.index ∧ g ^ N.index ∈ N := by
  have orderDvd : orderOf (g : G ⧸ N) ∣ N.index := _root_.orderOf_dvd_natCard (g : G ⧸ N)
  exact ⟨orderDvd, ((quotientOrderByPowerMembership N g).1 _).mp orderDvd⟩

end

section

open Subgroup

variable {G : Type*} [Group G]

-- grp.cosets.quotient-inherits.proof-push-generators-and-identities-down
private theorem quotientWordInImageClosure (N : Subgroup G) [N.Normal]
    (S : Set G) {g : G} (hg : g ∈ closure S) :
    _root_.QuotientGroup.mk' N g ∈ closure (_root_.QuotientGroup.mk' N '' S) := by
  let f := _root_.QuotientGroup.mk' N
  let H := closure (f '' S)
  change f g ∈ H
  induction hg using closure_induction with
  | mem x hx => exact subset_closure ⟨x, hx, rfl⟩
  | one => exact (map_one f).symm ▸ H.one_mem
  | mul x y _ _ hx hy => exact (map_mul f x y).symm ▸ H.mul_mem hx hy
  | inv x _ hx => exact (map_inv f x).symm ▸ H.inv_mem hx

theorem quotientGeneratedByCosetsOfGenerators (N : Subgroup G) [N.Normal]
    (S : Set G) (generates : closure S = ⊤) :
    closure (_root_.QuotientGroup.mk' N '' S) = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨g, rfl⟩ := _root_.QuotientGroup.mk'_surjective N q
  exact quotientWordInImageClosure N S (generates.symm ▸ mem_top g)

theorem quotientGeneratedByImageOfFiniteList (N : Subgroup G) [N.Normal] (l : List G)
    (generates : closure {x | x ∈ l} = ⊤) :
    closure {q | q ∈ l.map (_root_.QuotientGroup.mk' N)} = ⊤ ∧
      (l.map (_root_.QuotientGroup.mk' N)).length = l.length := by
  refine ⟨?_, List.length_map _⟩
  have eq : {q | q ∈ l.map (_root_.QuotientGroup.mk' N)} =
      _root_.QuotientGroup.mk' N '' {x | x ∈ l} := by
    ext q
    exact List.mem_map
  rw [eq]
  exact quotientGeneratedByCosetsOfGenerators N _ generates

theorem quotientCommutativeIffCommuteModulo (N : Subgroup G) [N.Normal] :
    (∀ x y : G ⧸ N, x * y = y * x) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N := by
  have rep (a b : G) : (a : G ⧸ N) * (b : G ⧸ N) = (b : G ⧸ N) * (a : G ⧸ N) ↔
      a⁻¹ * b⁻¹ * a * b ∈ N := by
    change ((a * b : G) : G ⧸ N) = (b * a : G) ↔ _
    rw [eq_comm, _root_.QuotientGroup.eq]
    simp only [mul_inv_rev, mul_assoc]
  constructor
  · intro h a b
    simpa only [inv_inv] using (rep a⁻¹ b⁻¹).mp (h _ _)
  · intro h x y
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective N y
    exact (rep a b).mpr (by simpa only [inv_inv] using h a⁻¹ b⁻¹)

theorem quotientInheritsPeriodicByOrder (N : Subgroup G) [N.Normal] (periodic : ∀ g : G, IsOfFinOrder g)
    (q : G ⧸ N) : IsOfFinOrder q := by
  obtain ⟨g, rfl⟩ := _root_.QuotientGroup.mk'_surjective N q
  exact orderOf_pos_iff.mp
    (Nat.pos_of_dvd_of_pos (quotientOrderDividesOriginalByPower N g) (orderOf_pos_iff.mpr (periodic g)))

theorem quotientInheritsExponentByRepresentative (N : Subgroup G) [N.Normal] (m : ℕ)
    (expo : ∀ g : G, g ^ m = 1) (q : G ⧸ N) : q ^ m = 1 := by
  obtain ⟨g, rfl⟩ := _root_.QuotientGroup.mk'_surjective N q
  rw [show _root_.QuotientGroup.mk' N g = (g : G ⧸ N) from rfl, quotientPowerByInduction, expo]
  rfl

-- Count cosets by taking the product of the quotient with a copy of the subgroup.
theorem finiteCardByDisjointCosets (H : Subgroup G) [Finite H] [H.FiniteIndex] :
    Finite G ∧ Nat.card G = H.index * Nat.card H := by
  let e := H.groupEquivQuotientProdSubgroup
  have eq := Nat.card_congr e
  rw [Nat.card_prod] at eq
  exact ⟨Finite.of_equiv _ e.symm, eq⟩

theorem quotientFiniteCardDividesByCosetCount (N : Subgroup G) [N.Normal] [Finite G] :
    Finite (G ⧸ N) ∧ Nat.card (G ⧸ N) = Nat.card G / Nat.card N ∧
      Nat.card (G ⧸ N) ∣ Nat.card G := by
  have count := (finiteCardByDisjointCosets N).2
  change Nat.card G = Nat.card (G ⧸ N) * Nat.card N at count
  rw [count]
  exact ⟨inferInstance, (Nat.mul_div_cancel _ Nat.card_pos).symm, dvd_mul_right _ _⟩

-- grp.cosets.lifting-from-quotient.proof-a-power-lands-in-n
theorem generateByLiftingGeneratorsAndKernel (N : Subgroup G) [N.Normal] (S T : Set G)
    (kernel : closure S = N)
    (quotient : closure (_root_.QuotientGroup.mk' N '' T) = ⊤) :
    closure (S ∪ T) = ⊤ := by
  let f := _root_.QuotientGroup.mk' N
  let L := closure (S ∪ T)
  have inclS : N ≤ L := kernel ▸ closure_mono Set.subset_union_left
  have inclT : closure T ≤ L := closure_mono Set.subset_union_right
  have mapT : (closure T).map f = closure (f '' T) := MonoidHom.map_closure f T
  apply top_unique
  intro g _
  have gmap : f g ∈ (closure T).map f := by rw [mapT, quotient]; exact mem_top _
  obtain ⟨w, hw, same⟩ := mem_map.mp gmap
  have kn : w⁻¹ * g ∈ N := (_root_.QuotientGroup.eq (s := N)).mp same
  have inL := L.mul_mem (inclT hw) (inclS kn)
  simpa only [mul_inv_cancel_left] using inL

theorem periodicByLiftingPowerToKernel (N : Subgroup G) [N.Normal]
    (kernel : ∀ n : N, IsOfFinOrder n) (quotient : ∀ q : G ⧸ N, IsOfFinOrder q) (g : G) :
    IsOfFinOrder g := by
  let k := orderOf (g : G ⧸ N)
  have hk : 0 < k := orderOf_pos_iff.mpr (quotient _)
  have gk : g ^ k ∈ N := (quotientNatPowerOneIff N g k).mp (pow_orderOf_eq_one _)
  let gn : N := ⟨g ^ k, gk⟩
  let m := orderOf gn
  have hm : 0 < m := orderOf_pos_iff.mpr (kernel gn)
  have power : (g ^ k) ^ m = 1 := congrArg Subtype.val (pow_orderOf_eq_one gn)
  apply orderOf_pos_iff.mp
  apply Nat.pos_of_dvd_of_pos _ (Nat.mul_pos hk hm)
  apply orderOf_dvd_of_pow_eq_one
  rwa [pow_mul]

theorem quotientOrderTimesOrderOfPower (N : Subgroup G) [N.Normal] (g : G)
    (finiteCoset : IsOfFinOrder (g : G ⧸ N)) :
    let k := orderOf (g : G ⧸ N)
    g ^ k ∈ N ∧ orderOf g = k * orderOf (g ^ k) := by
  intro k
  have hk : 0 < k := orderOf_pos_iff.mpr finiteCoset
  have div : k ∣ orderOf g := quotientOrderDividesOriginalByPower N g
  refine ⟨(quotientNatPowerOneIff N g k).mp (pow_orderOf_eq_one _), ?_⟩
  rw [orderOf_pow' g hk.ne', Nat.gcd_eq_right div, mul_comm, Nat.div_mul_cancel div]

end

section

open Subgroup

variable {G : Type*} [Group G]

-- grp.cosets.quotient-of-cyclic.proof-coset-of-a-generator-generates
theorem quotientCyclicGenerator (N : Subgroup G) [N.Normal] (g : G) (generates : zpowers g = ⊤) :
    zpowers (g : G ⧸ N) = ⊤ := by
  rw [zpowers_eq_closure] at generates ⊢
  simpa only [Set.image_singleton, _root_.QuotientGroup.mk'_apply] using
    quotientGeneratedByCosetsOfGenerators N {g} generates

private theorem powersInCyclicSubgroupByExponent (g : G) {m : ℕ} (dv : m ∣ orderOf g)
    (k : ℤ) : g ^ k ∈ zpowers (g ^ m) ↔ (m : ℤ) ∣ k := by
  constructor
  · intro hm
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hm
    have equality : g ^ ((m : ℤ) * j) = g ^ k := by
      rw [zpow_mul, zpow_natCast, hj]
    have eq := zpow_eq_zpow_iff_modEq.mp equality
    have castDvd : (m : ℤ) ∣ (orderOf g : ℤ) := by exact_mod_cast dv
    have reduction := eq.of_dvd castDvd
    have multiple : (m : ℤ) * j ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact Int.modEq_zero_iff_dvd.mp (reduction.symm.trans multiple)
  · rintro ⟨j, rfl⟩
    exact mem_zpowers_iff.mpr ⟨j, by rw [zpow_mul, zpow_natCast]⟩

private theorem quotientOrderOfCyclicGeneratorByLeastPower (g : G) {m : ℕ}
    (dv : m ∣ orderOf g) (pos : 0 < m) [Knormal : (zpowers (g ^ m)).Normal] :
    orderOf (g : G ⧸ zpowers (g ^ m)) = m := by
  let K := zpowers (g ^ m)
  have cond (k : ℕ) : g ^ k ∈ K ↔ m ∣ k := by
    change g ^ k ∈ zpowers (g ^ m) ↔ m ∣ k
    rw [← zpow_natCast g k, powersInCyclicSubgroupByExponent g dv]
    exact Int.natCast_dvd_natCast
  apply ((quotientOrderByPowerMembership K g).2 m pos).mpr
  refine ⟨(cond m).mpr dvd_rfl, ?_⟩
  intro j less jpos hj
  exact (not_le_of_gt less) (Nat.le_of_dvd jpos ((cond j).mp hj))

private theorem cyclicQuotientCardFromGenerator (N : Subgroup G) [N.Normal] (g : G)
    (generates : zpowers g = ⊤) :
    Nat.card (G ⧸ N) = orderOf (g : G ⧸ N) := by
  have gen := quotientCyclicGenerator N g generates
  exact (orderOf_eq_card_of_zpowers_eq_top gen).symm

theorem finiteCyclicQuotientByLeastExponent (g : G) [Finite G] (generates : zpowers g = ⊤)
    (d : ℕ) (dvd : d ∣ Nat.card G) :
    let m := Nat.card G / d
    let K := zpowers (g ^ m)
    letI : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
    letI : CommGroup G := IsCyclic.commGroup
    Nat.card K = d ∧ (∀ H : Subgroup G, Nat.card H = d → H = K) ∧
      zpowers (g : G ⧸ K) = ⊤ ∧ orderOf (g : G ⧸ K) = m ∧ Nat.card (G ⧸ K) = m := by
  let m := Nat.card G / d
  let K := zpowers (g ^ m)
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
  let : CommGroup G := IsCyclic.commGroup
  have gorder : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top generates
  have posG : 0 < Nat.card G := Nat.card_pos
  have factor : m * d = Nat.card G := Nat.div_mul_cancel dvd
  have mpos : 0 < m := Nat.pos_of_ne_zero (fun e => posG.ne' (by simp [← factor, e]))
  have mdvd : m ∣ orderOf g := ⟨d, gorder.trans factor.symm⟩
  have kcard : Nat.card K = d := by
    change Nat.card (zpowers (g ^ m)) = d
    rw [Nat.card_zpowers, orderOf_pow' g mpos.ne', Nat.gcd_eq_right mdvd, gorder, ← factor,
       Nat.mul_comm m d, Nat.mul_div_cancel _ mpos]
  have ord := quotientOrderOfCyclicGeneratorByLeastPower g mdvd mpos
  refine ⟨kcard, fun H h => IsCyclic.subgroup_eq_iff_card_eq.mpr (h.trans kcard.symm),
    quotientCyclicGenerator K g generates, ord, ?_⟩
  exact (cyclicQuotientCardFromGenerator K g generates).trans ord

theorem infiniteCyclicQuotientByLeastExponent (g : G) (generates : zpowers g = ⊤)
    (infiniteOrder : orderOf g = 0) {m : ℕ} (mpos : 0 < m) :
    let K := zpowers (g ^ m)
    letI : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
    letI : CommGroup G := IsCyclic.commGroup
    zpowers (g : G ⧸ K) = ⊤ ∧ orderOf (g : G ⧸ K) = m ∧ Nat.card (G ⧸ K) = m := by
  let K := zpowers (g ^ m)
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, generates⟩
  let : CommGroup G := IsCyclic.commGroup
  have dvd : m ∣ orderOf g := infiniteOrder ▸ dvd_zero m
  have ord := quotientOrderOfCyclicGeneratorByLeastPower g dvd mpos
  exact ⟨quotientCyclicGenerator K g generates, ord, (cyclicQuotientCardFromGenerator K g generates).trans ord⟩

-- The integer model identifies the class of a representative with its residue.
theorem integerQuotientResidueRepresentative (n : ℕ) (a : ℤ) :
    Int.quotientZMultiplesNatEquivZMod n (a : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = (a : ZMod n) := by
  rfl

theorem integerQuotientGeneratedByOne (n : ℕ) :
    AddSubgroup.zmultiples ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ)) g
  apply AddSubgroup.mem_zmultiples_iff.mpr
  use a
  change a • ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) =
    (a : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ))
  rw [← QuotientAddGroup.mk_zsmul]
  simp

theorem integerQuotientOrderAndZeroModel (n : ℕ) [NeZero n] :
    addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = n ∧
      Nat.card (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = n := by
  let e := Int.quotientZMultiplesNatEquivZMod n
  have mapone : e ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = 1 := by
    simpa using integerQuotientResidueRepresentative n 1
  have h := addOrderOf_injective e.toAddMonoidHom e.injective ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ))
  rw [show e.toAddMonoidHom ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = 1 from mapone, ZMod.addOrderOf_one] at h
  exact ⟨h.symm, (Nat.card_congr e.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card n))⟩

def integerQuotientByZero :
    ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ) ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (show AddSubgroup.zmultiples (0 : ℤ) = ⊥ by ext x; simp)).trans
    QuotientAddGroup.quotientBot

end

section

open Subgroup

variable {G : Type*} [Group G]

theorem compatibleBlocksInversionRespectsClasses (R : Setoid G)
    (compatible : MultiplicationCompatible R) {a b : G} (related : R.r a b) :
    R.r a⁻¹ b⁻¹ := by
  have left := compatible (R.refl a⁻¹) related
  have both := compatible left (R.refl b⁻¹)
  apply R.symm
  simpa only [inv_mul_cancel, one_mul, mul_inv_cancel_right] using both

theorem finiteGenerationPassesToQuotient (N : Subgroup G) [N.Normal] [IsMulFG G] :
    IsMulFG (G ⧸ N) := by
  obtain ⟨S, finite, gen⟩ := Group.isMulFG_iff_finite.mp (inferInstance : IsMulFG G)
  exact Group.isMulFG_iff_finite.mpr
    ⟨_, finite.image _, quotientGeneratedByCosetsOfGenerators N S gen⟩

theorem finiteGenerationLiftsFromQuotient (N : Subgroup G) [N.Normal] [IsMulFG N]
    [IsMulFG (G ⧸ N)] : IsMulFG G := by
  obtain ⟨S, hs, hS⟩ := Subgroup.isMulFG_iff_finite.mp (inferInstance : IsMulFG N)
  obtain ⟨T, ht, hT⟩ := Group.isMulFG_iff_finite.mp (inferInstance : IsMulFG (G ⧸ N))
  let p := _root_.QuotientGroup.mk' N
  let rep : G ⧸ N → G := Function.surjInv (_root_.QuotientGroup.mk'_surjective N)
  have f : ∀ q, p (rep q) = q := Function.surjInv_eq (_root_.QuotientGroup.mk'_surjective N)
  have image : p '' (rep '' T) = T := by
    rw [Set.image_image]
    exact Set.image_congr (fun q _ => f q) |>.trans (Set.image_id T)
  exact Group.isMulFG_iff_finite.mpr ⟨S ∪ rep '' T, hs.union (ht.image _),
    generateByLiftingGeneratorsAndKernel N S (rep '' T) hS (image.symm ▸ hT)⟩

end

section

open Finset Subgroup
open scoped Pointwise

private abbrev QGQ8 := QuaternionGroup 2
private abbrev QGD4 := DihedralGroup 4
private abbrev QGS3 := Equiv.Perm (Fin 3)
private abbrev QGV4 := Multiplicative (ZMod 2 × ZMod 2)

private def qLeft {G : Type*} [Group G] [DecidableEq G] (N : Finset G) (a : G) :=
  N.image (a * ·)

private def q8z : QGQ8 := QuaternionGroup.a 2
private def q8i : QGQ8 := QuaternionGroup.a 1
private def q8j : QGQ8 := QuaternionGroup.xa 0
private def q8k : QGQ8 := q8i * q8j
private def q8N : Finset QGQ8 := {1, q8z}
private def q8Classes : Fin 4 → Finset QGQ8 :=
  ![q8N, {q8i, q8z * q8i}, {q8j, q8z * q8j}, {q8k, q8z * q8k}]

-- The main table comes from the actual representative products.
theorem quotientGroupQuaternionPair :
    (univ : Finset QGQ8).image (qLeft q8N) = univ.image q8Classes ∧
    qLeft q8N q8i = q8Classes 1 ∧ qLeft q8N q8j = q8Classes 2 ∧ qLeft q8N q8k = q8Classes 3 ∧
    q8i * q8j = q8k ∧ (q8z * q8i) * q8j = q8z * q8k ∧
    q8i * (q8z * q8j) = q8z * q8k ∧ (q8z * q8i) * (q8z * q8j) = q8k ∧
    (∀ a b : Fin 4, ∃ c : Fin 4, q8Classes a * q8Classes b = q8Classes c) ∧
    (∀ a : Fin 4, q8Classes a * q8Classes a = q8N) ∧
    q8i ^ 2 = q8z ∧ q8j ^ 2 = q8z ∧ q8k ^ 2 = q8z ∧ q8i * (q8z * q8i) = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def q8Centre : Subgroup QGQ8 := Subgroup.ofDiv q8N ⟨1, by decide⟩ (by decide)

private theorem q8zCentral (g : QGQ8) : q8z * g = g * q8z :=
  (by decide : ∀ a : QGQ8, q8z * a = a * q8z) g

instance : q8Centre.Normal := by
  constructor
  intro n hn g
  have two : n = 1 ∨ n = q8z := (by decide : ∀ a ∈ q8N, a = 1 ∨ a = q8z) n hn
  rcases two with rfl | rfl
  · simpa only [mul_one, mul_inv_cancel] using q8Centre.one_mem
  · rw [← q8zCentral, mul_assoc, mul_inv_cancel, mul_one]
    exact (by decide : q8z ∈ q8N)

private def qT12 : QGS3 := Equiv.swap 0 1
private def qT13 : QGS3 := Equiv.swap 0 2
private def qT23 : QGS3 := Equiv.swap 1 2
private def qCycle : QGS3 := qT12 * qT23
private def qS3H : Finset QGS3 := {1, qT12}

theorem quotientGroupS3PairAndFalseNeighbour :
    qLeft qS3H qT13 = {qT13, qCycle} ∧ qLeft qS3H qT23 = {qT23, qCycle⁻¹} ∧
    (univ : Finset QGS3).image (qLeft qS3H) = {qS3H, {qT13, qCycle}, {qT23, qCycle⁻¹}} ∧
    qLeft qS3H qT13 = qLeft qS3H qCycle ∧ qT13 ^ 2 = 1 ∧ qCycle ^ 2 = qCycle⁻¹ ∧
    qLeft qS3H (qT13 ^ 2) = qS3H ∧ qLeft qS3H (qCycle ^ 2) = qLeft qS3H qT23 ∧
    qLeft qS3H qT23 ≠ qS3H ∧ qS3H.image (· * qT13) = {qT13, qCycle⁻¹} ∧
    qS3H.image (· * qT13) ≠ qLeft qS3H qT13 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private def qDR : QGD4 := DihedralGroup.r 1
private def qDS : QGD4 := DihedralGroup.sr 0
private def qDC : Finset QGD4 := {1, qDR ^ 2}
private def qDClasses : Fin 4 → Finset QGD4 :=
  ![qDC, {qDR, qDR ^ 3}, {qDS, qDR ^ 2 * qDS}, {qDR * qDS, qDR ^ 3 * qDS}]
private def qDReflection : Finset QGD4 := {1, qDS}

theorem quotientGroupD4CentreTable :
    qDR ^ 2 * qDR = qDR * qDR ^ 2 ∧ qDS * qDR ^ 2 * qDS⁻¹ = qDR ^ 2 ∧
    (univ : Finset QGD4).image (qLeft qDC) = univ.image qDClasses ∧
    qLeft qDC qDR = qDClasses 1 ∧ qLeft qDC qDS = qDClasses 2 ∧
    qLeft qDC (qDR * qDS) = qDClasses 3 ∧
    (∀ a b : Fin 4, ∃ c : Fin 4, qDClasses a * qDClasses b = qDClasses c) ∧
    (∀ a : Fin 4, qDClasses a * qDClasses a = qDC) ∧
    qDR ^ 2 ∈ qDC ∧ qDS ^ 2 = 1 ∧ (qDR * qDS) ^ 2 = 1 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem quotientGroupD4ReflectionCounterexample :
    qDS * qDR = qDR ^ 3 * qDS ∧
    (univ : Finset QGD4).image (qLeft qDReflection) =
      {qDReflection, {qDR, qDR * qDS}, {qDR ^ 2, qDR ^ 2 * qDS}, {qDR ^ 3, qDR ^ 3 * qDS}} ∧
    qLeft qDReflection qDR = {qDR, qDR * qDS} ∧
    qLeft qDReflection (qDR ^ 3) = {qDR ^ 3, qDR ^ 3 * qDS} ∧
    (1 : QGD4) * qDR ∈ qLeft qDReflection qDR ∧
    qDS * qDR ∈ qLeft qDReflection (qDR ^ 3) ∧
    qLeft qDReflection qDR ≠ qLeft qDReflection (qDR ^ 3) ∧
    qDR * qDS * qDR⁻¹ = qDR ^ 2 * qDS ∧ qDR ^ 2 * qDS ∉ qDReflection := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem quotientGroupD4ReflectionPermutations :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    r * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    r ^ 3 * s = Equiv.swap 0 3 * Equiv.swap 1 2 ∧ s * r = r ^ 3 * s := by decide

private def qDCentre : Subgroup QGD4 := Subgroup.ofDiv qDC ⟨1, by decide⟩ (by decide)

instance : qDCentre.Normal := by
  constructor
  intro n hn g
  exact (by decide : ∀ a ∈ qDC, ∀ b : QGD4, b * a * b⁻¹ ∈ qDC) n hn g

private def qV1 : QGV4 := Multiplicative.ofAdd (1, 0)
private def qV2 : QGV4 := Multiplicative.ofAdd (0, 1)

private def q8Label (x : QGQ8) : QGV4 :=
  if x ∈ q8N then 1 else if x ∈ q8Classes 1 then qV1 else
    if x ∈ q8Classes 2 then qV2 else qV1 * qV2

private def qDLabel (x : QGD4) : QGV4 :=
  if x ∈ qDC then 1 else if x ∈ qDClasses 1 then qV1 else
    if x ∈ qDClasses 2 then qV2 else qV1 * qV2

private def q8LabelHom : QGQ8 →* QGV4 where
  toFun := q8Label
  map_one' := by decide
  map_mul' x y := (by decide : ∀ a b, q8Label (a * b) = q8Label a * q8Label b) x y

private def qDLabelHom : QGD4 →* QGV4 where
  toFun := qDLabel
  map_one' := by decide
  map_mul' x y := (by decide : ∀ a b, qDLabel (a * b) = qDLabel a * qDLabel b) x y

noncomputable def quotientGroupQuaternionCentreV4 : (QGQ8 ⧸ q8Centre) ≃* QGV4 := by
  have e : q8Centre = q8LabelHom.ker := Subgroup.ext
    (by decide : ∀ x : QGQ8, x ∈ q8N ↔ q8Label x = 1)
  have onto : Function.Surjective q8LabelHom :=
    (by decide : ∀ y : QGV4, ∃ x : QGQ8, q8Label x = y)
  exact (_root_.QuotientGroup.quotientMulEquivOfEq e).trans
    (_root_.QuotientGroup.quotientKerEquivOfSurjective q8LabelHom onto)

noncomputable def quotientGroupDihedralCentreV4 : (QGD4 ⧸ qDCentre) ≃* QGV4 := by
  have e : qDCentre = qDLabelHom.ker := Subgroup.ext
    (by decide : ∀ x : QGD4, x ∈ qDC ↔ qDLabel x = 1)
  have onto : Function.Surjective qDLabelHom :=
    (by decide : ∀ y : QGV4, ∃ x : QGD4, qDLabel x = y)
  exact (_root_.QuotientGroup.quotientMulEquivOfEq e).trans
    (_root_.QuotientGroup.quotientKerEquivOfSurjective qDLabelHom onto)

theorem quotientGroupDihedralQuaternionCentralPieces :
    Nat.card qDCentre = 2 ∧ Nat.card q8Centre = 2 ∧
    Nat.card (QGD4 ⧸ qDCentre) = 4 ∧ Nat.card (QGQ8 ⧸ q8Centre) = 4 ∧
    (univ.filter fun x : QGD4 => x ≠ 1 ∧ x ^ 2 = 1).card = 5 ∧
    (univ.filter fun x : QGQ8 => x ≠ 1 ∧ x ^ 2 = 1).card = 1 := by
  exact ⟨(Nat.card_eq_finsetCard qDC).trans (by decide),
    (Nat.card_eq_finsetCard q8N).trans (by decide),
    (Nat.card_congr quotientGroupDihedralCentreV4.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide)),
    (Nat.card_congr quotientGroupQuaternionCentreV4.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide)),
    by decide, by decide⟩

-- The two named involutions in the quotient would embed into the one involution of Q₈.
theorem quotientGroupQuaternionQuotientNotASubgroup (H : Subgroup QGQ8) :
    ¬ Nonempty ((QGQ8 ⧸ q8Centre) ≃* H) := by
  rintro ⟨iso⟩
  let f := H.subtype.comp (iso.toMonoidHom.comp quotientGroupQuaternionCentreV4.symm.toMonoidHom)
  have h : Function.Injective f := Subtype.val_injective.comp
    (iso.injective.comp quotientGroupQuaternionCentreV4.symm.injective)
  have classify : ∀ x : QGQ8, x ^ 2 = 1 → x ≠ 1 → x = q8z := by decide
  have only (x : QGV4) (hx : x ^ 2 = 1) (hne : x ≠ 1) : f x = q8z := by
    apply classify
    · rw [← map_pow, hx, map_one]
    · rw [← map_one f]
      exact h.ne hne
  have eq := (only qV1 (by decide) (by decide)).trans (only qV2 (by decide) (by decide)).symm
  exact (by decide : qV1 ≠ qV2) (h eq)

end

section

private abbrev qMult (n : ℤ) := AddSubgroup.zmultiples n
private abbrev qResidue (n a : ℤ) : ℤ ⧸ qMult n := QuotientAddGroup.mk' (qMult n) a

private theorem qResidueEq (n a b : ℤ) : qResidue n a = qResidue n b ↔ n ∣ a - b := by
  exact QuotientAddGroup.eq_iff_sub_mem.trans Int.mem_zmultiples_iff

theorem quotientGroupResidueRepresentatives {n : ℕ} (hn : 0 < n) (a : ℤ) :
    ∃! b : ℤ, (0 ≤ b ∧ b < n) ∧ qResidue n b = qResidue n a := by
  refine ⟨a % n, ⟨⟨Int.emod_nonneg _ (by exact_mod_cast hn.ne'),
    Int.emod_lt_of_pos _ (by exact_mod_cast hn)⟩, (qResidueEq _ _ _).mpr ?_⟩, ?_⟩
  · exact ⟨-(a / n), by linarith [Int.emod_add_mul_ediv a (n : ℤ)]⟩
  · intro b hb
    obtain ⟨range, eq⟩ := hb
    have d := (qResidueEq _ _ _).mp eq
    have modeq : b ≡ a [ZMOD n] := Int.modEq_iff_dvd.mpr (by simpa [dvd_sub_comm] using d)
    exact (Int.emod_eq_of_lt range.1 range.2).symm.trans modeq

theorem quotientGroupResiduesOpening :
    qResidue 6 2 + qResidue 6 5 = qResidue 6 1 ∧
    qResidue 6 8 + qResidue 6 (-1) = qResidue 6 1 ∧
    qResidue 6 14 + qResidue 6 11 = qResidue 6 1 ∧
    Nat.card (ℤ ⧸ qMult 6) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_add]
    exact (qResidueEq _ _ _).mpr (by decide)
  · rw [← map_add]
    exact (qResidueEq _ _ _).mpr (by decide)
  · rw [← map_add]
    exact (qResidueEq _ _ _).mpr (by decide)
  · exact (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 6).toEquiv).trans (Nat.card_zmod 6)

theorem quotientGroupResiduesFiniteCyclic (n : ℕ) [NeZero n] :
    IsAddCyclic (ℤ ⧸ qMult n) ∧ Nat.card (ℤ ⧸ qMult n) = n ∧
      ∀ a : ℤ, a ≠ 0 → ¬ IsOfFinAddOrder a ∧ addOrderOf (qResidue n a) ∣ n := by
  let e := Int.quotientZMultiplesNatEquivZMod n
  refine ⟨e.symm.isAddCyclic.mp inferInstance, (Nat.card_congr e.toEquiv).trans (Nat.card_zmod n), ?_⟩
  intro a ha
  constructor
  · rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨m, hm, eq⟩
    have mne : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact (mul_ne_zero mne ha) (by simpa only [nsmul_eq_mul] using eq)
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [Int.mem_zmultiples_iff, nsmul_eq_mul]
    exact dvd_mul_right _ _

theorem quotientGroupResidueSquaringExamples :
    qResidue 2 3 = qResidue 2 5 ∧ (3 : ℤ) ^ 2 = 9 ∧ (5 : ℤ) ^ 2 = 25 ∧
    (∀ a k : ℤ,
      (a + 2 * k) ^ 2 = a ^ 2 + 2 * (2 * a * k + 2 * k ^ 2) ∧
      (a + 2 * k) ^ 2 - a ^ 2 = 4 * (a * k + k ^ 2)) ∧
    (∀ a a' : ℤ, qResidue 2 a = qResidue 2 a' →
      qResidue 2 (a ^ 2) = qResidue 2 (a' ^ 2) ∧ qResidue 4 (a ^ 2) = qResidue 4 (a' ^ 2)) ∧
    (∀ a : ℤ, qResidue 2 (a ^ 2) = qResidue 2 a) ∧
    qResidue 2 1 = qResidue 2 3 ∧ qResidue 4 1 ≠ qResidue 4 3 := by
  have formula (a k : ℤ) :
      (a + 2 * k) ^ 2 = a ^ 2 + 2 * (2 * a * k + 2 * k ^ 2) ∧
      (a + 2 * k) ^ 2 - a ^ 2 = 4 * (a * k + k ^ 2) := ⟨by ring, by ring⟩
  refine ⟨(qResidueEq _ _ _).mpr (by decide), by decide, by decide, formula, ?_, ?_,
    (qResidueEq _ _ _).mpr (by decide), fun h => (by decide : ¬ (4 : ℤ) ∣ 1 - 3) ((qResidueEq _ _ _).mp h)⟩
  · intro a a' eq
    obtain ⟨k, hk⟩ := (qResidueEq _ _ _).mp eq.symm
    have eq : a' = a + 2 * k := by omega
    rw [eq]
    constructor
    · apply (qResidueEq _ _ _).mpr
      exact ⟨-(2 * a * k + 2 * k ^ 2), by linarith [(formula a k).1]⟩
    · apply (qResidueEq _ _ _).mpr
      exact ⟨-(a * k + k ^ 2), by linarith [(formula a k).2]⟩
  · intro a
    apply (qResidueEq _ _ _).mpr
    rw [show a ^ 2 - a = a * (a - 1) by ring]
    exact even_iff_two_dvd.mp (Int.even_mul_pred_self a)

private abbrev qIntegerLattice (R : Type*) [AddGroup R] [One R] := AddSubgroup.zmultiples (1 : R)
private abbrev qCircle (x : ℝ) : ℝ ⧸ qIntegerLattice ℝ :=
  QuotientAddGroup.mk' (qIntegerLattice ℝ) x
private abbrev qRationalClass (q : ℚ) : ℚ ⧸ qIntegerLattice ℚ :=
  QuotientAddGroup.mk' (qIntegerLattice ℚ) q

private theorem qIntegerLatticeMem {R : Type*} [Ring R] (x : R) :
    x ∈ qIntegerLattice R ↔ ∃ z : ℤ, x = (z : R) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨z, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, h.symm⟩⟩

theorem quotientGroupUniqueFractionalPart (x : ℝ) :
    qCircle (Int.fract x) = qCircle x ∧
      ∃! y : ℝ, (0 ≤ y ∧ y < 1) ∧ qCircle y = qCircle x := by
  have cls (y : ℝ) : qCircle y = qCircle x ↔ Int.fract y = Int.fract x := by
    exact QuotientAddGroup.eq_iff_sub_mem.trans ((qIntegerLatticeMem _).trans Int.fract_eq_fract.symm)
  have f : qCircle (Int.fract x) = qCircle x := (cls _).mpr (Int.fract_fract x)
  exact ⟨f, Int.fract x, ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, f⟩,
    fun y hy => ((Int.fract_eq_self.mpr hy.1).symm.trans ((cls y).mp hy.2))⟩

theorem quotientGroupFractionalPartCarry (x y : ℝ) :
    (Int.fract x + Int.fract y < 1 → Int.fract (x + y) = Int.fract x + Int.fract y) ∧
    (1 ≤ Int.fract x + Int.fract y → Int.fract (x + y) = Int.fract x + Int.fract y - 1) :=
  ⟨Int.fract_add_eq_add_iff.mpr, Int.fract_add_eq_add_sub_one_iff.mpr⟩

theorem quotientGroupRationalDenominatorClears (x : ℚ) : x.den • x = x.num := by
  have den : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  calc
    x.den • x = x * x.den := by rw [nsmul_eq_mul, mul_comm]
    _ = x.num := (eq_div_iff den).mp (Rat.num_div_den x).symm

theorem quotientGroupRationalDenominatorOrder (x : ℚ) :
    addOrderOf (qRationalClass x) = x.den := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (qIntegerLatticeMem _).mpr ⟨x.num, quotientGroupRationalDenominatorClears x⟩
  · let k := addOrderOf (qRationalClass x)
    have h : k • qRationalClass x = 0 := addOrderOf_nsmul_eq_zero _
    rw [← map_nsmul] at h
    obtain ⟨z, hz⟩ :=
      (qIntegerLatticeMem _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
    have product : (k : ℤ) * x.num = z * (x.den : ℤ) := by
      have e : (k : ℚ) * ((x.num : ℚ) / x.den) = z := by
        simpa only [nsmul_eq_mul, Rat.num_div_den] using hz
      have den : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      exact_mod_cast (show (k : ℚ) * (x.num : ℚ) = (z : ℚ) * (x.den : ℚ) by
        rw [← mul_div_assoc] at e
        exact (div_eq_iff den).mp e)
    have dv : x.den ∣ k * x.num.natAbs := by
      refine ⟨z.natAbs, ?_⟩
      have abs := congrArg Int.natAbs product
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at abs
      exact abs.trans (mul_comm _ _)
    exact x.reduced.symm.dvd_of_dvd_mul_right dv

theorem quotientGroupRationalClassExamples :
    addOrderOf (qRationalClass (3 / 8)) = 8 ∧
    (∀ n : ℕ, 0 < n → addOrderOf (qRationalClass (1 / n)) = n) ∧
    (∀ x : ℚ, x ≠ 0 → ¬ IsOfFinAddOrder x) ∧
    ∀ q : ℚ ⧸ qIntegerLattice ℚ, IsOfFinAddOrder q := by
  refine ⟨(quotientGroupRationalDenominatorOrder _).trans ?_, ?_, ?_, ?_⟩
  · have h := Rat.den_div_eq_of_coprime (a := 3) (b := 8) (by decide) (by decide)
    exact Int.ofNat.inj h
  · intro n hn
    rw [quotientGroupRationalDenominatorOrder]
    have h := Rat.den_div_eq_of_coprime (a := 1) (b := n) (by exact_mod_cast hn) (by simp)
    exact Int.ofNat.inj h
  · intro x hx
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, e⟩
    exact (mul_ne_zero (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne') hx)
      (by simpa only [nsmul_eq_mul] using e)
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (qIntegerLattice ℚ) q
    rw [← addOrderOf_pos_iff, quotientGroupRationalDenominatorOrder]
    exact x.den_pos

theorem quotientGroupRealClassFiniteIffRational (x : ℝ) :
    IsOfFinAddOrder (qCircle x) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [← map_nsmul] at h
    obtain ⟨z, hz⟩ :=
      (qIntegerLatticeMem _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨(z : ℚ) / n, ?_⟩
    push_cast
    apply (div_eq_iff n0).mpr
    rw [nsmul_eq_mul, mul_comm] at hz
    exact hz.symm
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine (qIntegerLatticeMem _).mpr ⟨q.num, ?_⟩
    rw [nsmul_eq_mul]
    exact_mod_cast (show (q.den : ℚ) * q = q.num by
      simpa only [nsmul_eq_mul] using quotientGroupRationalDenominatorClears q)

theorem quotientGroupRealClassExamples :
    addOrderOf (qCircle (1 / 2)) = 2 ∧ ¬ IsOfFinAddOrder (qCircle (Real.sqrt 2)) := by
  refine ⟨?_, ?_⟩
  · let x := qCircle (1 / 2)
    have nx : x ≠ 0 := by
      intro h
      obtain ⟨z, hz⟩ := (qIntegerLatticeMem _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
      have : (1 / 2 : ℝ) = (z : ℝ) := hz
      have e : (1 : ℝ) = 2 * (z : ℝ) := by linarith
      have ei : (1 : ℤ) = 2 * z := by exact_mod_cast e
      omega
    have twice : 2 • x = 0 := by
      change 2 • qCircle (1 / 2) = 0
      rw [← map_nsmul]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact (qIntegerLatticeMem _).mpr ⟨1, by norm_num [nsmul_eq_mul]⟩
    exact addOrderOf_eq_prime (p := 2) twice nx
  · rw [quotientGroupRealClassFiniteIffRational]
    exact irrational_sqrt_two

end

section

open Matrix
open scoped Pointwise

section Determinant

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

private abbrev qGL := Matrix.GeneralLinearGroup ι F
private abbrev qSL : Subgroup (qGL (ι := ι) (F := F)) := Matrix.GeneralLinearGroup.det.ker

theorem quotientGroupDeterminantConjugate (A B : qGL (ι := ι) (F := F)) :
    (B * A * B⁻¹).det = A.det := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

theorem quotientGroupDeterminantFibre (A B : qGL (ι := ι) (F := F)) :
    B ∈ A • (↑(qSL (ι := ι) (F := F)) : Set (qGL (ι := ι) (F := F))) ↔ B.det = A.det := by
  rw [mem_leftCoset_iff]
  change Matrix.GeneralLinearGroup.det (A⁻¹ * B) = 1 ↔ _
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact eq_comm

private theorem qDiagonalDetSurjective [Nonempty ι] :
    Function.Surjective (Matrix.GeneralLinearGroup.det : qGL (ι := ι) (F := F) →* Fˣ) := by
  intro c
  obtain ⟨i⟩ := ‹Nonempty ι›
  let A : Matrix ι ι F := Matrix.diagonal (fun j => if j = i then (c : F) else 1)
  have hc : A.det = c := by simp [A, Matrix.det_diagonal]
  have nz : A.det ≠ 0 := by rw [hc]; exact c.ne_zero
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A nz, Units.ext hc⟩

noncomputable def quotientGroupDeterminantIsomorphism [Nonempty ι] :
    (qGL (ι := ι) (F := F) ⧸ qSL) ≃* Fˣ := by
  let f : (qGL (ι := ι) (F := F) ⧸ qSL) →* Fˣ :=
    _root_.QuotientGroup.lift qSL Matrix.GeneralLinearGroup.det (le_refl _)
  have bind (x : qGL (ι := ι) (F := F)) : f (_root_.QuotientGroup.mk' qSL x) = x.det := rfl
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn'
    induction b using Quotient.inductionOn'
    intro eq
    change f (_root_.QuotientGroup.mk' qSL _) = f (_root_.QuotientGroup.mk' qSL _) at eq
    rw [bind, bind] at eq
    apply _root_.QuotientGroup.eq_iff_div_mem.mpr
    change Matrix.GeneralLinearGroup.det (_ / _) = 1
    rw [map_div, eq, div_self']
  · intro c
    obtain ⟨A, hA⟩ := qDiagonalDetSurjective (ι := ι) c
    exact ⟨_, (bind A).trans hA⟩

end Determinant

theorem quotientGroupGL2F3Counts :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 ∧
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸ qSL) = 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
    decide
  · rw [Matrix.card_SL_field, Fin.prod_univ_two, ZMod.card]
    decide
  · rw [Nat.card_congr (quotientGroupDeterminantIsomorphism (ι := Fin 2) (F := ZMod 3)).toEquiv,
      Nat.card_units, Nat.card_zmod]

private abbrev qMInt := Matrix (Fin 2) (Fin 2) ℤ
private abbrev qMBit := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def qReduceMatrix : qMInt →+ qMBit where
  toFun A i j := (A i j : ZMod 2)
  map_zero' := by ext i j; simp
  map_add' A B := by
    ext i j
    exact Int.cast_add (A i j) (B i j)

private def qEvenMatrices : AddSubgroup qMInt := qReduceMatrix.ker

private theorem qEvenMatricesMem (A : qMInt) : A ∈ qEvenMatrices ↔ ∀ i j, Even (A i j) := by
  change qReduceMatrix A = 0 ↔ _
  exact ⟨fun h i j => ZMod.intCast_eq_zero_iff_even.mp (congrFun (congrFun h i) j),
    fun h => Matrix.ext fun i j => ZMod.intCast_eq_zero_iff_even.mpr (h i j)⟩

theorem quotientGroupEvenMatrixCosetEquality (A B : qMInt) :
    QuotientAddGroup.mk' qEvenMatrices A = QuotientAddGroup.mk' qEvenMatrices B ↔
      ∀ i j, A i j % 2 = B i j % 2 := by
  refine QuotientAddGroup.eq_iff_sub_mem.trans ((qEvenMatricesMem _).trans ?_)
  exact ⟨fun h i j => by have eq := h i j; change Even (A i j - B i j) at eq; rw [even_iff_two_dvd] at eq; omega,
    fun h i j => by have eq := h i j; change Even (A i j - B i j); rw [even_iff_two_dvd]; omega⟩

theorem quotientGroupEvenMatrixCanonicalRepresentative (A : qMInt) :
    ∃! B : qMInt, (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      QuotientAddGroup.mk' qEvenMatrices B = QuotientAddGroup.mk' qEvenMatrices A := by
  refine ⟨(fun i j => A i j % 2), ⟨fun i j => by change A i j % 2 = 0 ∨ A i j % 2 = 1; omega, ?_⟩, ?_⟩
  · apply (quotientGroupEvenMatrixCosetEquality _ _).mpr
    intro i j
    apply Int.emod_emod
  · intro B h
    ext i j
    have same := (quotientGroupEvenMatrixCosetEquality _ _).mp h.2 i j
    rcases h.1 i j with z | o
    · simpa [z] using same
    · simpa [o] using same

private theorem qEvenMatricesOnto : Function.Surjective qReduceMatrix := by
  intro B
  refine ⟨(fun i j => ((B i j).val : ℤ)), ?_⟩
  ext i j
  change ((↑(B i j).val : ℤ) : ZMod 2) = B i j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

noncomputable def quotientGroupEvenMatrixIsomorphism :
    (qMInt ⧸ qEvenMatrices) ≃+ qMBit :=
  QuotientAddGroup.quotientKerEquivOfSurjective qReduceMatrix qEvenMatricesOnto

theorem quotientGroupEvenMatrices :
    qEvenMatrices.index = 16 ∧
    (∀ x : qMInt ⧸ qEvenMatrices, x ≠ 0 → addOrderOf x = 2) ∧
    Infinite qMInt ∧ Infinite qEvenMatrices := by
  have two (A : qMInt) : 2 • A ∈ qEvenMatrices := by
    apply (qEvenMatricesMem _).mpr
    intro i j
    exact ⟨A i j, by change 2 • A i j = _; rw [two_nsmul]⟩
  let f : ℤ → qMInt := fun a _ _ => a
  let g : ℤ → qEvenMatrices := fun a => ⟨2 • f a, two (f a)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Nat.card (qMInt ⧸ qEvenMatrices) = 16
    rw [Nat.card_congr quotientGroupEvenMatrixIsomorphism.toEquiv, Matrix.card_matrix,
      Nat.card_zmod, Nat.card_fin]
    decide
  · intro x nx
    obtain ⟨A, rfl⟩ := QuotientAddGroup.mk'_surjective qEvenMatrices x
    apply addOrderOf_eq_prime (p := 2) _ nx
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (two A)
  · apply Infinite.of_injective f
    intro a b eq
    exact congrFun (congrFun eq 0) 0
  · apply Infinite.of_injective g
    intro a b eq
    have eq := congrFun (congrFun (congrArg (fun x : qEvenMatrices => x.val) eq) 0) 0
    change 2 • a = 2 • b at eq
    rw [two_nsmul, two_nsmul] at eq
    omega

end

section

open Finset Subgroup
open scoped Pointwise

private abbrev QGS4 := Equiv.Perm (Fin 4)
private abbrev QGA4 := alternatingGroup (Fin 4)
private abbrev QGPerm3 := Equiv.Perm (Fin 3)
private def qP12 : QGS4 := Equiv.swap 0 1
private def qP13 : QGS4 := Equiv.swap 0 2
private def qP23 : QGS4 := Equiv.swap 1 2
private def qP123 : QGS4 := qP12 * qP23
private def qMatches : Fin 3 → QGS4 :=
  ![qP12 * Equiv.swap 2 3, qP13 * Equiv.swap 1 3, Equiv.swap 0 3 * qP23]
private def qVSet : Finset QGS4 := {1, qMatches 0, qMatches 1, qMatches 2}
private def qVSub : Subgroup QGS4 := Subgroup.ofDiv qVSet ⟨1, by decide⟩ (by decide)

private def qMatchIndex (g : QGS4) : Fin 3 :=
  if g = qMatches 0 then 0 else if g = qMatches 1 then 1 else 2

private def qActMatch (g : QGS4) (i : Fin 3) : Fin 3 :=
  qMatchIndex (g * qMatches i * g⁻¹)

private theorem qMatchRep (g : QGS4) (i : Fin 3) :
    qMatches (qActMatch g i) = g * qMatches i * g⁻¹ :=
  (by decide : ∀ a n, qMatches (qActMatch a n) = a * qMatches n * a⁻¹) g i

private theorem qMatchesInjective : Function.Injective qMatches := by
  intro i j
  exact (by decide : ∀ a b, qMatches a = qMatches b → a = b) i j

private theorem qActMatchOne (i : Fin 3) : qActMatch 1 i = i := by
  apply qMatchesInjective
  simp [qMatchRep]

private theorem qActMatchMul (g h : QGS4) (i : Fin 3) :
    qActMatch (g * h) i = qActMatch g (qActMatch h i) := by
  apply qMatchesInjective
  rw [qMatchRep, qMatchRep, qMatchRep, mul_inv_rev]
  group

private def qMatchPerm (g : QGS4) : QGPerm3 where
  toFun := qActMatch g
  invFun := qActMatch g⁻¹
  left_inv i := by rw [← qActMatchMul, inv_mul_cancel, qActMatchOne]
  right_inv i := by rw [← qActMatchMul, mul_inv_cancel, qActMatchOne]

private def qMatchHom : QGS4 →* QGPerm3 where
  toFun := qMatchPerm
  map_one' := Equiv.ext qActMatchOne
  map_mul' g h := Equiv.ext (qActMatchMul g h)

-- Conjugation permutes the three nonidentity elements in the displayed V₄.
instance : qVSub.Normal := by
  constructor
  intro x hx g
  have cases : x = 1 ∨ ∃ i : Fin 3, x = qMatches i :=
    (by decide : ∀ a ∈ qVSet, a = 1 ∨ ∃ i : Fin 3, a = qMatches i) x hx
  rcases cases with rfl | ⟨i, rfl⟩
  · simpa only [mul_one, mul_inv_cancel] using qVSub.one_mem
  · rw [← qMatchRep]
    exact (by decide : ∀ a : Fin 3, qMatches a ∈ qVSet) _

private abbrev qVInsideA4 := qVSub.subgroupOf QGA4

instance : qVInsideA4.Normal := Subgroup.normal_comap _

theorem quotientGroupKleinEvenCosets :
    qVSub ≤ QGA4 ∧
    ((univ : Finset QGS4).filter (fun x => x.sign = 1)).image (fun x => qVSet.image (x * ·)) =
      {qVSet, qVSet.image (qP123 * ·), qVSet.image (qP123⁻¹ * ·)} ∧
    Nat.card (QGA4 ⧸ qVInsideA4) = 3 ∧ IsCyclic (QGA4 ⧸ qVInsideA4) := by
  have le : qVSub ≤ QGA4 := by
    intro x hx
    exact (by decide : ∀ a ∈ qVSet, a.sign = 1) x hx
  have card : Nat.card qVSub = 4 := (Nat.card_eq_finsetCard qVSet).trans (by decide)
  have total : Nat.card QGS4 = 24 := Nat.card_eq_fintype_card.trans (by decide)
  have ind : qVSub.index = 6 := by rw [qVSub.index_eq_card_div, card, total]
  have tower := qVSub.relIndex_mul_index le
  rw [alternatingGroup.index_eq_two, ind] at tower
  have three : Nat.card (QGA4 ⧸ qVInsideA4) = 3 := by
    change qVSub.relIndex QGA4 = 3
    omega
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨le, by decide, three, isCyclic_of_prime_card three⟩

theorem quotientGroupS4KleinNoncommutingCosets :
    qP12 * qP123 = qP23 ∧ qP123 * qP12 = qP13 ∧
    qP13⁻¹ * qP23 = qP123⁻¹ ∧ qP123⁻¹ ∉ qVSet ∧
    Nat.card (QGS4 ⧸ qVSub) = 6 ∧
    ¬ IsMulCommutative (QGS4 ⧸ qVSub) := by
  have card : Nat.card qVSub = 4 := (Nat.card_eq_finsetCard qVSet).trans (by decide)
  have total : Nat.card QGS4 = 24 := Nat.card_eq_fintype_card.trans (by decide)
  have ind : qVSub.index = 6 := by rw [qVSub.index_eq_card_div, card, total]
  refine ⟨by decide, by decide, by decide, by decide, ind, ?_⟩
  intro h
  have commute := h.is_comm.comm (_root_.QuotientGroup.mk' qVSub qP12)
    (_root_.QuotientGroup.mk' qVSub qP123)
  rw [← map_mul, ← map_mul, (by decide : qP12 * qP123 = qP23),
    (by decide : qP123 * qP12 = qP13)] at commute
  have inc : qP13⁻¹ * qP23 ∈ qVSub := _root_.QuotientGroup.eq.mp commute.symm
  exact (by decide : qP13⁻¹ * qP23 ∉ qVSet) inc

noncomputable def quotientGroupS4KleinIsomorphism : (QGS4 ⧸ qVSub) ≃* QGPerm3 := by
  have kernel : qVSub = qMatchHom.ker := Subgroup.ext
    (by decide : ∀ g : QGS4, g ∈ qVSet ↔ qMatchPerm g = 1)
  have onto : Function.Surjective qMatchHom :=
    (by decide : ∀ p : QGPerm3, ∃ g : QGS4, qMatchPerm g = p)
  exact (_root_.QuotientGroup.quotientMulEquivOfEq kernel).trans
    (_root_.QuotientGroup.quotientKerEquivOfSurjective qMatchHom onto)

end

section

open Subgroup

theorem quotientGroupBelowSixAbelian {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 6) : IsMulCommutative G := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
      Nat.card G = 4 ∨ Nat.card G = 5 := by omega
  rcases cases with h | h | h | h | h
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact (isCyclic_of_prime_card h).isMulCommutative
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact (isCyclic_of_prime_card h).isMulCommutative
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (isCyclic_of_prime_card h).isMulCommutative

private theorem qProperSmallFactorPrime (n i : ℕ) (nmin : 2 ≤ n) (imin : 2 ≤ i)
    (bound : n * i < 8) : i.Prime := by
  have mul := Nat.mul_le_mul_right i nmin
  have cases : i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl <;> decide

private noncomputable def qTrivialIso {G K : Type*} [Group G] [Group K] [Subsingleton G]
    [Subsingleton K] : G ≃* K :=
  MulEquiv.ofBijective (1 : G →* K) ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

theorem quotientGroupEverySmallQuotientEmbeds {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 8) (N : Subgroup G) [N.Normal] :
    ∃ H : Subgroup G, Nonempty ((G ⧸ N) ≃* H) := by
  by_cases i : N.index = 1
  · have : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.mp i).1
    exact ⟨⊥, ⟨qTrivialIso⟩⟩
  by_cases n : Nat.card N = 1
  · have bot : N = ⊥ := Subgroup.card_eq_one.mp n
    exact ⟨⊤, ⟨(_root_.QuotientGroup.quotientMulEquivOfEq bot).trans
      (_root_.QuotientGroup.quotientBot.trans Subgroup.topEquiv.symm)⟩⟩
  have ixpos : 0 < N.index := Nat.card_pos (α := G ⧸ N)
  have sizepos : 0 < Nat.card N := Nat.card_pos
  have prime := qProperSmallFactorPrime (Nat.card N) N.index (by omega) (by omega)
    (N.card_mul_index.symm ▸ small)
  let : Fact N.index.Prime := ⟨prime⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' N.index N.index_dvd_card
  have card : Nat.card (zpowers a) = N.index := by rw [Nat.card_zpowers, ha]
  exact ⟨zpowers a, ⟨mulEquivOfPrimeCardEq (p := N.index) rfl card⟩⟩

theorem quotientGroupIsomorphicSmallNormalsYieldIsomorphicQuotients
    {G : Type*} [Group G] [Finite G] (small : Nat.card G < 8)
    (N M : Subgroup G) [N.Normal] [M.Normal] (e : N ≃* M) :
    Nonempty ((G ⧸ N) ≃* (G ⧸ M)) := by
  have same := Nat.card_congr e.toEquiv
  have ncard := N.card_mul_index
  have mcard := M.card_mul_index
  have ix : M.index = N.index := Nat.eq_of_mul_eq_mul_left Nat.card_pos (by rw [← same] at mcard; exact mcard.trans ncard.symm)
  by_cases i : N.index = 1
  · have : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.mp i).1
    have : Subsingleton (G ⧸ M) := (Nat.card_eq_one_iff_unique.mp (ix.trans i)).1
    exact ⟨qTrivialIso⟩
  by_cases n : Nat.card N = 1
  · have botN : N = ⊥ := Subgroup.card_eq_one.mp n
    have botM : M = ⊥ := Subgroup.card_eq_one.mp (same.symm.trans n)
    exact ⟨_root_.QuotientGroup.quotientMulEquivOfEq (botN.trans botM.symm)⟩
  have ixpos : 0 < N.index := Nat.card_pos (α := G ⧸ N)
  have sizepos : 0 < Nat.card N := Nat.card_pos
  have prime := qProperSmallFactorPrime (Nat.card N) N.index (by omega) (by omega)
    (ncard.symm ▸ small)
  let : Fact N.index.Prime := ⟨prime⟩
  exact ⟨mulEquivOfPrimeCardEq (p := N.index) rfl ix⟩

end

section

open Finset Subgroup

private abbrev QGC (n : ℕ) := Multiplicative (ZMod n)
private abbrev QGC4x2 := QGC 4 × QGC 2
private abbrev QGTwoBits := QGC 2 × QGC 2

private def qPairNSet : Finset QGC4x2 := {1, (Multiplicative.ofAdd 2, 1)}
private def qPairMSet : Finset QGC4x2 := {1, (1, Multiplicative.ofAdd 1)}
private def qPairN : Subgroup QGC4x2 := Subgroup.ofDiv qPairNSet ⟨1, by decide⟩ (by decide)
private def qPairM : Subgroup QGC4x2 := Subgroup.ofDiv qPairMSet ⟨1, by decide⟩ (by decide)
private def qPairGen : QGC4x2 := (Multiplicative.ofAdd 1, 1)

private theorem qCardIndex {G : Type*} [Group G] [Finite G] (N : Subgroup G) (a b : ℕ)
    (hN : Nat.card N = a) (hG : Nat.card G = b) : N.index = b / a := by
  rw [N.index_eq_card_div, hN, hG]

theorem quotientGroupIsomorphicNormalsDifferentQuotients :
    Nonempty (qPairN ≃* qPairM) ∧
    Nat.card (QGC4x2 ⧸ qPairN) = 4 ∧ Nat.card (QGC4x2 ⧸ qPairM) = 4 ∧
    (∀ x : QGC4x2 ⧸ qPairN, x ^ 2 = 1) ∧
    orderOf (_root_.QuotientGroup.mk' qPairM qPairGen) = 4 ∧
    ¬ Nonempty ((QGC4x2 ⧸ qPairN) ≃* (QGC4x2 ⧸ qPairM)) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ncard : Nat.card qPairN = 2 := (Nat.card_eq_finsetCard qPairNSet).trans (by decide)
  have mcard : Nat.card qPairM = 2 := (Nat.card_eq_finsetCard qPairMSet).trans (by decide)
  have gcard : Nat.card QGC4x2 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have sq : ∀ x : QGC4x2 ⧸ qPairN, x ^ 2 = 1 := by
    intro x
    obtain ⟨g, rfl⟩ := _root_.QuotientGroup.mk'_surjective qPairN x
    rw [← map_pow]
    exact (_root_.QuotientGroup.eq_one_iff _).mpr ((by decide : ∀ a : QGC4x2, a ^ 2 ∈ qPairNSet) g)
  set x := _root_.QuotientGroup.mk' qPairM qPairGen
  have order : orderOf x = 4 := by
    refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨?_, ?_⟩
    · change (_root_.QuotientGroup.mk' qPairM qPairGen) ^ 4 = 1
      rw [← map_pow]
      exact (_root_.QuotientGroup.eq_one_iff _).mpr (by decide : qPairGen ^ 4 ∈ qPairMSet)
    · intro k hk hk'
      have cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      have fail : ∀ k ∈ ({1, 2, 3} : Finset ℕ), qPairGen ^ k ∉ qPairMSet := by
        intro j hj
        have h : j = 1 ∨ j = 2 ∨ j = 3 := by simpa using hj
        rcases h with rfl | rfl | rfl <;> decide
      have km : k ∈ ({1, 2, 3} : Finset ℕ) := by simpa using cases
      intro hx
      change (_root_.QuotientGroup.mk' qPairM qPairGen) ^ k = 1 at hx
      rw [← map_pow] at hx
      exact fail k km ((_root_.QuotientGroup.eq_one_iff _).mp hx)
  refine ⟨⟨mulEquivOfPrimeCardEq ncard mcard⟩, qCardIndex qPairN 2 8 ncard gcard,
    qCardIndex qPairM 2 8 mcard gcard, sq, order, ?_⟩
  rintro ⟨e⟩
  have hx : x ^ 2 = 1 := by
    rw [← e.apply_symm_apply x, ← map_pow, sq, map_one]
  have div := orderOf_dvd_iff_pow_eq_one.mpr hx
  rw [order] at div
  omega

theorem quotientGroupPairSquareObstructsAutomorphism (e : QGC4x2 ≃* QGC4x2) :
    e (Multiplicative.ofAdd 2, 1) ≠ (1, Multiplicative.ofAdd 1) := by
  intro h
  have sq : qPairGen ^ 2 = (Multiplicative.ofAdd 2, 1) := by decide
  have eSq : e qPairGen ^ 2 = (1, Multiplicative.ofAdd 1) := by rw [← map_pow, sq, h]
  exact (by decide : ∀ g : QGC4x2, g ^ 2 ≠ (1, Multiplicative.ofAdd 1)) _ eSq

private def qC4SubSet : Finset (QGC 4) := {1, Multiplicative.ofAdd 2}
private def qC4Sub : Subgroup (QGC 4) := Subgroup.ofDiv qC4SubSet ⟨1, by decide⟩ (by decide)
private def qBitsSubSet : Finset QGTwoBits := {1, (1, Multiplicative.ofAdd 1)}
private def qBitsSub : Subgroup QGTwoBits := Subgroup.ofDiv qBitsSubSet ⟨1, by decide⟩ (by decide)

theorem quotientGroupC4AndKleinSamePieces :
    Nonempty (qC4Sub ≃* qBitsSub) ∧
    Nonempty ((QGC 4 ⧸ qC4Sub) ≃* (QGTwoBits ⧸ qBitsSub)) ∧
    ¬ Nonempty (QGC 4 ≃* QGTwoBits) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have c4 : Nat.card qC4Sub = 2 := (Nat.card_eq_finsetCard qC4SubSet).trans (by decide)
  have cv : Nat.card qBitsSub = 2 := (Nat.card_eq_finsetCard qBitsSubSet).trans (by decide)
  have i4 : qC4Sub.index = 2 := qCardIndex qC4Sub 2 4 c4 (Nat.card_eq_fintype_card.trans (by decide))
  have iv : qBitsSub.index = 2 := qCardIndex qBitsSub 2 4 cv (Nat.card_eq_fintype_card.trans (by decide))
  refine ⟨⟨mulEquivOfPrimeCardEq c4 cv⟩, ⟨mulEquivOfPrimeCardEq i4 iv⟩, ?_⟩
  rintro ⟨e⟩
  have sq : ∀ x : QGTwoBits, x ^ 2 = 1 := by decide
  have h := e.injective ((map_pow e (Multiplicative.ofAdd 1) 2).trans
    ((sq _).trans (map_one e).symm))
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1) h

theorem quotientGroupC4OnlySubgroupOfOrderTwo (H : Subgroup (QGC 4)) (size : Nat.card H = 2) :
    H = qC4Sub := by
  have inc : H ≤ qC4Sub := by
    intro x hx
    have d := H.orderOf_dvd_natCard hx
    rw [size, orderOf_dvd_iff_pow_eq_one] at d
    exact (by decide : ∀ a : QGC 4, a ^ 2 = 1 → a ∈ qC4SubSet) x d
  apply Subgroup.eq_of_le_of_card_ge inc
  rw [size]
  exact ((Nat.card_eq_finsetCard qC4SubSet).trans (by decide : qC4SubSet.card = 2)).le

theorem quotientGroupC4NoComplementYetEmbedded :
    Nonempty ((QGC 4 ⧸ qC4Sub) ≃* qC4Sub) ∧
    ¬ ∃ H : Subgroup (QGC 4),
      Function.Bijective ((_root_.QuotientGroup.mk' qC4Sub).comp H.subtype) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have c4 : Nat.card qC4Sub = 2 := (Nat.card_eq_finsetCard qC4SubSet).trans (by decide)
  have i4 : qC4Sub.index = 2 := qCardIndex qC4Sub 2 4 c4 (Nat.card_eq_fintype_card.trans (by decide))
  refine ⟨⟨mulEquivOfPrimeCardEq i4 c4⟩, ?_⟩
  rintro ⟨H, iso⟩
  have size := (Nat.card_congr (Equiv.ofBijective _ iso)).trans i4
  obtain rfl := quotientGroupC4OnlySubgroupOfOrderTwo H size
  let t : qC4Sub := ⟨Multiplicative.ofAdd 2, (by decide : Multiplicative.ofAdd 2 ∈ qC4SubSet)⟩
  have nt : t ≠ 1 := fun e => (by decide : (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1)
    (congrArg (fun u : qC4Sub => u.val) e)
  have im : ((_root_.QuotientGroup.mk' qC4Sub).comp qC4Sub.subtype) t = 1 :=
    (_root_.QuotientGroup.eq_one_iff _).mpr t.property
  exact nt (iso.1 (im.trans (map_one _).symm))

private abbrev QGS3Ext := Equiv.Perm (Fin 3)
private def qS3a : QGS3Ext := Equiv.swap 0 1
private def qS3b : QGS3Ext := Equiv.swap 1 2
private abbrev qS3A := alternatingGroup (Fin 3)
private def qC6SubSet : Finset (QGC 6) := {1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4}
private def qC6Sub : Subgroup (QGC 6) := Subgroup.ofDiv qC6SubSet ⟨1, by decide⟩ (by decide)

theorem quotientGroupS3AbelianByAbelian :
    ((univ : Finset QGS3Ext).filter (fun x => x.sign = 1)) =
      {1, qS3a * qS3b, (qS3a * qS3b)⁻¹} ∧
    Nat.card qS3A = 3 ∧ Nat.card (QGS3Ext ⧸ qS3A) = 2 ∧
    IsCyclic qS3A ∧
    IsMulCommutative (QGS3Ext ⧸ qS3A) ∧ ¬ IsMulCommutative QGS3Ext := by
  have ca : Nat.card qS3A = 3 := by rw [qS3A, nat_card_alternatingGroup, Nat.card_fin]; decide
  have i : qS3A.index = 2 := alternatingGroup.index_eq_two
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨by decide, ca, i, isCyclic_of_prime_card ca, (isCyclic_of_prime_card i).isMulCommutative, ?_⟩
  exact fun h => (by decide : qS3a * qS3b ≠ qS3b * qS3a) (h.is_comm.comm qS3a qS3b)

theorem quotientGroupC6AndS3SamePieces :
    Nonempty (qC6Sub ≃* qS3A) ∧
    Nonempty ((QGC 6 ⧸ qC6Sub) ≃* (QGS3Ext ⧸ qS3A)) ∧
    ¬ Nonempty (QGC 6 ≃* QGS3Ext) := by
  have c6 : Nat.card qC6Sub = 3 := (Nat.card_eq_finsetCard qC6SubSet).trans (by decide)
  have i6 : qC6Sub.index = 2 := qCardIndex qC6Sub 3 6 c6 (Nat.card_eq_fintype_card.trans (by decide))
  have facts := quotientGroupS3AbelianByAbelian
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨⟨mulEquivOfPrimeCardEq c6 facts.2.1⟩, ⟨mulEquivOfPrimeCardEq i6 facts.2.2.1⟩, ?_⟩
  rintro ⟨e⟩
  apply facts.2.2.2.2.2
  exact ⟨⟨fun x y => e.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

private abbrev qIntN (n : ℤ) := AddSubgroup.zmultiples n
private abbrev qIntClass (n x : ℤ) : ℤ ⧸ qIntN n := QuotientAddGroup.mk' (qIntN n) x

theorem quotientGroupIntegerModTwoNotASubgroup (H : AddSubgroup ℤ) :
    ¬ Nonempty ((ℤ ⧸ qIntN 2) ≃+ H) := by
  rintro ⟨e⟩
  have tt : 2 • qIntClass 2 1 = 0 := by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (Int.mem_zmultiples_iff.mpr (by decide))
  have nt : qIntClass 2 1 ≠ 0 := fun h =>
    (by decide : ¬ (2 : ℤ) ∣ 1) (Int.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h))
  have g : (e (qIntClass 2 1) : ℤ) = 0 := by
    have e' := congrArg (fun z => (e z : ℤ)) tt
    change (H.subtype.comp e.toAddMonoidHom) (2 • qIntClass 2 1) =
      (H.subtype.comp e.toAddMonoidHom) 0 at e'
    rw [map_nsmul, map_zero, two_nsmul] at e'
    change (e (qIntClass 2 1) : ℤ) + (e (qIntClass 2 1) : ℤ) = 0 at e'
    omega
  exact nt (e.injective ((Subtype.ext g).trans (map_zero e).symm))

theorem quotientGroupIntegerModTwoAndThreeDifferent :
    ¬ Nonempty ((ℤ ⧸ qIntN 2) ≃+ (ℤ ⧸ qIntN 3)) := by
  rintro ⟨e⟩
  have card := Nat.card_congr e.toEquiv
  have a : Nat.card (ℤ ⧸ qIntN 2) = 2 :=
    (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 2).toEquiv).trans (Nat.card_zmod 2)
  have b : Nat.card (ℤ ⧸ qIntN 3) = 3 :=
    (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 3).toEquiv).trans (Nat.card_zmod 3)
  omega

theorem quotientGroupMultiplicativeIntegerPartition :
    ((0 : ℤ) = -1 ∨ (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) ∧
    ((1 : ℤ) = -1 ∨ (1 : ℤ) = 0 ∨ (1 : ℤ) = 1) ∧
    (2 : ℤ) ≥ 2 ∧ (0 : ℤ) * 2 = 0 ∧ (1 : ℤ) * 2 = 2 ∧
    ((0 : ℤ) * 2 = -1 ∨ (0 : ℤ) * 2 = 0 ∨ (0 : ℤ) * 2 = 1) ∧ (1 : ℤ) * 2 ≥ 2 := by decide

private def qNatBlocks (x y : ℕ) : Prop := x = 0 ↔ y = 0

theorem quotientGroupCompatibleNaturalMonoid :
    Equivalence qNatBlocks ∧
    (∀ a a' b b', qNatBlocks a a' → qNatBlocks b b' → qNatBlocks (a + b) (a' + b')) ∧
    qNatBlocks 1 2 ∧ (∀ a : ℕ, {x : ℕ | ∃ b, qNatBlocks b 0 ∧ x = a + b} = {a}) := by
  refine ⟨⟨fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩, ?_, (by change 1 = 0 ↔ 2 = 0; decide), ?_⟩
  · intro a a' b b' ha hb
    change (a = 0 ↔ a' = 0) at ha
    change (b = 0 ↔ b' = 0) at hb
    change a + b = 0 ↔ a' + b' = 0
    simp only [Nat.add_eq_zero_iff]
    exact and_congr ha hb
  · intro a
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, qNatBlocks, iff_true]
    constructor
    · rintro ⟨b, rfl, h⟩
      simpa using h
    · rintro rfl
      exact ⟨0, rfl, (add_zero _).symm⟩

end

section

section AdditiveQuotientExercises

open scoped Pointwise

private theorem exerciseAddOrderFromReturns {A : Type*} [AddGroup A] (H : AddSubgroup A)
    [H.Normal] (x : A) (d : ℕ) (returns : ∀ n : ℕ, n • x ∈ H ↔ d ∣ n) :
    addOrderOf (QuotientAddGroup.mk' H x) = d := by
  let f := QuotientAddGroup.mk' H
  have test (n : ℕ) : n • f x = 0 ↔ n • x ∈ H := by
    rw [← map_nsmul]
    exact QuotientAddGroup.eq_zero_iff (n • x)
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((test d).mpr ((returns d).mpr (dvd_refl d)))
  · exact (returns _).mp ((test _).mp (addOrderOf_nsmul_eq_zero (f x)))

private abbrev Exercise01A := ZMod 12

private def exercise01List : Finset Exercise01A := {0, 4, 8}

private def exercise01Subgroup : AddSubgroup Exercise01A where
  carrier := exercise01List
  zero_mem' := by decide
  add_mem' := (by decide : ∀ x y : Exercise01A, x ∈ exercise01List → y ∈ exercise01List →
    x + y ∈ exercise01List) _ _
  neg_mem' := (by decide : ∀ x : Exercise01A, x ∈ exercise01List → -x ∈ exercise01List) _

private theorem exercise01GeneratedByFour :
    exercise01Subgroup = AddSubgroup.zmultiples (4 : Exercise01A) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := (show ∀ x ∈ exercise01List, ∃ i : Fin 3, i.val • (4 : Exercise01A) = x
      by decide) x hx
    exact ⟨i.val, by simpa only [natCast_zsmul] using hi⟩
  · exact AddSubgroup.zmultiples_le.mpr (by decide : (4 : Exercise01A) ∈ exercise01List)

private abbrev Exercise01Q := Exercise01A ⧸ exercise01Subgroup

private abbrev exercise01Image (x : Exercise01A) : Exercise01Q :=
  QuotientAddGroup.mk' exercise01Subgroup x

private def exercise01Cosets : Fin 4 → Finset Exercise01A :=
  ![{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}]

private def exercise01Table : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2]]

-- x.grp.cosets.quotient-group.01, the four listed cosets and every table entry.
theorem exercise01ZModTwelveAdditionTable :
    (∀ i : Fin 4, exercise01List.image (fun h => (i.val : Exercise01A) + h) = exercise01Cosets i) ∧
    (Finset.univ.image (fun x : Exercise01A => exercise01List.image (fun h => x + h))) =
      Finset.univ.image exercise01Cosets ∧
    (∀ i j : Fin 4, exercise01Image (i.val : Exercise01A) + exercise01Image (j.val : Exercise01A) =
      exercise01Image ((exercise01Table i j).val : Exercise01A)) := by
  refine ⟨by decide, by decide, fun i j => ?_⟩
  rw [← map_add]
  apply QuotientAddGroup.eq.mpr
  exact (show ∀ i j : Fin 4, -((i.val : Exercise01A) + (j.val : Exercise01A)) +
      ((exercise01Table i j).val : Exercise01A) ∈ exercise01List by decide) i j

theorem exercise01ZModTwelveOrdersAndGenerator :
    addOrderOf (exercise01Image 2) = 2 ∧ addOrderOf (exercise01Image 3) = 4 ∧
    exercise01Image 5 = exercise01Image 1 ∧ addOrderOf (exercise01Image 5) = 4 ∧
    Nat.card Exercise01Q = 4 ∧ IsAddCyclic Exercise01Q := by
  have membership (x n : ℕ) :
      n • exercise01Image (x : Exercise01A) = 0 ↔ n • (x : Exercise01A) ∈ exercise01List := by
    rw [← map_nsmul]
    exact QuotientAddGroup.eq_zero_iff _
  have checkTwo : addOrderOf (exercise01Image 2) = 2 := by
    apply (addOrderOf_eq_iff (by decide : 0 < 2)).mpr
    refine ⟨(membership 2 2).mpr (by decide), fun n hn hp => ?_⟩
    have e : n = 1 := by omega
    subst n
    exact fun h => (by decide : (1 : ℕ) • (2 : Exercise01A) ∉ exercise01List) ((membership 2 1).mp h)
  have checkFour (x : ℕ) (h4 : (4 : ℕ) • (x : Exercise01A) ∈ exercise01List)
      (no : ∀ i : Fin 3, (i.val + 1) • (x : Exercise01A) ∉ exercise01List) :
      addOrderOf (exercise01Image (x : Exercise01A)) = 4 := by
    apply (addOrderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨(membership x 4).mpr h4, fun n hn hp hc => ?_⟩
    let i : Fin 3 := ⟨n - 1, by omega⟩
    have eq : i.val + 1 = n := by dsimp [i]; omega
    exact no i (eq.symm ▸ (membership x n).mp hc)
  have fiveOne : exercise01Image 5 = exercise01Image 1 := by
    apply QuotientAddGroup.eq.mpr
    exact (by decide : -(5 : Exercise01A) + 1 ∈ exercise01List)
  have oneOrder : addOrderOf (exercise01Image 1) = 4 := checkFour 1 (by decide) (by decide)
  have threeOrder : addOrderOf (exercise01Image 3) = 4 := checkFour 3 (by decide) (by decide)
  have count := exercise01Subgroup.index_mul_card
  have hSize : Nat.card exercise01Subgroup = 3 := by
    change Nat.card ↥exercise01List = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  rw [hSize, Nat.card_zmod] at count
  have size : Nat.card Exercise01Q = 4 := by
    change exercise01Subgroup.index = 4
    omega
  exact ⟨checkTwo, threeOrder, fiveOne, fiveOne.symm ▸ oneOrder, size,
    isAddCyclic_of_addOrderOf_eq_card _ (oneOrder.trans size.symm)⟩

private abbrev Exercise02K := AddSubgroup.zmultiples ((2, 2) : ℤ × ℤ)

private theorem exercise02DiagonalEven (x : ℤ × ℤ) :
    x ∈ Exercise02K ↔ ∃ z : ℤ, x = (2 * z, 2 * z) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, eq⟩
    refine ⟨z, eq.symm.trans ?_⟩
    change (z * 2, z * 2) = (2 * z, 2 * z)
    simp only [mul_comm z]
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change (z * 2, z * 2) = (2 * z, 2 * z)
    simp only [mul_comm z]

-- x.grp.cosets.quotient-group.02(a), exact divisibility and equality of coordinates.
theorem exercise02IntegerPairOrders :
    addOrderOf (QuotientAddGroup.mk' Exercise02K (1, 1)) = 2 ∧
    addOrderOf (QuotientAddGroup.mk' Exercise02K (3, 3)) = 2 ∧
    addOrderOf (QuotientAddGroup.mk' Exercise02K (2, 0)) = 0 ∧
    addOrderOf (QuotientAddGroup.mk' Exercise02K (3, 1)) = 0 := by
  refine ⟨exerciseAddOrderFromReturns Exercise02K (1, 1) 2 ?_,
    exerciseAddOrderFromReturns Exercise02K (3, 3) 2 ?_,
    exerciseAddOrderFromReturns Exercise02K (2, 0) 0 ?_,
    exerciseAddOrderFromReturns Exercise02K (3, 1) 0 ?_⟩
  · intro n
    rw [exercise02DiagonalEven]
    constructor
    · rintro ⟨z, eq⟩
      have h : (n : ℤ) * 1 = 2 * z := congrArg Prod.fst eq
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨k, by ext <;> change ((2 * k : ℕ) : ℤ) * 1 = 2 * (k : ℤ) <;> push_cast <;> ring⟩
  · intro n
    rw [exercise02DiagonalEven]
    constructor
    · rintro ⟨z, eq⟩
      have h : (n : ℤ) * 3 = 2 * z := congrArg Prod.fst eq
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨3 * (k : ℤ), by ext <;> change ((2 * k : ℕ) : ℤ) * 3 = 2 * (3 * (k : ℤ))
        <;> push_cast <;> ring⟩
  · intro n
    rw [exercise02DiagonalEven, zero_dvd_iff]
    constructor
    · rintro ⟨z, eq⟩
      have a : (n : ℤ) * 2 = 2 * z := congrArg Prod.fst eq
      have b : (n : ℤ) * 0 = 2 * z := congrArg Prod.snd eq
      omega
    · rintro rfl
      exact ⟨0, by simp; rfl⟩
  · intro n
    rw [exercise02DiagonalEven, zero_dvd_iff]
    constructor
    · rintro ⟨z, eq⟩
      have a : (n : ℤ) * 3 = 2 * z := congrArg Prod.fst eq
      have b : (n : ℤ) * 1 = 2 * z := congrArg Prod.snd eq
      omega
    · rintro rfl
      exact ⟨0, by simp; rfl⟩

private abbrev Exercise02RatZ := AddSubgroup.zmultiples (1 : ℚ)

private theorem exercise02RationalReturns (a b : ℕ) (positive : 0 < b) (coprime : b.Coprime a)
    (n : ℕ) : n • ((a : ℚ) / b) ∈ Exercise02RatZ ↔ b ∣ n := by
  rw [AddSubgroup.mem_zmultiples_iff]
  have bNe : (b : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  constructor
  · rintro ⟨z, hz⟩
    rw [zsmul_one, nsmul_eq_mul, ← mul_div_assoc] at hz
    have e : (z : ℚ) * (b : ℚ) = (n : ℚ) * (a : ℚ) := (eq_div_iff bNe).mp hz
    have ez : z * (b : ℤ) = ((n * a : ℕ) : ℤ) := by exact_mod_cast e
    have div : b ∣ n * a :=
      Int.natCast_dvd_natCast.mp ⟨z, ez.symm.trans (mul_comm z _)⟩
    exact coprime.dvd_of_dvd_mul_right div
  · rintro ⟨m, rfl⟩
    refine ⟨(m * a : ℕ), ?_⟩
    rw [zsmul_one, nsmul_eq_mul, ← mul_div_assoc]
    apply (eq_div_iff bNe).mpr
    push_cast
    ring

-- x.grp.cosets.quotient-group.02(b)
theorem exercise02RationalOrders :
    addOrderOf (QuotientAddGroup.mk' Exercise02RatZ (5 / 12 : ℚ)) = 12 ∧
    addOrderOf (QuotientAddGroup.mk' Exercise02RatZ (3 / 2 : ℚ)) = 2 ∧
    addOrderOf (QuotientAddGroup.mk' Exercise02RatZ (3 / 4 : ℚ)) = 4 ∧
    QuotientAddGroup.mk' Exercise02RatZ (3 / 2 : ℚ) =
      QuotientAddGroup.mk' Exercise02RatZ (1 / 2 : ℚ) := by
  refine ⟨exerciseAddOrderFromReturns Exercise02RatZ _ 12
    (exercise02RationalReturns 5 12 (by decide) (by decide)),
    exerciseAddOrderFromReturns Exercise02RatZ _ 2
      (exercise02RationalReturns 3 2 (by decide) (by decide)),
    exerciseAddOrderFromReturns Exercise02RatZ _ 4
      (exercise02RationalReturns 3 4 (by decide) (by decide)), ?_⟩
  apply QuotientAddGroup.eq.mpr
  exact ⟨-1, by norm_num⟩

-- x.grp.cosets.quotient-group.02(c), a positive return would make sqrt 2 rational.
theorem exercise02SqrtTwoInfinite :
    ¬ IsOfFinAddOrder (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (Real.sqrt 2)) := by
  intro finite
  obtain ⟨n, hn, zero⟩ := finite.exists_nsmul_eq_zero
  rw [← map_nsmul] at zero
  have inside := (QuotientAddGroup.eq_zero_iff _).mp zero
  obtain ⟨z, eq⟩ := AddSubgroup.mem_zmultiples_iff.mp inside
  rw [zsmul_one, nsmul_eq_mul] at eq
  have irrational := (irrational_iff_ne_rational _).mp irrational_sqrt_two
  apply irrational z n (by exact_mod_cast hn.ne')
  symm
  apply (div_eq_iff (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact_mod_cast eq

end AdditiveQuotientExercises
section GeneralQuotientExercises

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.quotient-group.04(a)
theorem exercise04AbelianQuotient (N : Subgroup G) [N.Normal]
    (commute : ∀ a b : G, a * b = b * a) (x y : G ⧸ N) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
  obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective N y
  rw [← map_mul, commute a b, map_mul]

-- x.grp.cosets.quotient-group.04(d)
theorem exercise04FiniteExtension (N : Subgroup G) [N.Normal] [Finite N] [Finite (G ⧸ N)] :
    Finite G ∧ Nat.card G = Nat.card N * Nat.card (G ⧸ N) := by
  refine ⟨Finite.of_subgroup_quotient N, ?_⟩
  exact N.card_mul_index.symm

-- x.grp.cosets.quotient-group.06, repair step (D) by keeping the conjugate.
theorem exercise06RepairByNormality (H : Subgroup G) [hH : H.Normal]
    (a b h k : G) (hh : h ∈ H) (hk : k ∈ H) :
    h * b = b * (b⁻¹ * h * b) ∧ (b⁻¹ * h * b) * k ∈ H ∧
    ((a * h * (b * k) : G) : G ⧸ H) = ((a * b : G) : G ⧸ H) := by
  have move : h * b = b * (b⁻¹ * h * b) := by group
  have inH : (b⁻¹ * h * b) * k ∈ H :=
    H.mul_mem (by simpa only [inv_inv] using hH.conj_mem h hh b⁻¹) hk
  refine ⟨move, inH, ?_⟩
  apply _root_.QuotientGroup.eq.mpr
  have rev : (a * h * (b * k))⁻¹ * (a * b) = ((b⁻¹ * h * b) * k)⁻¹ := by group
  rw [rev]
  exact H.inv_mem inH

-- x.grp.cosets.quotient-group.07, line S.
theorem exercise07OperationWellDefined (N : Subgroup G) [N.Normal]
    {a a' b b' : G} (ha : (a : G ⧸ N) = (a' : G ⧸ N))
    (hb : (b : G ⧸ N) = (b' : G ⧸ N)) :
    ((a * b : G) : G ⧸ N) = ((a' * b' : G) : G ⧸ N) := by
  have hmem : a⁻¹ * a' ∈ N := _root_.QuotientGroup.eq.mp ha
  have kmem : b⁻¹ * b' ∈ N := _root_.QuotientGroup.eq.mp hb
  have hform : a * (a⁻¹ * a') = a' := mul_inv_cancel_left a a'
  have kform : b * (b⁻¹ * b') = b' := mul_inv_cancel_left b b'
  have eq := (exercise06RepairByNormality N a b (a⁻¹ * a') (b⁻¹ * b') hmem kmem).2.2
  rw [hform, kform] at eq
  exact eq.symm

-- x.grp.cosets.quotient-group.07, lines P, T, V applied to the representatives.
theorem exercise07OperationAxioms (N : Subgroup G) [N.Normal] :
    (∀ x y z : G ⧸ N, x * y * z = x * (y * z)) ∧
    (∀ x : G ⧸ N, 1 * x = x ∧ x * 1 = x) ∧
    (∀ x : G ⧸ N, x⁻¹ * x = 1 ∧ x * x⁻¹ = 1) := by
  let f := _root_.QuotientGroup.mk' N
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective N y
    obtain ⟨c, rfl⟩ := _root_.QuotientGroup.mk'_surjective N z
    change f a * f b * f c = f a * (f b * f c)
    rw [← f.map_mul, ← f.map_mul, mul_assoc, f.map_mul, f.map_mul]
  · intro x
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    change 1 * f a = f a ∧ f a * 1 = f a
    rw [← f.map_one, ← f.map_mul, ← f.map_mul, one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  · intro x
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    change (f a)⁻¹ * f a = 1 ∧ f a * (f a)⁻¹ = 1
    rw [← f.map_inv, ← f.map_mul, ← f.map_mul, inv_mul_cancel, mul_inv_cancel, f.map_one]
    exact ⟨rfl, rfl⟩

-- x.grp.cosets.quotient-group.08(b)
theorem exercise08NormalIndexThree (N : Subgroup G) [N.Normal] (three : N.index = 3)
    (g : G) : g ^ 3 ∈ N := by
  let f := _root_.QuotientGroup.mk' N
  have card : Nat.card (G ⧸ N) = 3 := three
  have power : f g ^ 3 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← card]
    exact orderOf_dvd_natCard _
  apply (_root_.QuotientGroup.eq_one_iff _).mp
  show f (g ^ 3) = 1
  rw [map_pow, power]

-- x.grp.cosets.quotient-group.08(c)
theorem exercise08CoprimeIndex (N : Subgroup G) [N.Normal] (g : G)
    (coprime : Nat.Coprime (orderOf g) N.index) : g ∈ N := by
  let f := _root_.QuotientGroup.mk' N
  have divOrder : orderOf (f g) ∣ orderOf g := orderOf_map_dvd f g
  have divIndex : orderOf (f g) ∣ N.index := orderOf_dvd_natCard (f g)
  have divOne := Nat.dvd_gcd divOrder divIndex
  rw [coprime.gcd_eq_one] at divOne
  have eq : f g = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp divOne)
  exact (_root_.QuotientGroup.eq_one_iff g).mp eq

private def exerciseQuotientCommutator (a b : G) : G := a * b * a⁻¹ * b⁻¹

private theorem exercise09Normality (H : Subgroup G)
    (all : ∀ a b : G, exerciseQuotientCommutator a b ∈ H) : H.Normal where
  conj_mem h hh g := by
    have mem := H.mul_mem (all g h) hh
    simpa [exerciseQuotientCommutator, mul_assoc] using mem

-- x.grp.cosets.quotient-group.09(a)
theorem exercise09CommutatorSubgroupNormalAndQuotientAbelian (H : Subgroup G)
    (all : ∀ a b : G, exerciseQuotientCommutator a b ∈ H) :
    ∃ n : H.Normal, let _ : H.Normal := n
      ∀ x y : G ⧸ H, x * y = y * x := by
  let normal := exercise09Normality H all
  refine ⟨normal, ?_⟩
  let : H.Normal := normal
  change ∀ x y : G ⧸ H, x * y = y * x
  intro x y
  obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective H x
  obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective H y
  let f := _root_.QuotientGroup.mk' H
  have eq : f (exerciseQuotientCommutator a b) = 1 :=
    (_root_.QuotientGroup.eq_one_iff _).mpr (all a b)
  simp only [exerciseQuotientCommutator, map_mul, map_inv] at eq
  have square := congrArg (fun z => z * (f b * f a)) eq
  calc
    f a * f b = (f a * f b * (f a)⁻¹ * (f b)⁻¹) * (f b * f a) := by group
    _ = _ := by simpa only [one_mul] using square

private theorem exercise10ExponentKillingOrder (N : Subgroup G) [N.Normal]
    (g : G) (m : ℕ) (gk : g ^ m ∈ N) :
    g ^ (m * Nat.card N) = 1 := by
  have d : orderOf (⟨g ^ m, gk⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
  have gp : (⟨g ^ m, gk⟩ : N) ^ Nat.card N = 1 := orderOf_dvd_iff_pow_eq_one.mp d
  rw [pow_mul]
  exact congrArg Subtype.val gp

-- x.grp.cosets.quotient-group.10, the Bézout exponent v * |N|.
theorem exercise10CoprimeLift (N : Subgroup G) [N.Normal] [Finite N] (g : G)
    (coprime : Nat.Coprime (orderOf (_root_.QuotientGroup.mk' N g)) (Nat.card N)) :
    ∃ x : G, _root_.QuotientGroup.mk' N x = _root_.QuotientGroup.mk' N g ∧
      orderOf x = orderOf (_root_.QuotientGroup.mk' N g) := by
  let f := _root_.QuotientGroup.mk' N
  let k := orderOf (f g)
  let m := Nat.card N
  change Nat.Coprime k m at coprime
  have qk : f g ^ k = 1 := pow_orderOf_eq_one _
  have ng : g ^ k ∈ N := by
    apply (_root_.QuotientGroup.eq_one_iff _).mp
    change f (g ^ k) = 1
    rw [map_pow, qk]
  have killed : g ^ (k * m) = 1 := exercise10ExponentKillingOrder N g k ng
  let u := Nat.gcdA k m
  let v := Nat.gcdB k m
  have eq := Nat.gcd_eq_gcd_ab k m
  rw [coprime.gcd_eq_one] at eq
  have bezout : (k : ℤ) * u + (m : ℤ) * v = 1 := eq.symm
  let c := v * (m : ℤ)
  let x := g ^ c
  have cEq : c = 1 + (k : ℤ) * (-u) := by
    dsimp only [c]
    linarith
  have stay : f x = f g := by
    change f (g ^ c) = f g
    rw [map_zpow, cEq, zpow_add, zpow_one, zpow_mul, zpow_natCast, qk, one_zpow, mul_one]
  have powX : x ^ k = 1 := by
    change (g ^ c) ^ k = 1
    rw [← zpow_natCast, ← zpow_mul]
    have exp : c * (k : ℤ) = ((k * m : ℕ) : ℤ) * v := by
      dsimp only [c]
      push_cast
      ring
    rw [exp, zpow_mul, zpow_natCast, killed, one_zpow]
  have dvd := orderOf_map_dvd f x
  rw [stay] at dvd
  exact ⟨x, stay, Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr powX) dvd⟩

-- x.grp.cosets.quotient-group.11(a)
theorem exercise11SizeExtension (N : Subgroup G) [N.Normal] [Finite N] [Finite (G ⧸ N)]
    (p a b : ℕ) (hN : Nat.card N = p ^ a) (hQ : Nat.card (G ⧸ N) = p ^ b) :
    Nat.card G = p ^ (a + b) := by
  rw [(exercise04FiniteExtension N).2, hN, hQ, pow_add]

-- x.grp.cosets.quotient-group.11(b)
theorem exercise11PeriodicPowerExtension (N : Subgroup G) [N.Normal] {p : ℕ}
    (prime : Nat.Prime p) (inside : ∀ x : N, ∃ a : ℕ, orderOf x = p ^ a)
    (quotient : ∀ x : G ⧸ N, ∃ b : ℕ, orderOf x = p ^ b) (g : G) :
    ∃ a : ℕ, orderOf g = p ^ a := by
  let f := _root_.QuotientGroup.mk' N
  let k := orderOf (f g)
  obtain ⟨b, hq⟩ := quotient (f g)
  have qk : f g ^ k = 1 := pow_orderOf_eq_one _
  have ng : g ^ k ∈ N := by
    apply (_root_.QuotientGroup.eq_one_iff _).mp
    change f (g ^ k) = 1
    rw [map_pow, qk]
  let gk : N := ⟨g ^ k, ng⟩
  obtain ⟨a, ha⟩ := inside gk
  have castOrder : orderOf (g ^ k) = orderOf gk :=
    orderOf_injective N.subtype Subtype.val_injective gk
  have kPos : 0 < k := by change 0 < orderOf (f g); rw [hq]; exact pow_pos prime.pos _
  have gFin : IsOfFinOrder g := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨k * p ^ a, Nat.mul_pos kPos (pow_pos prime.pos a), ?_⟩
    rw [pow_mul, ← ha, ← castOrder, pow_orderOf_eq_one]
  have kd : k ∣ orderOf g := orderOf_map_dvd f g
  have eq := gFin.orderOf_pow g k
  rw [Nat.gcd_eq_right kd, castOrder, ha] at eq
  refine ⟨a + b, ?_⟩
  calc
    orderOf g = orderOf g / k * k := (Nat.div_mul_cancel kd).symm
    _ = p ^ a * p ^ b := by rw [← eq, ← hq]
    _ = p ^ (a + b) := (pow_add _ _ _).symm

end GeneralQuotientExercises
section SmallQuotientWitnesses

open Subgroup
open scoped Pointwise

private def exerciseFiniteSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : 1 ∈ S) (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S)
    (inv : ∀ a, a ∈ S → a⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' := mul _ _
  inv_mem' := inv _

private theorem exerciseFiniteSubgroupCard {G : Type*} [Group G] (S : Finset G)
    (one : 1 ∈ S) (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S)
    (inv : ∀ a, a ∈ S → a⁻¹ ∈ S) :
    Nat.card (exerciseFiniteSubgroup S one mul inv) = S.card := by
  change Nat.card ↥S = S.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem exerciseKleinFourFromSquare {G : Type*} [Group G] (card : Nat.card G = 4)
    (square : ∀ x : G, x ^ 2 = 1) : IsKleinFour G where
  card_four := card
  exponent_two := by
    rcases (Nat.dvd_prime Nat.prime_two).mp
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr square) with one | two
    · have d : Monoid.exponent G ∣ 1 := by rw [one]
      have h : ∀ g : G, g ^ 1 = 1 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp d
      have : Unique G := ⟨⟨1⟩, fun g => by simpa only [pow_one] using h g⟩
      have count : Nat.card G = 1 := Nat.card_unique
      omega
    · exact two

private abbrev ExerciseSmallS3 := Equiv.Perm (Fin 3)
private abbrev exerciseS3H : ExerciseSmallS3 := Equiv.swap 0 1
private abbrev exerciseS3B : ExerciseSmallS3 := Equiv.swap 0 2
private abbrev exerciseS3C : ExerciseSmallS3 := exerciseS3H * Equiv.swap 1 2

private theorem exerciseS3NotCommutative :
    exerciseS3H * exerciseS3B ≠ exerciseS3B * exerciseS3H := by decide

private theorem exerciseS3Card : Nat.card ExerciseSmallS3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem exerciseA3Card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have count := (alternatingGroup (Fin 3)).index_mul_card
  rw [alternatingGroup.index_eq_two, exerciseS3Card] at count
  omega

-- x.grp.cosets.quotient-group.04(b)
theorem exercise04AbelianPiecesNonabelian :
    IsCyclic (alternatingGroup (Fin 3)) ∧
    IsCyclic (ExerciseSmallS3 ⧸ alternatingGroup (Fin 3)) ∧
    ∃ a b : ExerciseSmallS3, a * b ≠ b * a :=
  ⟨isCyclic_of_prime_card exerciseA3Card,
    isCyclic_of_prime_card (alternatingGroup.index_eq_two (α := Fin 3)),
    exerciseS3H, exerciseS3B, exerciseS3NotCommutative⟩

private abbrev ExerciseCopyC2 := Multiplicative (ZMod 2)
private abbrev ExerciseCopyV4 := ExerciseCopyC2 × ExerciseCopyC2
private abbrev exerciseSmallSign : ExerciseCopyC2 := Multiplicative.ofAdd 1

private def exerciseV4Projection : ExerciseCopyV4 →* ExerciseCopyC2 :=
  MonoidHom.snd ExerciseCopyC2 ExerciseCopyC2

-- x.grp.cosets.quotient-group.04(c)
theorem exercise04CyclicPiecesNoncyclic :
    let N := exerciseV4Projection.ker
    IsCyclic N ∧ IsCyclic (ExerciseCopyV4 ⧸ N) ∧ ¬ IsCyclic ExerciseCopyV4 := by
  let N := exerciseV4Projection.ker
  have onto : Function.Surjective exerciseV4Projection := fun x => ⟨(1, x), rfl⟩
  let e := _root_.QuotientGroup.quotientKerEquivOfSurjective exerciseV4Projection onto
  have cardQ : Nat.card (ExerciseCopyV4 ⧸ N) = 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    decide
  have cardG : Nat.card ExerciseCopyV4 = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have cm := N.index_mul_card
  change Nat.card (ExerciseCopyV4 ⧸ N) * Nat.card N = Nat.card ExerciseCopyV4 at cm
  rw [cardQ, cardG] at cm
  have cardN : Nat.card N = 2 := by omega
  refine ⟨isCyclic_of_prime_card cardN, isCyclic_of_prime_card cardQ, ?_⟩
  intro cyclic
  obtain ⟨x, hx⟩ := cyclic
  have hc := orderOf_eq_card_of_forall_mem_zpowers hx
  have sq : ∀ x : ExerciseCopyV4, x ^ 2 = 1 := by decide
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr (sq x)
  rw [hc, cardG] at dvd
  exact (by decide : ¬ 4 ∣ 2) dvd

private abbrev ExerciseSmallS4 := Equiv.Perm (Fin 4)
private abbrev ExerciseSmallA4 := alternatingGroup (Fin 4)

private abbrev exerciseA4Hval : ExerciseSmallS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev exerciseA4Bval : ExerciseSmallS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def exerciseA4H : ExerciseSmallA4 := ⟨exerciseA4Hval, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def exerciseA4B : ExerciseSmallA4 := ⟨exerciseA4Bval, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def exerciseA4Klist : Finset ExerciseSmallA4 := {1, exerciseA4H}
private def exerciseA4K : Subgroup ExerciseSmallA4 :=
  exerciseFiniteSubgroup exerciseA4Klist (by decide) (by decide) (by decide)

-- x.grp.cosets.quotient-group.05
theorem exercise05AlternatingFourWitness :
    let a : ExerciseSmallA4 := 1
    let a' := exerciseA4H
    let b := exerciseA4B
    (a : ExerciseSmallA4 ⧸ exerciseA4K) = (a' : ExerciseSmallA4 ⧸ exerciseA4K) ∧
    ((a * b : ExerciseSmallA4) : ExerciseSmallA4 ⧸ exerciseA4K) ≠
      ((a' * b : ExerciseSmallA4) : ExerciseSmallA4 ⧸ exerciseA4K) ∧
    (b⁻¹ * a' * b).val = (Equiv.swap 0 2 * Equiv.swap 1 3 : ExerciseSmallS4) ∧
    exerciseA4Klist.image (fun h => b * h) =
      {b, ⟨Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩} ∧
    (a' * b).val = (Equiv.swap 1 3 * Equiv.swap 3 2 : ExerciseSmallS4) := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · apply _root_.QuotientGroup.eq.mpr
    rw [inv_one, one_mul]
    exact (by decide : exerciseA4H ∈ exerciseA4Klist)
  · intro eq
    have mem := _root_.QuotientGroup.eq.mp eq
    rw [one_mul] at mem
    change exerciseA4B⁻¹ * (exerciseA4H * exerciseA4B) ∈ exerciseA4Klist at mem
    exact (by decide : exerciseA4B⁻¹ * (exerciseA4H * exerciseA4B) ∉ exerciseA4Klist) mem

-- x.grp.cosets.quotient-group.06, exact noncommuting products in the flawed line.
theorem exercise06SwapFailure :
    exerciseS3H * exerciseS3B = exerciseS3C⁻¹ ∧
      exerciseS3B * exerciseS3H = exerciseS3C ∧
      exerciseS3H * exerciseS3B ≠ exerciseS3B * exerciseS3H := by decide

-- x.grp.cosets.quotient-group.07, rejected Q and U.
theorem exercise07RejectedLines :
    (∃ x y : ExerciseSmallS3 ⧸ (⊥ : Subgroup ExerciseSmallS3), x * y ≠ y * x) ∧
      Infinite (ℤ ⧸ (⊥ : AddSubgroup ℤ)) := by
  let e := _root_.QuotientGroup.quotientBot (G := ExerciseSmallS3)
  refine ⟨⟨e.symm exerciseS3H, e.symm exerciseS3B, ?_⟩, ?_⟩
  · rw [← map_mul, ← map_mul]
    exact fun h => exerciseS3NotCommutative (e.symm.injective h)
  · exact Infinite.of_injective (QuotientAddGroup.quotientBot (G := ℤ)).symm
      (QuotientAddGroup.quotientBot (G := ℤ)).symm.injective

private def exerciseS3ListH : Finset ExerciseSmallS3 := {1, exerciseS3H}
private def exerciseS3SubgroupH : Subgroup ExerciseSmallS3 :=
  exerciseFiniteSubgroup exerciseS3ListH (by decide) (by decide) (by decide)

-- x.grp.cosets.quotient-group.08(a)
theorem exercise08IndexThreeNotNormalWitness :
    exerciseS3SubgroupH.index = 3 ∧ exerciseS3B ^ 3 = exerciseS3B ∧
    exerciseS3B ^ 3 ∉ exerciseS3SubgroupH ∧ exerciseS3B ^ 2 = 1 := by
  have count := exerciseS3SubgroupH.index_mul_card
  have hSize : Nat.card exerciseS3SubgroupH = 2 :=
    (exerciseFiniteSubgroupCard exerciseS3ListH _ _ _).trans (by decide)
  rw [hSize, exerciseS3Card] at count
  refine ⟨by omega, by decide, ?_, by decide⟩
  exact (by decide : exerciseS3B ^ 3 ∉ exerciseS3ListH)

private theorem exerciseCommutatorInKernel {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (commute : ∀ x y : G ⧸ N, x * y = y * x) (a b : G) :
    exerciseQuotientCommutator a b ∈ N := by
  let f := _root_.QuotientGroup.mk' N
  apply (_root_.QuotientGroup.eq_one_iff _).mp
  change f (exerciseQuotientCommutator a b) = 1
  simp only [exerciseQuotientCommutator, map_mul, map_inv, commute (f a) (f b)]
  group

-- x.grp.cosets.quotient-group.09(b), the derived subgroup of S3.
theorem exercise09SymmetricThreeDerived :
    Subgroup.closure (Set.range fun t : ExerciseSmallS3 × ExerciseSmallS3 =>
      exerciseQuotientCommutator t.1 t.2) = alternatingGroup (Fin 3) ∧
    exerciseQuotientCommutator exerciseS3H exerciseS3B = exerciseS3C ∧
    Set.range (fun t : ExerciseSmallS3 × ExerciseSmallS3 =>
      exerciseQuotientCommutator t.1 t.2) = {1, exerciseS3C, exerciseS3C⁻¹} := by
  let N := alternatingGroup (Fin 3)
  have cyc : IsCyclic (ExerciseSmallS3 ⧸ N) :=
    isCyclic_of_prime_card (alternatingGroup.index_eq_two (α := Fin 3))
  let : IsCyclic (ExerciseSmallS3 ⧸ N) := cyc
  have all := exerciseCommutatorInKernel N ((IsCyclic.commGroup
      (α := ExerciseSmallS3 ⧸ N)).mul_comm)
  have comm : exerciseQuotientCommutator exerciseS3H exerciseS3B = exerciseS3C := by decide
  let C := Subgroup.closure (Set.range fun t : ExerciseSmallS3 × ExerciseSmallS3 =>
    exerciseQuotientCommutator t.1 t.2)
  have cC : exerciseS3C ∈ C := Subgroup.subset_closure ⟨(exerciseS3H, exerciseS3B), comm⟩
  refine ⟨le_antisymm ?_ ?_, comm, ?_⟩
  · apply (Subgroup.closure_le (K := N)).mpr
    rintro _ ⟨⟨x,y⟩, rfl⟩
    exact all x y
  · intro x hx
    rcases (by decide : ∀ x : ExerciseSmallS3, x.sign = 1 →
        x = 1 ∨ x = exerciseS3C ∨ x = exerciseS3C⁻¹) x
      (Equiv.Perm.mem_alternatingGroup.mp hx) with rfl | rfl | rfl
    · exact C.one_mem
    · exact cC
    · exact C.inv_mem cC
  · ext x
    exact (by decide : ∀ x : ExerciseSmallS3,
      (∃ t : ExerciseSmallS3 × ExerciseSmallS3, exerciseQuotientCommutator t.1 t.2 = x) ↔
      x = 1 ∨ x = exerciseS3C ∨ x = exerciseS3C⁻¹) x

private abbrev ExerciseD4 := DihedralGroup 4
private abbrev exerciseD4R : ExerciseD4 := DihedralGroup.r 1
private abbrev exerciseD4S : ExerciseD4 := DihedralGroup.sr 0
private def exerciseD4ZList : Finset ExerciseD4 := {1, exerciseD4R ^ 2}
private def exerciseD4Z : Subgroup ExerciseD4 :=
  exerciseFiniteSubgroup exerciseD4ZList (by decide) (by decide) (by decide)

private instance : exerciseD4Z.Normal where
  conj_mem n hn g :=
    (by decide : ∀ n g : ExerciseD4, n ∈ exerciseD4ZList → g * n * g⁻¹ ∈ exerciseD4ZList) n g hn

-- x.grp.cosets.quotient-group.09(b), the derived subgroup of D4.
theorem exercise09DihedralFourDerived :
    Subgroup.closure (Set.range fun t : ExerciseD4 × ExerciseD4 =>
      exerciseQuotientCommutator t.1 t.2) = exerciseD4Z ∧
    exerciseQuotientCommutator exerciseD4R exerciseD4S = exerciseD4R ^ 2 ∧
    Set.range (fun t : ExerciseD4 × ExerciseD4 => exerciseQuotientCommutator t.1 t.2) =
      {1, exerciseD4R ^ 2} := by
  let Z := exerciseD4Z
  let Q := ExerciseD4 ⧸ Z
  let f := _root_.QuotientGroup.mk' Z
  have nZ : Nat.card Z = 2 := (exerciseFiniteSubgroupCard exerciseD4ZList _ _ _).trans (by decide)
  have cards := Z.index_mul_card
  change Nat.card Q * Nat.card Z = Nat.card ExerciseD4 at cards
  rw [nZ, DihedralGroup.nat_card] at cards
  have card : Nat.card Q = 4 := by omega
  have square (x : Q) : x ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective Z x
    change f a ^ 2 = 1
    rw [← map_pow]
    exact (_root_.QuotientGroup.eq_one_iff _).mpr
      ((by decide : ∀ a : ExerciseD4, a ^ 2 ∈ exerciseD4ZList) a)
  let : IsKleinFour Q := exerciseKleinFourFromSquare card square
  let : IsMulCommutative Q := IsKleinFour.isMulCommutative
  have all := exerciseCommutatorInKernel Z (fun x y => mul_comm' x y)
  have comm : exerciseQuotientCommutator exerciseD4R exerciseD4S = exerciseD4R ^ 2 := by decide
  let C := Subgroup.closure (Set.range fun t : ExerciseD4 × ExerciseD4 =>
    exerciseQuotientCommutator t.1 t.2)
  have cC : exerciseD4R ^ 2 ∈ C := Subgroup.subset_closure ⟨(exerciseD4R, exerciseD4S), comm⟩
  refine ⟨le_antisymm ?_ ?_, comm, ?_⟩
  · apply (Subgroup.closure_le (K := Z)).mpr
    rintro _ ⟨⟨x,y⟩, rfl⟩
    exact all x y
  · intro x hx
    change x ∈ ({1, exerciseD4R ^ 2} : Finset ExerciseD4) at hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact C.one_mem
    · obtain rfl := Finset.mem_singleton.mp h
      exact cC
  · ext x
    exact (by decide : ∀ x : ExerciseD4,
      (∃ t : ExerciseD4 × ExerciseD4, exerciseQuotientCommutator t.1 t.2 = x) ↔
      x = 1 ∨ x = exerciseD4R ^ 2) x

end SmallQuotientWitnesses
section CoprimeAndPrimePowerWitnesses

private def exercisePrimeSquareSubgroup (p : ℕ) : AddSubgroup (ZMod (p ^ 2)) :=
  AddSubgroup.zmultiples (p : ZMod (p ^ 2))

private theorem exercisePrimeSquareSubgroupCard {p : ℕ} (hp : p.Prime) :
    Nat.card (exercisePrimeSquareSubgroup p) = p := by
  rw [exercisePrimeSquareSubgroup, Nat.card_zmultiples, ZMod.addOrderOf_coe' _ hp.ne_zero,
    Nat.gcd_eq_right (by rw [pow_two]; exact dvd_mul_right p p), pow_two,
    Nat.mul_div_cancel_left _ hp.pos]

private theorem exercisePrimeSquareQuotientCard {p : ℕ} (hp : p.Prime) :
    Nat.card (ZMod (p ^ 2) ⧸ exercisePrimeSquareSubgroup p) = p := by
  have count := (exercisePrimeSquareSubgroup p).index_mul_card
  change Nat.card (ZMod (p ^ 2) ⧸ exercisePrimeSquareSubgroup p) *
    Nat.card (exercisePrimeSquareSubgroup p) = Nat.card (ZMod (p ^ 2)) at count
  rw [exercisePrimeSquareSubgroupCard hp, Nat.card_zmod] at count
  exact Nat.eq_of_mul_eq_mul_right hp.pos (count.trans (pow_two p))

private theorem exercisePrimeNonzeroOrder {A : Type*} [AddGroup A] {p : ℕ}
    (hp : p.Prime) (card : Nat.card A = p) (x : A) (nonzero : x ≠ 0) : addOrderOf x = p := by
  have d := addOrderOf_dvd_natCard x
  rw [card] at d
  exact ((Nat.dvd_prime hp).mp d).resolve_left (fun h => nonzero (AddMonoid.addOrderOf_eq_one_iff.mp h))

-- x.grp.cosets.quotient-group.11(c), every prime p admits the same witness.
theorem exercise11PrimeSquareCounterexample {p : ℕ} (hp : p.Prime) :
    let N := exercisePrimeSquareSubgroup p
    Nat.card N = p ∧ Nat.card (ZMod (p ^ 2) ⧸ N) = p ∧
    (∀ x : N, x ≠ 0 → addOrderOf x = p) ∧
    (∀ x : ZMod (p ^ 2) ⧸ N, x ≠ 0 → addOrderOf x = p) ∧
    addOrderOf (1 : ZMod (p ^ 2)) = p ^ 2 ∧ p ^ 2 ≠ p := by
  dsimp only
  refine ⟨exercisePrimeSquareSubgroupCard hp, exercisePrimeSquareQuotientCard hp,
    exercisePrimeNonzeroOrder hp (exercisePrimeSquareSubgroupCard hp),
    exercisePrimeNonzeroOrder hp (exercisePrimeSquareQuotientCard hp),
    ZMod.addOrderOf_one _, ?_⟩
  intro eq
  have one := Nat.eq_of_mul_eq_mul_left hp.pos (show p * p = p * 1 by simpa [pow_two] using eq)
  exact hp.ne_one one

private def exercise10ZModFourExplicit : AddSubgroup (ZMod 4) where
  carrier := {x | x = 0 ∨ x = 2}
  zero_mem' := Or.inl rfl
  add_mem' := (by decide : ∀ a b : ZMod 4, (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) →
    a + b = 0 ∨ a + b = 2) _ _
  neg_mem' := (by decide : ∀ a : ZMod 4, (a = 0 ∨ a = 2) → -a = 0 ∨ -a = 2) _

private theorem exercise10ZModFourSubgroupMem (x : ZMod 4) :
    x ∈ exercisePrimeSquareSubgroup 2 ↔ x = 0 ∨ x = 2 := by
  have eq : exercisePrimeSquareSubgroup 2 = exercise10ZModFourExplicit := by
    apply le_antisymm (AddSubgroup.zmultiples_le.mpr (Or.inr rfl)) ?_
    intro z hz
    rcases (show z = 0 ∨ z = 2 from hz) with rfl | rfl
    · exact (exercisePrimeSquareSubgroup 2).zero_mem
    · exact AddSubgroup.mem_zmultiples _
  rw [eq]
  rfl

-- x.grp.cosets.quotient-group.10, the failure without coprimality.
theorem exercise10CoprimeNecessary :
    let N := exercisePrimeSquareSubgroup 2
    let f := QuotientAddGroup.mk' N
    addOrderOf (f (1 : ZMod 4)) = 2 ∧ Nat.gcd 2 (Nat.card N) = 2 ∧
    (∀ x : ZMod 4, f x = f 1 ↔ x = 1 ∨ x = 3) ∧
    (∀ x : ZMod 4, f x = f 1 → addOrderOf x = 4) := by
  let N := exercisePrimeSquareSubgroup 2
  let f := QuotientAddGroup.mk' N
  have coset (x : ZMod 4) : f x = f 1 ↔ x = 1 ∨ x = 3 := by
    change ((x : ZMod 4) : ZMod 4 ⧸ N) = ((1 : ZMod 4) : ZMod 4 ⧸ N) ↔ _
    rw [QuotientAddGroup.eq, exercise10ZModFourSubgroupMem]
    exact (by decide : ∀ x : ZMod 4, -x + 1 = 0 ∨ -x + 1 = 2 ↔ x = 1 ∨ x = 3) x
  have order : addOrderOf (f 1) = 2 := by
    apply exercisePrimeNonzeroOrder Nat.prime_two (exercisePrimeSquareQuotientCard Nat.prime_two)
    intro zero
    have mem := (QuotientAddGroup.eq_zero_iff (1 : ZMod 4)).mp zero
    have hf := (exercise10ZModFourSubgroupMem 1).mp mem
    exact (by decide : ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2)) hf
  refine ⟨order, by rw [exercisePrimeSquareSubgroupCard Nat.prime_two]; decide, coset, ?_⟩
  intro x hx
  rcases (coset x).mp hx with rfl | rfl
  · exact ZMod.addOrderOf_one _
  · rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide,
      ZMod.addOrderOf_coe' 4 (by decide : 3 ≠ 0)]
    decide

end CoprimeAndPrimePowerWitnesses
section SmallComputedQuotients

open Subgroup

private abbrev Exercise03U := (ZMod 15)ˣ
private abbrev exercise03u (n : ℕ) (coprime : n.Coprime 15) : Exercise03U :=
  ZMod.unitOfCoprime n coprime
private def exercise03Four : Exercise03U := exercise03u 4 (by decide)
private def exercise03HList : Finset Exercise03U := {1, exercise03Four}
private def exercise03H : Subgroup Exercise03U :=
  exerciseFiniteSubgroup exercise03HList (by decide) (by decide) (by decide)
private def exercise03Reps : Fin 4 → Exercise03U :=
  ![1, exercise03u 2 (by decide), exercise03u 7 (by decide), exercise03u 11 (by decide)]

private theorem exercise03HGenerated : exercise03H = Subgroup.zpowers exercise03Four := by
  apply le_antisymm ?_ (Subgroup.zpowers_le.mpr (by decide : exercise03Four ∈ exercise03HList))
  intro x hx
  change x ∈ ({1, exercise03Four} : Finset Exercise03U) at hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact (Subgroup.zpowers exercise03Four).one_mem
  · obtain rfl := Finset.mem_singleton.mp h
    exact Subgroup.mem_zpowers _

-- x.grp.cosets.quotient-group.03(a), exact residue cosets and square tests for their representatives.
set_option maxHeartbeats 900000 in
theorem exercise03UnitsFifteenCosets :
    (Finset.univ.image fun x : Exercise03U => (x : ZMod 15)) = {1, 2, 4, 7, 8, 11, 13, 14} ∧
    exercise03Four ^ 2 = 1 ∧
    (Finset.univ.image fun x : Exercise03U =>
      exercise03HList.image fun h => ((x * h : Exercise03U) : ZMod 15)) =
      {{1, 4}, {2, 8}, {7, 13}, {11, 14}} ∧
    (∀ i : Fin 4, exercise03Reps i ^ 2 ∈ exercise03HList) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 900000 in
theorem exercise03UnitsFifteenQuotient :
    let Q := Exercise03U ⧸ exercise03H
    Nat.card Q = 4 ∧ (∀ x : Q, x ^ 2 = 1) ∧ ¬ IsCyclic Q ∧
    Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let Q := Exercise03U ⧸ exercise03H
  let f := _root_.QuotientGroup.mk' exercise03H
  have hSize : Nat.card exercise03H = 2 :=
    (exerciseFiniteSubgroupCard exercise03HList _ _ _).trans (by decide)
  have sizeU : Nat.card Exercise03U = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have count := exercise03H.index_mul_card
  change Nat.card Q * Nat.card exercise03H = Nat.card Exercise03U at count
  rw [hSize, sizeU] at count
  have size : Nat.card Q = 4 := by omega
  have repr : ∀ a : Exercise03U, ∃ i : Fin 4, ∃ h ∈ exercise03HList,
      exercise03Reps i * h = a := by decide
  have square (x : Q) : x ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective exercise03H x
    obtain ⟨i, h, hh, rfl⟩ := repr a
    have eq : f (exercise03Reps i) = f (exercise03Reps i * h) := by
      apply _root_.QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact hh
    change f (exercise03Reps i * h) ^ 2 = 1
    rw [← eq, ← map_pow]
    exact (_root_.QuotientGroup.eq_one_iff _).mpr (exercise03UnitsFifteenCosets.2.2.2 i)
  let : IsKleinFour Q := exerciseKleinFourFromSquare size square
  refine ⟨size, square, ?_, IsKleinFour.nonempty_mulEquiv⟩
  rintro ⟨g, hg⟩
  have order := orderOf_eq_card_of_forall_mem_zpowers hg
  have div := orderOf_dvd_iff_pow_eq_one.mpr (square g)
  rw [order, size] at div
  exact (by decide : ¬ 4 ∣ 2) div

private abbrev Exercise03D6 := DihedralGroup 6
private abbrev exercise03R : Exercise03D6 := DihedralGroup.r 1
private abbrev exercise03S : Exercise03D6 := DihedralGroup.sr 0

private def exercise03D6List : Finset Exercise03D6 := {1, exercise03R ^ 3}
private def exercise03K : Subgroup Exercise03D6 :=
  exerciseFiniteSubgroup exercise03D6List (by decide) (by decide) (by decide)

private theorem exercise03KGenerated :
    Subgroup.closure ({exercise03R ^ 3} : Set Exercise03D6) = exercise03K := by
  rw [← Subgroup.zpowers_eq_closure]
  apply le_antisymm (Subgroup.zpowers_le.mpr (by decide : exercise03R ^ 3 ∈ exercise03D6List)) ?_
  intro x hx
  change x ∈ ({1, exercise03R ^ 3} : Finset Exercise03D6) at hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact (Subgroup.zpowers _).one_mem
  · obtain rfl := Finset.mem_singleton.mp h
    exact Subgroup.mem_zpowers _

private instance : exercise03K.Normal := by
  rw [← exercise03KGenerated]
  apply NormalSubgroups.normalityOnGeneratorsWithFiniteOrder _
    ({exercise03R, exercise03S} : Set Exercise03D6)
    (NormalSubgroups.dihedralRotationsNormalByGenerators 6).1
  · intro t ht x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · change exercise03R * exercise03R ^ 3 * exercise03R⁻¹ ∈ _
      rw [show exercise03R * exercise03R ^ 3 * exercise03R⁻¹ = exercise03R ^ 3 by decide]
      exact Subgroup.subset_closure (Set.mem_singleton _)
    · obtain rfl := Set.mem_singleton_iff.mp ht
      change exercise03S * exercise03R ^ 3 * exercise03S⁻¹ ∈ _
      rw [show exercise03S * exercise03R ^ 3 * exercise03S⁻¹ = exercise03R ^ 3 by decide]
      exact Subgroup.subset_closure (Set.mem_singleton _)
  · intro t _
    exact isOfFinOrder_of_finite t

-- x.grp.cosets.quotient-group.03(b), noncommutation followed by the order-six classification.
theorem exercise03DihedralSixQuotient :
    let Q := Exercise03D6 ⧸ exercise03K
    let f := _root_.QuotientGroup.mk' exercise03K
    Nat.card Q = 6 ∧ f exercise03S * f exercise03R * (f exercise03S)⁻¹ = (f exercise03R)⁻¹ ∧
    (f exercise03R) ^ 2 ≠ 1 ∧
    f exercise03S * f exercise03R ≠ f exercise03R * f exercise03S ∧
    Nonempty (Q ≃* Equiv.Perm (Fin 3)) := by
  let Q := Exercise03D6 ⧸ exercise03K
  let f := _root_.QuotientGroup.mk' exercise03K
  let ρ := f exercise03R
  let σ := f exercise03S
  have kSize : Nat.card exercise03K = 2 :=
    (exerciseFiniteSubgroupCard exercise03D6List _ _ _).trans (by decide)
  have count := exercise03K.index_mul_card
  change Nat.card Q * Nat.card exercise03K = Nat.card Exercise03D6 at count
  rw [kSize, DihedralGroup.nat_card] at count
  have size : Nat.card Q = 6 := by omega
  have rel : σ * ρ * σ⁻¹ = ρ⁻¹ := by
    change f exercise03S * f exercise03R * (f exercise03S)⁻¹ = (f exercise03R)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
    exact congrArg f (by decide : exercise03S * exercise03R * exercise03S⁻¹ = exercise03R⁻¹)
  have power : ρ ^ 2 ≠ 1 := by
    intro eq
    change f exercise03R ^ 2 = 1 at eq
    rw [← map_pow] at eq
    have hm := (_root_.QuotientGroup.eq_one_iff _).mp eq
    exact (by decide : exercise03R ^ 2 ∉ exercise03D6List) hm
  have noncommute : σ * ρ ≠ ρ * σ := by
    intro commute
    have inv : ρ = ρ⁻¹ := by
      rw [commute, mul_inv_cancel_right] at rel
      exact rel
    apply power
    rw [pow_two]
    calc
      ρ * ρ = ρ * ρ⁻¹ := congrArg (fun x => ρ * x) inv
      _ = 1 := mul_inv_cancel _
  refine ⟨size, rel, power, noncommute, ?_⟩
  rcases Arche.Lessons.Foundations.MixedSheet.exerciseGroupsOfOrderSix size with cyclic | iso
  · let : IsCyclic Q := cyclic
    exact (noncommute ((IsCyclic.commGroup (α := Q)).mul_comm _ _)).elim
  · exact iso

end SmallComputedQuotients

end

section

open Subgroup

variable {G : Type*} [Group G]

def q12GeneratedByInvolutions (G : Type*) [Group G] : Prop :=
  Subgroup.closure {x : G | x^2 = 1} = ⊤

theorem exerciseGeneratedByInvolutionsPassesToQuotient (N : Subgroup G) [N.Normal]
    (h : q12GeneratedByInvolutions G) : q12GeneratedByInvolutions (G ⧸ N) := by
  let q := _root_.QuotientGroup.mk' N
  have all := congrArg (fun P : Subgroup G => P.map q) h
  change (Subgroup.closure {x : G | x^2 = 1}).map q = (⊤ : Subgroup G).map q at all
  rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective q (_root_.QuotientGroup.mk'_surjective N)] at all
  apply top_unique
  rw [← all]
  apply Subgroup.closure_mono
  rintro z ⟨x, hx, rfl⟩
  change x^2 = 1 at hx
  change (q x)^2 = 1
  rw [← map_pow, hx, map_one]

private abbrev Q12S3 := Equiv.Perm (Fin 3)
private abbrev Q12A3 := alternatingGroup (Fin 3)
private def q12t : Q12S3 := Equiv.swap 0 1
private def q12u : Q12S3 := Equiv.swap 0 2

theorem exerciseS3InvolutionGenerationDoesNotPassToA3 :
    Subgroup.closure ({q12t, q12u} : Set Q12S3) = ⊤ ∧
    q12GeneratedByInvolutions Q12S3 ∧ ¬ q12GeneratedByInvolutions Q12A3 := by
  let L := Subgroup.closure ({q12t, q12u} : Set Q12S3)
  have ht : q12t ∈ L := Subgroup.subset_closure (by simp)
  have hu : q12u ∈ L := Subgroup.subset_closure (by simp)
  have exhaust : ∀ x : Q12S3, x = 1 ∨ x = q12t ∨ x = q12u ∨ x = q12t*q12u ∨
      x = q12u*q12t ∨ x = q12t*q12u*q12t := by decide
  have gen : L = ⊤ := by
    apply top_unique
    intro x _
    rcases exhaust x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact L.one_mem
    · exact ht
    · exact hu
    · exact L.mul_mem ht hu
    · exact L.mul_mem hu ht
    · exact L.mul_mem (L.mul_mem ht hu) ht
  refine ⟨gen, ?_, ?_⟩
  · apply top_unique
    rw [← gen]
    apply Subgroup.closure_mono
    intro g hg
    change g = q12t ∨ g = q12u at hg
    rcases hg with rfl | rfl <;> decide
  · intro a
    have trivial : Subgroup.closure {x : Q12A3 | x^2 = 1} ≤ ⊥ := by
      apply (Subgroup.closure_le _).mpr
      intro g sq
      exact Subgroup.mem_bot.mpr ((by decide : ∀ x : Q12A3, x^2 = 1 → x = 1) g sq)
    have every : ∀ x : Q12A3, x = 1 := fun x => Subgroup.mem_bot.mp (trivial (a.symm ▸ Subgroup.mem_top x))
    exact (by decide : ¬ ∀ x : Q12A3, x = 1) every

theorem exerciseFiniteGenerationPassesToQuotients [Group.FG G] (N : Subgroup G) [N.Normal] :
    Group.FG (G ⧸ N) := Group.fg_of_surjective (_root_.QuotientGroup.mk'_surjective N)

theorem exerciseFiniteSubgroupsAreFinitelyGenerated [Finite G] (H : Subgroup G) : H.FG :=
  (Group.fg_iff_subgroup_fg H).mp inferInstance

def q13AtMostOneInvolution (G : Type*) [Group G] : Prop :=
  ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x = y

theorem exerciseAtMostOneInvolutionPassesToSubgroups (H : Subgroup G)
    (h : q13AtMostOneInvolution G) : q13AtMostOneInvolution H := by
  intro x y hx hy
  have hx' : orderOf x.val = 2 := (orderOf_injective H.subtype H.subtype_injective x).trans hx
  have hy' : orderOf y.val = 2 := (orderOf_injective H.subtype H.subtype_injective y).trans hy
  exact Subtype.ext (h x.val y.val hx' hy')

theorem exerciseQuaternionOnlyMinusOneHasOrderTwo :
    (∀ x : QGQ8, orderOf x = 2 ↔ x = q8z) ∧ q13AtMostOneInvolution QGQ8 := by
  have unique : ∀ x : QGQ8, orderOf x = 2 ↔ x = q8z := by
    intro x
    constructor
    · intro h
      have square : x^2 = 1 := pow_orderOf_eq_one x |> fun w => by rwa [h] at w
      have ne : x ≠ 1 := fun r => by rw [r, orderOf_one] at h; contradiction
      exact (by decide : ∀ x : QGQ8, x^2 = 1 → x ≠ 1 → x = q8z) x square ne
    · rintro rfl
      exact orderOf_eq_prime (p := 2) (by decide) (by decide)
  exact ⟨unique, fun x y hx hy => ((unique x).mp hx).trans (((unique y).mp hy).symm)⟩

theorem exerciseQuaternionCentreQuotientThreeInvolutions :
    let i := _root_.QuotientGroup.mk' q8Centre q8i
    let j := _root_.QuotientGroup.mk' q8Centre q8j
    let k := _root_.QuotientGroup.mk' q8Centre q8k
    (∀ x : QGQ8 ⧸ q8Centre, orderOf x = 2 ↔ x = i ∨ x = j ∨ x = k) ∧
      i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ q13AtMostOneInvolution (QGQ8 ⧸ q8Centre) := by
  dsimp only
  let f := quotientGroupQuaternionCentreV4
  let i := _root_.QuotientGroup.mk' q8Centre q8i
  let j := _root_.QuotientGroup.mk' q8Centre q8j
  let k := _root_.QuotientGroup.mk' q8Centre q8k
  have fi : f i = qV1 := rfl
  have fj : f j = qV2 := rfl
  have fk : f k = qV1*qV2 := rfl
  have exactList (x : QGQ8 ⧸ q8Centre) :
      orderOf x = 2 ↔ x = i ∨ x = j ∨ x = k := by
    have h : orderOf (f x) = orderOf x := orderOf_injective f.toMonoidHom f.injective x
    rw [← h]
    constructor
    · intro ord
      have square : (f x)^2 = 1 := pow_orderOf_eq_one (f x) |> fun w => by rwa [ord] at w
      have ne : f x ≠ 1 := fun r => by rw [r, orderOf_one] at ord; contradiction
      rcases (by decide : ∀ y : QGV4, y^2 = 1 → y ≠ 1 → y = qV1 ∨ y = qV2 ∨ y = qV1*qV2)
        (f x) square ne with e | e | e
      · exact Or.inl (f.injective (e.trans fi.symm))
      · exact Or.inr (Or.inl (f.injective (e.trans fj.symm)))
      · exact Or.inr (Or.inr (f.injective (e.trans fk.symm)))
    · rintro (rfl | rfl | rfl)
      · rw [fi]; exact orderOf_eq_prime (p := 2) (by decide) (by decide)
      · rw [fj]; exact orderOf_eq_prime (p := 2) (by decide) (by decide)
      · rw [fk]; exact orderOf_eq_prime (p := 2) (by decide) (by decide)
  have ij : i ≠ j := fun r => (by decide : qV1 ≠ qV2) (fi.symm.trans ((congrArg f r).trans fj))
  have jk : j ≠ k := fun r => (by decide : qV2 ≠ qV1*qV2) (fj.symm.trans ((congrArg f r).trans fk))
  have ik : i ≠ k := fun r => (by decide : qV1 ≠ qV1*qV2) (fi.symm.trans ((congrArg f r).trans fk))
  exact ⟨exactList, ij, jk, ik, fun all => ij (all i j ((exactList i).mpr (Or.inl rfl))
    ((exactList j).mpr (Or.inr (Or.inl rfl))))⟩

end

section

open Subgroup

private abbrev Q12Free := FreeGroup (Fin 2)
private abbrev Q12Perm := Equiv.Perm (ℤ × ℤ)
private def q12a : Q12Free := FreeGroup.of 0
private def q12b : Q12Free := FreeGroup.of 1
private def q12FreeConj (n : ℤ) : Q12Free := q12b^n * q12a * q12b^(-n)

def q12FreeConjugates : Subgroup Q12Free := Subgroup.closure (Set.range q12FreeConj)

private def q12ShiftPerm (a : ℤ) : Q12Perm where
  toFun x := (x.1+a, x.2)
  invFun x := (x.1-a, x.2)
  left_inv x := by simp
  right_inv x := by simp

private def q12Shift : Multiplicative ℤ →* Q12Perm where
  toFun a := q12ShiftPerm a.toAdd
  map_one' := by ext x <;> simp [q12ShiftPerm]
  map_mul' a b := by
    ext x <;> simp [q12ShiftPerm, Equiv.Perm.mul_apply, add_left_comm, add_comm]

private def q12Twist : Q12Perm where
  toFun x := (x.1, x.2 + if x.1 = 0 then 1 else 0)
  invFun x := (x.1, x.2 - if x.1 = 0 then 1 else 0)
  left_inv x := by simp
  right_inv x := by simp

private def q12Action : Q12Free →* Q12Perm :=
  FreeGroup.lift fun i => if i = 0 then q12Twist else q12ShiftPerm 1

private theorem q12ShiftIntPower (n : ℤ) : (q12ShiftPerm 1)^n = q12ShiftPerm n := by
  change (q12Shift (Multiplicative.ofAdd 1))^n = q12Shift (Multiplicative.ofAdd n)
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change n • (1 : ℤ) = n
  exact zsmul_one n

private theorem q12ConjMovesExactlyItsCoordinate (n a b : ℤ) :
    q12Action (q12FreeConj n) (a,b) = (a,b + if a = n then 1 else 0) := by
  have hx : q12Action q12a = q12Twist := by simp [q12Action, q12a]
  have hy : q12Action q12b = q12ShiftPerm 1 := by simp [q12Action, q12b]
  rw [q12FreeConj, map_mul, map_mul, map_zpow, map_zpow, hx, hy, q12ShiftIntPower, q12ShiftIntPower]
  simp [Equiv.Perm.mul_apply, q12ShiftPerm, q12Twist, ← sub_eq_add_neg, sub_eq_zero]

private def q12FiniteCoordinatePermutations : Subgroup Q12Perm where
  carrier := {g | ∃ S : Finset ℤ, ∀ n : ℤ, n ∉ S → ∀ b : ℤ, g (n,b) = (n,b)}
  one_mem' := ⟨∅, fun _ _ _ => rfl⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨A, hA⟩ := hg
    obtain ⟨B, hB⟩ := hh
    refine ⟨A ∪ B, fun n hn b => ?_⟩
    rw [Equiv.Perm.mul_apply, hB n (fun mem => hn (Finset.mem_union.mpr (Or.inr mem))) b,
      hA n (fun mem => hn (Finset.mem_union.mpr (Or.inl mem))) b]
  inv_mem' := by
    intro g hg
    obtain ⟨S,hS⟩ := hg
    refine ⟨S, fun n hn b => ?_⟩
    apply g.injective
    simp [hS n hn b]

theorem exerciseFreeGroupTwoGenerators :
    Subgroup.closure ({q12a,q12b} : Set Q12Free) = ⊤ ∧ Group.FG Q12Free := by
  have e : ({q12a,q12b} : Set Q12Free) = Set.range (FreeGroup.of : Fin 2 → Q12Free) := by
    ext g
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨x,rfl⟩
      fin_cases x <;> simp [q12a,q12b]
  have c := e.symm ▸ FreeGroup.closure_range_of (Fin 2)
  exact ⟨c, Group.fg_iff.mpr ⟨_, c, Set.toFinite _⟩⟩

theorem exerciseFreeGroupConjugatesNotFinitelyGenerated : ¬ q12FreeConjugates.FG := by
  classical
  have finite : q12FreeConjugates ≤ q12FiniteCoordinatePermutations.comap q12Action := by
    apply (Subgroup.closure_le _).mpr
    rintro g ⟨n,rfl⟩
    change ∃ S : Finset ℤ, ∀ a : ℤ, a ∉ S → ∀ b : ℤ, q12Action (q12FreeConj n) (a,b) = (a,b)
    refine ⟨{n}, fun a na b => ?_⟩
    have ne : a ≠ n := fun e => na (Finset.mem_singleton.mpr e)
    simp [q12ConjMovesExactlyItsCoordinate, ne]
  intro fg
  obtain ⟨S, gen, hS⟩ := (Subgroup.fg_iff _).mp fg
  let T := hS.toFinset
  have m (g : T) : g.val ∈ q12FreeConjugates := gen ▸ Subgroup.subset_closure (hS.mem_toFinset.mp g.property)
  have support (g : T) : ∃ U : Finset ℤ, ∀ n : ℤ, n ∉ U → ∀ b : ℤ, q12Action g.val (n,b) = (n,b) :=
    finite (m g)
  choose U hU using support
  let union := (Finset.univ : Finset T).biUnion U
  obtain ⟨n, fresh⟩ := union.exists_notMem
  let stabilizer := (MulAction.stabilizer Q12Perm (n,(0 : ℤ))).comap q12Action
  have contains : q12FreeConjugates ≤ stabilizer := by
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    let x : T := ⟨g, hS.mem_toFinset.mpr hg⟩
    change q12Action x.val (n,0) = (n,0)
    apply hU x n _ 0
    intro mem
    exact fresh (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,mem⟩)
  have mem : q12FreeConj n ∈ q12FreeConjugates := Subgroup.subset_closure ⟨n,rfl⟩
  have contradictionAtN := contains mem
  change q12Action (q12FreeConj n) (n,0) = (n,0) at contradictionAtN
  simp [q12ConjMovesExactlyItsCoordinate] at contradictionAtN

end

section

open AddSubgroup

private abbrev Q14A := ZMod 4 × ZMod 2
private abbrev Q14Four := ZMod 2 × ZMod 2

private def q14NGen : Q14A := (2,0)
private def q14MGen : Q14A := (0,1)
private def q14LGen : Q14A := (2,1)

private def q14Line (x : Q14A) (twice : x + x = 0) : AddSubgroup Q14A :=
  AddSubgroup.ofSub ({0,x} : Finset Q14A) ⟨0, Finset.mem_insert_self _ _⟩ (by
    intro a ha b hb
    have neg : -x = x := neg_eq_of_add_eq_zero_left twice
    change a ∈ ({0,x} : Finset Q14A) at ha
    change b ∈ ({0,x} : Finset Q14A) at hb
    change a + -b ∈ ({0,x} : Finset Q14A)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [neg, twice])

private abbrev q14N := q14Line q14NGen (by decide)
private abbrev q14M := q14Line q14MGen (by decide)
private abbrev q14L := q14Line q14LGen (by decide)

private theorem q14LineZmultiples (x : Q14A) (twice : x+x = 0) :
    q14Line x twice = zmultiples x := by
  apply le_antisymm
  · intro y hy
    change y ∈ ({0,x} : Finset Q14A) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (zmultiples x).zero_mem
    · exact mem_zmultiples _
  · exact zmultiples_le.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem exerciseC4TimesC2OrderTwoSubgroups (H : AddSubgroup Q14A) :
    Nat.card H = 2 ↔ H = zmultiples q14NGen ∨ H = zmultiples q14MGen ∨ H = zmultiples q14LGen := by
  rw [← q14LineZmultiples q14NGen (by decide), ← q14LineZmultiples q14MGen (by decide),
    ← q14LineZmultiples q14LGen (by decide)]
  have size {x : Q14A} (twice : x+x = 0) (ne : x ≠ 0) : Nat.card (q14Line x twice) = 2 := by
    change Nat.card ({0,x} : Finset Q14A) = 2
    rw [Nat.card_eq_finsetCard, Finset.card_insert_of_notMem, Finset.card_singleton]
    exact fun m => ne (Finset.mem_singleton.mp m).symm
  constructor
  · intro two
    have neBot : H ≠ ⊥ := by
      intro e
      rw [e, AddSubgroup.card_bot] at two
      contradiction
    obtain ⟨x,hx,nz⟩ : ∃ x ∈ H, x ≠ 0 := by
      by_contra! h
      exact neBot (le_antisymm (fun y hy => AddSubgroup.mem_bot.mpr (h y hy)) bot_le)
    let y : H := ⟨x,hx⟩
    have hy : 2 • y = 0 := by
      have d := _root_.addOrderOf_dvd_natCard y
      rw [two] at d
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp d
    have hx2 : 2 • x = 0 := congrArg (fun z : H => z.val) hy
    have condition : ∀ x : Q14A, x ≠ 0 → 2 • x = 0 →
        x = q14NGen ∨ x = q14MGen ∨ x = q14LGen := by decide
    have eq (xx : Q14A) (twice : xx+xx = 0) (same : x = xx) : H = q14Line xx twice := by
      have inc : q14Line xx twice ≤ H := by
        rw [q14LineZmultiples]
        exact zmultiples_le.mpr (same ▸ hx)
      exact (AddSubgroup.eq_of_le_of_card_ge inc (by rw [two, size twice (same ▸ nz)])).symm
    rcases condition x nz hx2 with same | same | same
    · exact Or.inl (eq _ _ same)
    · exact Or.inr (Or.inl (eq _ _ same))
    · exact Or.inr (Or.inr (eq _ _ same))
  · rintro (rfl | rfl | rfl)
    · exact size _ (by decide)
    · exact size _ (by decide)
    · exact size _ (by decide)

private def q14ModTwo (x : ZMod 4) : ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x
private def q14Parity : Q14A →+ Q14Four where
  toFun x := (q14ModTwo x.1, x.2)
  map_zero' := by decide
  map_add' := by decide
private def q14EraseSecond : Q14A →+ ZMod 4 := AddMonoidHom.fst _ _
private def q14Twisted : Q14A →+ ZMod 4 where
  toFun x := x.1 + (if x.2 = 0 then 0 else 2)
  map_zero' := by decide
  map_add' := by decide

private theorem q14KernelN : q14N = q14Parity.ker := by
  ext x
  change x ∈ ({0,q14NGen} : Finset Q14A) ↔ q14Parity x = 0
  exact (by decide : ∀ x, x ∈ ({0,q14NGen} : Finset Q14A) ↔ q14Parity x = 0) x

private theorem q14KernelM : q14M = q14EraseSecond.ker := by
  ext x
  change x ∈ ({0,q14MGen} : Finset Q14A) ↔ q14EraseSecond x = 0
  exact (by decide : ∀ x, x ∈ ({0,q14MGen} : Finset Q14A) ↔ q14EraseSecond x = 0) x

private theorem q14KernelL : q14L = q14Twisted.ker := by
  ext x
  change x ∈ ({0,q14LGen} : Finset Q14A) ↔ q14Twisted x = 0
  exact (by decide : ∀ x, x ∈ ({0,q14LGen} : Finset Q14A) ↔ q14Twisted x = 0) x

noncomputable def exerciseC4TimesC2FirstQuotient : (Q14A ⧸ q14N) ≃+ Q14Four :=
  QuotientAddGroup.liftEquiv q14N (by decide : Function.Surjective q14Parity) q14KernelN

noncomputable def exerciseC4TimesC2SecondQuotient : (Q14A ⧸ q14M) ≃+ ZMod 4 :=
  QuotientAddGroup.liftEquiv q14M (by decide : Function.Surjective q14EraseSecond) q14KernelM

noncomputable def exerciseC4TimesC2ThirdQuotient : (Q14A ⧸ q14L) ≃+ ZMod 4 :=
  QuotientAddGroup.liftEquiv q14L (by decide : Function.Surjective q14Twisted) q14KernelL

theorem exerciseC4TimesC2QuotientOrderWitnesses :
    (∀ x : Q14A, 2 • x ∈ q14N) ∧
    (∀ k : ℤ, k • ((1,0) : Q14A) ∈ q14M ↔ (4 : ℤ) ∣ k) ∧
    (2 • ((1,0) : Q14A) ∉ q14L) ∧
    (4 • ((1,0) : Q14A) ∈ q14L) ∧
    addOrderOf ((↑((1,0) : Q14A)) : Q14A ⧸ q14M) = 4 ∧
    addOrderOf ((↑((1,0) : Q14A)) : Q14A ⧸ q14L) = 4 := by
  have two : ∀ x : Q14A, 2 • x ∈ q14N := by
    change ∀ x : Q14A, 2 • x ∈ ({0,q14NGen} : Finset Q14A)
    decide
  have second (k : ℤ) : k • ((1,0) : Q14A) ∈ q14M ↔ (4 : ℤ) ∣ k := by
    rw [q14KernelM, AddMonoidHom.mem_ker, map_zsmul]
    change k • (1 : ZMod 4) = 0 ↔ (4 : ℤ) ∣ k
    rw [zsmul_eq_mul, mul_one]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd k 4
  have third₂ : 2 • ((1,0) : Q14A) ∉ q14L := by
    change 2 • ((1,0) : Q14A) ∉ ({0,q14LGen} : Finset Q14A)
    decide
  have third₄ : 4 • ((1,0) : Q14A) ∈ q14L := by
    change 4 • ((1,0) : Q14A) ∈ ({0,q14LGen} : Finset Q14A)
    decide
  refine ⟨two, second, third₂, third₄, ?_, ?_⟩
  · rw [← addOrderOf_injective _ exerciseC4TimesC2SecondQuotient.injective]
    exact ZMod.addOrderOf_one 4
  · rw [← addOrderOf_injective _ exerciseC4TimesC2ThirdQuotient.injective]
    exact ZMod.addOrderOf_one 4

def q15Grid (m n : ℕ) : AddSubgroup (ℤ × ℤ) :=
  (zmultiples (m : ℤ)).prod (zmultiples (n : ℤ))

theorem exerciseIntegerGridGeneratedByAxes (m n : ℕ) :
    AddSubgroup.closure ({((m : ℤ),0), (0,(n : ℤ))} : Set (ℤ × ℤ)) = q15Grid m n := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change z = ((m : ℤ),0) ∨ z = (0,(n : ℤ)) at hz
    rcases hz with rfl | rfl
    · exact ⟨mem_zmultiples _, (zmultiples _).zero_mem⟩
    · exact ⟨(zmultiples _).zero_mem, mem_zmultiples _⟩
  · rintro ⟨a,b⟩ ⟨ma,mb⟩
    obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ma
    obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp mb
    let C := AddSubgroup.closure ({((m : ℤ),0), (0,(n : ℤ))} : Set (ℤ × ℤ))
    have ha : ((m : ℤ),0) ∈ C := AddSubgroup.subset_closure (by simp)
    have hb : (0,(n : ℤ)) ∈ C := AddSubgroup.subset_closure (by simp)
    simpa using C.add_mem (C.zsmul_mem ha i) (C.zsmul_mem hb j)

private def q15Residues (m n : ℕ) : (ℤ × ℤ) →+ (ZMod m × ZMod n) :=
  ((Int.castAddHom (ZMod m)).comp (AddMonoidHom.fst _ _)).prod
    ((Int.castAddHom (ZMod n)).comp (AddMonoidHom.snd _ _))

private theorem q15ResidueKernel (m n : ℕ) : q15Grid m n = (q15Residues m n).ker := by
  ext x
  change (x.1 ∈ zmultiples (m : ℤ) ∧ x.2 ∈ zmultiples (n : ℤ)) ↔
    ((x.1 : ZMod m), (x.2 : ZMod n)) = 0
  simp only [Int.mem_zmultiples_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem q15ResiduesSurjective (m n : ℕ) : Function.Surjective (q15Residues m n) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(a,b),rfl⟩

noncomputable def exerciseIntegerGridQuotient (m n : ℕ) :
    ((ℤ × ℤ) ⧸ q15Grid m n) ≃+ (ZMod m × ZMod n) :=
  QuotientAddGroup.liftEquiv _ (q15ResiduesSurjective m n) (q15ResidueKernel m n)

theorem exerciseIntegerGridCosetCriterion (m n : ℕ) (a b : ℤ × ℤ) :
    (↑a : (ℤ × ℤ) ⧸ q15Grid m n) = ↑b ↔ (m : ℤ) ∣ b.1-a.1 ∧ (n : ℤ) ∣ b.2-a.2 := by
  rw [QuotientAddGroup.eq]
  change ((-a.1+b.1) ∈ zmultiples (m : ℤ) ∧ (-a.2+b.2) ∈ zmultiples (n : ℤ)) ↔ _
  simp [Int.mem_zmultiples_iff, sub_eq_add_neg, add_comm]

theorem exerciseIntegerGridCosetHasUniqueRepresentative (m n : ℕ) [NeZero m] [NeZero n]
    (a : (ℤ × ℤ) ⧸ q15Grid m n) :
    ∃! k : Fin m × Fin n, (↑((k.1.val : ℤ), (k.2.val : ℤ)) : (ℤ × ℤ) ⧸ q15Grid m n) = a := by
  let f := exerciseIntegerGridQuotient m n
  let v := f a
  let k : Fin m × Fin n := (⟨v.1.val,v.1.val_lt⟩,⟨v.2.val,v.2.val_lt⟩)
  have fcast (l : Fin m × Fin n) : f (↑((l.1.val : ℤ),(l.2.val : ℤ))) =
      ((l.1.val : ZMod m),(l.2.val : ZMod n)) := by
    simp [f, exerciseIntegerGridQuotient, q15Residues, Int.castAddHom]
  refine ⟨k, f.injective ?_, ?_⟩
  · rw [fcast]
    exact Prod.ext v.1.natCast_zmod_val v.2.natCast_zmod_val
  · intro j hj
    have h := congrArg f hj
    rw [fcast] at h
    apply Prod.ext
    · apply Fin.ext
      have h₁ := congrArg (fun z : ZMod m × ZMod n => z.1.val) h
      rwa [ZMod.val_natCast_of_lt j.1.isLt] at h₁
    · apply Fin.ext
      have h₂ := congrArg (fun z : ZMod m × ZMod n => z.2.val) h
      rwa [ZMod.val_natCast_of_lt j.2.isLt] at h₂

noncomputable def exerciseIntegerGridSixCyclic :
    ((ℤ × ℤ) ⧸ q15Grid 2 3) ≃+ ZMod 6 :=
  (exerciseIntegerGridQuotient 2 3).trans (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm.toAddEquiv

theorem exerciseIntegerGridSixGeneratorPowers (k : ℤ) :
    k • ((1,1) : ℤ × ℤ) ∈ q15Grid 2 3 ↔ (6 : ℤ) ∣ k := by
  change (k • (1 : ℤ) ∈ zmultiples (2 : ℤ) ∧ k • (1 : ℤ) ∈ zmultiples (3 : ℤ)) ↔ _
  simp only [Int.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  change ((2 : ℤ) ∣ k ∧ (3 : ℤ) ∣ k) ↔ (6 : ℤ) ∣ k
  constructor
  · rintro ⟨d₂,d₃⟩
    have coprime : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
    exact coprime.mul_dvd d₂ d₃
  · intro h
    exact ⟨(by decide : (2 : ℤ) ∣ 6).trans h, (by decide : (3 : ℤ) ∣ 6).trans h⟩

theorem exerciseIntegerGridFourHasNoElementOrderFour :
    ∀ x : (ℤ × ℤ) ⧸ q15Grid 2 2, 2 • x = 0 := by
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (q15Grid 2 2) x
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change (2 • z.1 ∈ zmultiples (2 : ℤ)) ∧ (2 • z.2 ∈ zmultiples (2 : ℤ))
  simp [Int.mem_zmultiples_iff]

end

section

open DihedralGroup Subgroup

private def q16Reduction {d n : ℕ} (dv : d ∣ n) : DihedralGroup n →* DihedralGroup d where
  toFun
  | r i => r (ZMod.castHom dv (ZMod d) i)
  | sr i => sr (ZMod.castHom dv (ZMod d) i)
  map_one' := by
    change r (ZMod.castHom dv (ZMod d) 0) = 1
    rw [map_zero, r_zero]
  map_mul' := by
    rintro (a | a) (b | b) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub]

private theorem q16ReductionSurjects {d n : ℕ} (dv : d ∣ n) :
    Function.Surjective (q16Reduction dv) := by
  rintro (i | i)
  · obtain ⟨j,rfl⟩ := ZMod.castHom_surjective dv i
    exact ⟨r j,rfl⟩
  · obtain ⟨j,rfl⟩ := ZMod.castHom_surjective dv i
    exact ⟨sr j,rfl⟩

private theorem q16Kernel {d n : ℕ} (dv : d ∣ n) :
    zpowers (r (d : ZMod n)) = (q16Reduction dv).ker := by
  apply le_antisymm
  · apply zpowers_le.mpr
    change r (ZMod.castHom dv (ZMod d) (d : ZMod n)) = 1
    rw [map_natCast, ZMod.natCast_self, r_zero]
  · intro x hx
    cases x with
    | sr i => nomatch hx
    | r i =>
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
      change r (ZMod.castHom dv (ZMod d) (k : ZMod n)) = r 0 at hx
      rw [map_intCast] at hx
      have cast : (k : ZMod d) = 0 := DihedralGroup.r.inj hx
      obtain ⟨j,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k d).mp cast
      refine mem_zpowers_iff.mpr ⟨j, ?_⟩
      rw [r_zpow, Int.cast_mul, Int.cast_natCast]

private theorem q16RotationAsDivisor {n : ℕ} [NeZero n] (K : Subgroup (DihedralGroup n))
    (inside : K ≤ zpowers (r (1 : ZMod n))) :
    ∃ d : ℕ, d ∣ n ∧ K = zpowers (r (d : ZMod n)) := by
  obtain ⟨i, eq, _⟩ := Arche.Lessons.Cosets.NormalSubgroups.exerciseDihedralRotationSubgroupGeneratorChecks K inside
  let d := i.val.gcd n
  have dv : d ∣ n := Nat.gcd_dvd_right _ _
  refine ⟨d, dv, ?_⟩
  rw [eq, ← ZMod.natCast_zmod_val i, ← r_one_pow, ← r_one_pow, ← zpow_natCast, ← zpow_natCast,
    zpowers_eq_zpowers_iff', orderOf_r_one, Int.gcd_natCast_natCast,
    Int.gcd_natCast_natCast, Nat.gcd_eq_left dv]

theorem exerciseDihedralRotationNormalQuotient {n : ℕ} [NeZero n] (K : Subgroup (DihedralGroup n))
    (inside : K ≤ zpowers (r (1 : ZMod n))) :
    ∃ d : ℕ, d ∣ n ∧ K = zpowers (r (d : ZMod n)) ∧ Nat.card K = n / d ∧
    ∃ _normal : K.Normal, Nonempty ((DihedralGroup n ⧸ K) ≃* DihedralGroup d) := by
  obtain ⟨d,dv,h⟩ := q16RotationAsDivisor K inside
  have size : Nat.card K = n / d := by
    rw [h, Nat.card_zpowers]
    by_cases small : d < n
    · rw [orderOf_r, ZMod.val_natCast_of_lt small, Nat.gcd_eq_right dv]
    · have eq : d = n := le_antisymm (Nat.le_of_dvd (NeZero.pos n) dv) (by omega)
      subst d
      rw [ZMod.natCast_self, r_zero, orderOf_one, Nat.div_self (NeZero.pos n)]
  have equality : K = (q16Reduction dv).ker := h.trans (q16Kernel dv)
  let normal : K.Normal := Arche.Lessons.Cosets.NormalSubgroups.dihedralRotationSubgroupsNormalByGeneratorTest K inside
  exact ⟨d,dv,h,size,normal,⟨_root_.QuotientGroup.liftEquiv K (q16ReductionSurjects dv) equality⟩⟩

theorem exerciseDihedralQuotientRotationAndReflection {n d : ℕ} [NeZero n]
    (dv : d ∣ n) (K : Subgroup (DihedralGroup n)) [K.Normal]
    (h : K = zpowers (r (d : ZMod n))) :
    let rho := _root_.QuotientGroup.mk' K (r 1)
    let sigma := _root_.QuotientGroup.mk' K (sr 0)
    Nat.card (DihedralGroup n ⧸ K) = 2*d ∧ orderOf rho = d ∧ sigma^2 = 1 ∧
      sigma * rho * sigma⁻¹ = rho⁻¹ ∧ sigma ∉ zpowers rho ∧
      Subgroup.closure ({rho, sigma} : Set (DihedralGroup n ⧸ K)) = ⊤ := by
  let rho := _root_.QuotientGroup.mk' K (r 1)
  let sigma := _root_.QuotientGroup.mk' K (sr 0)
  let q := _root_.QuotientGroup.mk' K
  let f := _root_.QuotientGroup.liftEquiv K (q16ReductionSurjects dv) (h.trans (q16Kernel dv))
  have hr : f rho = r 1 := by
    change r (ZMod.castHom dv (ZMod d) 1) = r 1
    rw [map_one]
  have hs : f sigma = sr 0 := by
    change sr (ZMod.castHom dv (ZMod d) 0) = sr 0
    rw [map_zero]
  let : NeZero d := ⟨fun z => NeZero.ne n (by simpa [z] using dv)⟩
  refine ⟨(Nat.card_congr f.toEquiv).trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, DihedralGroup.card, mul_comm]
  · change orderOf rho = d
    calc
      orderOf rho = orderOf (f rho) := (orderOf_injective f.toMonoidHom f.injective rho).symm
      _ = d := by rw [hr, orderOf_r_one]
  · apply f.injective
    change f (sigma^2) = f 1
    rw [map_pow, hs, map_one, pow_two, sr_mul_sr, sub_self, r_zero]
  · apply f.injective
    change f (sigma * rho * sigma⁻¹) = f rho⁻¹
    rw [map_mul, map_mul, map_inv, map_inv, hr, hs]
    simp
  · intro mem
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp mem
    have e := congrArg f hk
    rw [map_zpow, hr, hs, r_one_zpow] at e
    contradiction
  · obtain ⟨_, _, src, _, _⟩ :=
      Arche.Lessons.Cosets.NormalSubgroups.exerciseDihedralRotationSubgroupGeneratorChecks
        (⊥ : Subgroup (DihedralGroup n)) bot_le
    have im := congrArg (fun T : Subgroup (DihedralGroup n) => T.map q) src
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective q (_root_.QuotientGroup.mk'_surjective K),
      Set.image_insert_eq, Set.image_singleton] at im
    exact im

private def q16D1ToTwo : DihedralGroup 1 →* Multiplicative (ZMod 2) where
  toFun
  | r _ => Multiplicative.ofAdd 0
  | sr _ => Multiplicative.ofAdd 1
  map_one' := by decide
  map_mul' := by decide

private def q16D2ToFour : DihedralGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
  | r i => Multiplicative.ofAdd (i,0)
  | sr i => Multiplicative.ofAdd (i,1)
  map_one' := by decide
  map_mul' := by decide

noncomputable def exerciseDihedralOrderTwoModel : DihedralGroup 1 ≃* Multiplicative (ZMod 2) :=
  MulEquiv.ofBijective q16D1ToTwo ⟨by decide, by decide⟩

noncomputable def exerciseDihedralOrderFourModel :
    DihedralGroup 2 ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  MulEquiv.ofBijective q16D2ToFour ⟨by decide, by decide⟩

end

section

open Subgroup
open scoped Pointwise

private def q20DownCarrier : Fin 5 → Finset QGV4 :=
  ![{1}, {1,qV1}, {1,qV2}, {1,qV1*qV2}, Finset.univ]

private def q20UpCarrier : Fin 5 → Finset QGD4 :=
  ![qDC, {1,qDR,qDR^2,qDR^3}, {1,qDR^2,qDS,qDR^2*qDS},
    {1,qDR^2,qDR*qDS,qDR^3*qDS}, Finset.univ]

private def q20Down (i : Fin 5) : Subgroup QGV4 :=
  Subgroup.ofDiv (q20DownCarrier i) ⟨1, (by decide : ∀ i, 1 ∈ q20DownCarrier i) i⟩
    ((by decide : ∀ i, ∀ a ∈ q20DownCarrier i, ∀ b ∈ q20DownCarrier i,
      a*b⁻¹ ∈ q20DownCarrier i) i)

private def q20Up (i : Fin 5) : Subgroup QGD4 :=
  Subgroup.ofDiv (q20UpCarrier i) ⟨1, (by decide : ∀ i, 1 ∈ q20UpCarrier i) i⟩
    ((by decide : ∀ i, ∀ a ∈ q20UpCarrier i, ∀ b ∈ q20UpCarrier i,
      a*b⁻¹ ∈ q20UpCarrier i) i)

private theorem q20DownExhaust (K : Subgroup QGV4) : ∃ i : Fin 5, K = q20Down i := by
  let S := (Set.toFinite (K : Set QGV4)).toFinset
  have Kset : (S : Set QGV4) = K := (Set.toFinite (K : Set QGV4)).coe_toFinset
  have one : (1 : QGV4) ∈ S := by
    change (1 : QGV4) ∈ (S : Set QGV4)
    rw [Kset]
    exact K.one_mem
  have closed (a : QGV4) (ha : a ∈ S) (b : QGV4) (hb : b ∈ S) : a*b ∈ S := by
    change a ∈ (S : Set QGV4) at ha
    change b ∈ (S : Set QGV4) at hb
    change a*b ∈ (S : Set QGV4)
    rw [Kset] at ha hb ⊢
    exact K.mul_mem ha hb
  have stable : S*S = S := by
    ext x
    rw [Finset.mem_mul]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact closed a ha b hb
    · intro hx
      exact ⟨1,one,x,hx,one_mul x⟩
  have cases : ∀ S : (Finset.univ : Finset QGV4).powerset, 1 ∈ S.val →
      S.val * S.val = S.val → ∃ i : Fin 5, S.val = q20DownCarrier i := by decide
  obtain ⟨i, e⟩ := cases ⟨S, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩ one stable
  exact ⟨i, SetLike.coe_injective (Kset.symm.trans (congrArg (fun T : Finset QGV4 => (T : Set QGV4)) e))⟩

private theorem q20LabelKernel : qDLabelHom.ker = qDCentre := by
  ext x
  exact (by decide : ∀ x : QGD4, qDLabel x = 1 ↔ x ∈ qDC) x

private theorem q20Pullback (i : Fin 5) : (q20Down i).comap qDLabelHom = q20Up i := by
  ext x
  exact (by decide : ∀ i : Fin 5, ∀ x : QGD4, qDLabel x ∈ q20DownCarrier i ↔ x ∈ q20UpCarrier i) i x

private theorem q20LabelSurjective : Function.Surjective qDLabelHom :=
  (by decide : ∀ y : QGV4, ∃ x : QGD4, qDLabel x = y)

theorem exerciseD4CentreQuotientSubgroupsExactlyFive (H : Subgroup QGD4) :
    qDCentre ≤ H ↔ ∃ i : Fin 5, H = q20Up i := by
  constructor
  · intro centre
    obtain ⟨i, eq⟩ := q20DownExhaust (H.map qDLabelHom)
    have same := congrArg (fun K : Subgroup QGV4 => K.comap qDLabelHom) eq
    rw [Subgroup.comap_map_eq_self (q20LabelKernel ▸ centre), q20Pullback] at same
    exact ⟨i, same⟩
  · rintro ⟨i,rfl⟩
    exact (by decide : ∀ i : Fin 5, qDC ⊆ q20UpCarrier i) i

private noncomputable def q20Bridge : (QGD4 ⧸ qDCentre) ≃* QGV4 :=
  _root_.QuotientGroup.liftEquiv qDCentre q20LabelSurjective q20LabelKernel.symm

private theorem q20BridgeOnRepresentatives :
    q20Bridge.toMonoidHom.comp (_root_.QuotientGroup.mk' qDCentre) = qDLabelHom := rfl

theorem exerciseD4CentreQuotientAllDownstairs (H : Subgroup (QGD4 ⧸ qDCentre)) :
    ∃ i : Fin 5, H.map q20Bridge.toMonoidHom = q20Down i :=
  q20DownExhaust _

theorem exerciseD4CentreQuotientCorrespondence (i : Fin 5) :
    ((q20Up i).map (_root_.QuotientGroup.mk' qDCentre)).map q20Bridge.toMonoidHom = q20Down i ∧
    q20Up i = (q20Down i).comap qDLabelHom ∧ Nat.card (q20Up i) = 2 * Nat.card (q20Down i) := by
  refine ⟨?_, (q20Pullback i).symm, ?_⟩
  · rw [Subgroup.map_map, q20BridgeOnRepresentatives, ← q20Pullback,
      Subgroup.map_comap_eq_self_of_surjective q20LabelSurjective]
  · change Nat.card (q20UpCarrier i) = 2 * Nat.card (q20DownCarrier i)
    rw [Nat.card_eq_finsetCard, Nat.card_eq_finsetCard]
    exact (by decide : ∀ i, (q20UpCarrier i).card = 2 * (q20DownCarrier i).card) i

end

section

open Subgroup

private abbrev Q17C2 := Multiplicative (ZMod 2)

private noncomputable def q17PrimeSizeTwo {G : Type*} [Group G]
    (two : Nat.card G = 2) : G ≃* Q17C2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact mulEquivOfPrimeCardEq two (by rw [Nat.card_eq_fintype_card]; decide)

private noncomputable def q17TrivialSubgroup {G : Type*} [Group G] :
    (G ⧸ (⊤ : Subgroup G)) ≃* (⊥ : Subgroup G) := by
  let : Subsingleton (G ⧸ (⊤ : Subgroup G)) := _root_.QuotientGroup.subsingleton_quotient_top
  exact MulEquiv.ofBijective (1 : (G ⧸ (⊤ : Subgroup G)) →* (⊥ : Subgroup G))
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨1, Subsingleton.elim _ x⟩⟩

private theorem q17D4Classifies (H : Subgroup QGD4) :
    H.Normal ↔ H = ⊥ ∨ ∃ i : Fin 5, H = q20Up i := by
  constructor
  · intro hn
    obtain ⟨S, carrier, rule⟩ := Arche.Lessons.Cosets.NormalSubgroups.exercise02DihedralFourNormal H
    have selected := rule.mp hn
    change S ∈ ({{1}, qDC, q20UpCarrier 1, q20UpCarrier 2, q20UpCarrier 3,
      Finset.univ} : Finset (Finset QGD4)) at selected
    have cover : S = {1} ∨ ∃ i : Fin 5, S = q20UpCarrier i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at selected
      rcases selected with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨0,rfl⟩
      · exact Or.inr ⟨1,rfl⟩
      · exact Or.inr ⟨2,rfl⟩
      · exact Or.inr ⟨3,rfl⟩
      · exact Or.inr ⟨4,rfl⟩
    rcases cover with e | ⟨i,e⟩
    · exact Or.inl (SetLike.coe_injective (carrier.trans (by rw [e]; simp)))
    · exact Or.inr ⟨i, SetLike.coe_injective (carrier.trans (congrArg (fun T : Finset QGD4 => (T : Set QGD4)) e))⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · infer_instance
    · constructor
      intro x hx g
      exact (by decide : ∀ i : Fin 5, ∀ x ∈ q20UpCarrier i, ∀ g : QGD4,
        g*x*g⁻¹ ∈ q20UpCarrier i) i x hx g

private def q17D4KleinLabel (a : QGV4) : QGD4 :=
  if a = 1 then 1 else if a = qV1 then qDR^2 else if a = qV2 then qDS else qDR^2*qDS

private noncomputable def q17D4KleinModel : QGV4 ≃* q20Up 2 := by
  let f : QGV4 →* q20Up 2 :=
    { toFun := fun a => ⟨q17D4KleinLabel a, (by decide : ∀ a, q17D4KleinLabel a ∈ q20UpCarrier 2) a⟩
      map_one' := Subtype.ext (by decide)
      map_mul' := fun a b => Subtype.ext ((by decide : ∀ a b,
        q17D4KleinLabel (a*b) = q17D4KleinLabel a * q17D4KleinLabel b) a b) }
  apply MulEquiv.ofBijective f
  refine ⟨fun a b e => (by decide : Function.Injective q17D4KleinLabel) (congrArg Subtype.val e), ?_⟩
  intro b
  obtain ⟨a,e⟩ := (by decide : ∀ b : QGD4, b ∈ q20UpCarrier 2 → ∃ a : QGV4, q17D4KleinLabel a = b)
    b.val b.property
  exact ⟨a, Subtype.ext e⟩

private theorem q17D4OrderTwoReflection : Nat.card (zpowers qDS) = 2 :=
  (Nat.card_zpowers _).trans (DihedralGroup.orderOf_sr 0)

theorem exerciseD4NormalQuotientsAndSubgroups (H : Subgroup QGD4) [normal : H.Normal] :
    (H = ⊥ ∨ ∃ i : Fin 5, H = q20Up i) ∧
    ∃ B : Subgroup QGD4, Nonempty ((QGD4 ⧸ H) ≃* B) := by
  have classified := (q17D4Classifies H).mp normal
  refine ⟨classified, ?_⟩
  rcases classified with rfl | ⟨i,rfl⟩
  · exact ⟨⊤, ⟨_root_.QuotientGroup.quotientBot.trans Subgroup.topEquiv.symm⟩⟩
  by_cases central : i = 0
  · subst i
    exact ⟨q20Up 2, ⟨q20Bridge.trans q17D4KleinModel⟩⟩
  by_cases all : i = 4
  · subst i
    have top : q20Up 4 = ⊤ := by ext x; exact ⟨fun _ => Subgroup.mem_top x, fun _ => Finset.mem_univ x⟩
    exact ⟨⊥, ⟨(_root_.QuotientGroup.quotientMulEquivOfEq top).trans q17TrivialSubgroup⟩⟩
  have four : Nat.card (q20Up i) = 4 := by
    change Nat.card (q20UpCarrier i) = 4
    rw [Nat.card_eq_finsetCard]
    exact (by decide : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 → (q20UpCarrier i).card = 4) i central all
  have ambient : Nat.card QGD4 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have prod := (q20Up i).index_mul_card
  rw [four, ambient, Subgroup.index_eq_card] at prod
  exact ⟨zpowers qDS, ⟨(q17PrimeSizeTwo (by omega)).trans (q17PrimeSizeTwo q17D4OrderTwoReflection).symm⟩⟩

private def q17Q8Carriers : Fin 6 → Finset QGQ8 :=
  ![{1}, q8N, q8Classes 0 ∪ q8Classes 1, q8Classes 0 ∪ q8Classes 2,
    q8Classes 0 ∪ q8Classes 3, Finset.univ]

private def q17Q8 (i : Fin 6) : Subgroup QGQ8 :=
  Subgroup.ofDiv (q17Q8Carriers i)
    ⟨1, (by decide : ∀ i : Fin 6, 1 ∈ q17Q8Carriers i) i⟩
    ((by decide : ∀ i : Fin 6, ∀ a ∈ q17Q8Carriers i, ∀ b ∈ q17Q8Carriers i,
      a*b⁻¹ ∈ q17Q8Carriers i) i)

open scoped Pointwise in
theorem exerciseQ8NormalSubgroupsAndQuotients (H : Subgroup QGQ8) :
    ∃ i : Fin 6, H = q17Q8 i ∧ H.Normal := by
  let S := (Set.toFinite (H : Set QGQ8)).toFinset
  have carrier : (S : Set QGQ8) = H := (Set.toFinite (H : Set QGQ8)).coe_toFinset
  have one : (1 : QGQ8) ∈ S := by change (1 : QGQ8) ∈ (S : Set QGQ8); rw [carrier]; exact H.one_mem
  have muls : S*S = S := by
    apply Finset.coe_injective
    rw [Finset.coe_mul, carrier]
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact H.mul_mem ha hb
    · intro hx
      exact ⟨1,H.one_mem,x,hx,one_mul x⟩
  have invs : S⁻¹ = S := by
    apply Finset.coe_injective
    rw [Finset.coe_inv, carrier]
    ext x
    exact H.inv_mem_iff
  have table := Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionNormalLists.2.2.2.2.2.1
  change ((Finset.univ : Finset QGQ8).powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S) =
    {{1}, q8N, {1,q8z,q8i,q8z*q8i}, {1,q8z,q8j,q8z*q8j}, {1,q8z,q8k,q8z*q8k}, Finset.univ} at table
  have candidate : S ∈ ((Finset.univ : Finset QGQ8).powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), one, le_of_eq muls, le_of_eq invs⟩
  rw [table] at candidate
  simp only [Finset.mem_insert, Finset.mem_singleton] at candidate
  have aux (i : Fin 6) (e : S = q17Q8Carriers i) : H = q17Q8 i :=
    SetLike.coe_injective (carrier.symm.trans (congrArg (fun T : Finset QGQ8 => (T : Set QGQ8)) e))
  have normal := Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal H
  rcases candidate with h | h | h | h | h | h
  · exact ⟨0, aux 0 h, normal⟩
  · exact ⟨1, aux 1 h, normal⟩
  · exact ⟨2, aux 2 (h.trans (by decide)), normal⟩
  · exact ⟨3, aux 3 (h.trans (by decide)), normal⟩
  · exact ⟨4, aux 4 (h.trans (by decide)), normal⟩
  · exact ⟨5, aux 5 h, normal⟩

theorem exerciseQ8QuotientModels (i : Fin 6) [normal : (q17Q8 i).Normal] :
    (i = 0 → Nonempty ((QGQ8 ⧸ q17Q8 i) ≃* QGQ8)) ∧
    (i = 1 → Nonempty ((QGQ8 ⧸ q17Q8 i) ≃* QGV4)) ∧
    (i ≠ 0 → i ≠ 1 → i ≠ 5 → Nonempty ((QGQ8 ⧸ q17Q8 i) ≃* Q17C2)) ∧
    (i = 5 → Nonempty ((QGQ8 ⧸ q17Q8 i) ≃* (⊥ : Subgroup QGQ8))) := by
  constructor
  · rintro rfl
    have e : q17Q8 0 = ⊥ := by ext x; simp [q17Q8, q17Q8Carriers, Subgroup.ofDiv]
    exact ⟨(_root_.QuotientGroup.quotientMulEquivOfEq e).trans _root_.QuotientGroup.quotientBot⟩
  constructor
  · rintro rfl
    exact ⟨quotientGroupQuaternionCentreV4⟩
  constructor
  · intro h0 h1 h5
    have size : Nat.card (q17Q8 i) = 4 := by
      change Nat.card (q17Q8Carriers i) = 4
      rw [Nat.card_eq_finsetCard]
      exact (by decide : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ 5 → (q17Q8Carriers i).card = 4) i h0 h1 h5
    have ambient : Nat.card QGQ8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
    have product := (q17Q8 i).index_mul_card
    rw [size, ambient, Subgroup.index_eq_card] at product
    exact ⟨q17PrimeSizeTwo (by omega)⟩
  · rintro rfl
    have e : q17Q8 5 = ⊤ := by ext x; simp [q17Q8, q17Q8Carriers, Subgroup.ofDiv]
    exact ⟨(_root_.QuotientGroup.quotientMulEquivOfEq e).trans q17TrivialSubgroup⟩

theorem exerciseCyclicTwelveSubgroupsAndQuotientOrders (H : AddSubgroup (ZMod 12)) :
    Nat.card H ∣ 12 ∧ (∀ K : AddSubgroup (ZMod 12), Nat.card K = Nat.card H → K = H) ∧
    Nat.card (ZMod 12 ⧸ H) = 12 / Nat.card H ∧ IsAddCyclic (ZMod 12 ⧸ H) := by
  have ambient : Nat.card (ZMod 12) = 12 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have dvd : Nat.card H ∣ 12 := ⟨H.index, by
    rw [mul_comm, H.index_mul_card, ambient]⟩
  have qcard : Nat.card (ZMod 12 ⧸ H) = 12 / Nat.card H := by
    change H.toSubgroup.index = _
    rw [H.toSubgroup.index_eq_card_div]
    change Nat.card (ZMod 12) / Nat.card H = _
    rw [ambient]
  exact ⟨dvd, fun K h => IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr h, qcard,
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)⟩

theorem exerciseCyclicTwelveEachDivisorOccurs {d : ℕ} (dv : d ∣ 12) :
    Nat.card (AddSubgroup.zmultiples ((12 / d : ℕ) : ZMod 12)) = d := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by decide : (12 : ℕ) ≠ 0),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd dv)]
  exact Nat.div_div_self dv (by decide)

noncomputable def exerciseCyclicTwelveQuotientModel (H : AddSubgroup (ZMod 12)) :
    (ZMod 12 ⧸ H) ≃+ ZMod (12 / Nat.card H) := by
  let e := (zmodAddCyclicAddEquiv (exerciseCyclicTwelveSubgroupsAndQuotientOrders H).2.2.2).symm
  exact e.trans (ZMod.ringEquivCongr (exerciseCyclicTwelveSubgroupsAndQuotientOrders H).2.2.1).toAddEquiv

private abbrev q17Stab := MulAction.stabilizer QGS4 (3 : Fin 4)
private abbrev q17FinEmbedding : Fin 3 ↪ Fin 4 := Fin.castSuccEmb

private noncomputable def q17StabModel : QGPerm3 ≃* q17Stab := by
  let f := Equiv.Perm.viaEmbeddingHom q17FinEmbedding
  have out : (3 : Fin 4) ∉ Set.range q17FinEmbedding := by decide
  have incl : ∀ p : QGPerm3, f p ∈ q17Stab := fun p =>
    Equiv.Perm.viaEmbedding_apply_of_notMem p _ _ out
  let lf : QGPerm3 →* q17Stab :=
    { toFun := fun p => ⟨f p, incl p⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun p q => Subtype.ext (f.map_mul p q) }
  have inj : Function.Injective lf := fun _ _ e =>
    Equiv.Perm.viaEmbeddingHom_injective q17FinEmbedding (congrArg Subtype.val e)
  have size : Nat.card QGS4 = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have small : Nat.card QGPerm3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have stabIdx : q17Stab.index = 4 := by
    rw [MulAction.index_stabilizer_of_transitive QGS4 (3 : Fin 4), Nat.card_fin]
  have stabCard : Nat.card q17Stab = 6 := by
    have c := q17Stab.index_mul_card
    rw [stabIdx, size] at c
    omega
  exact MulEquiv.ofBijective lf ((Nat.bijective_iff_injective_and_card lf).mpr ⟨inj, small.trans stabCard.symm⟩)

theorem exerciseS4NormalQuotientsAndSubgroups (H : Subgroup QGS4) [normal : H.Normal] :
    (H = ⊥ ∨ H = qVSub ∨ H = QGA4 ∨ H = ⊤) ∧
    ∃ B : Subgroup QGS4, Nonempty ((QGS4 ⧸ H) ≃* B) := by
  have classified : H = ⊥ ∨ H = qVSub ∨ H = QGA4 ∨ H = ⊤ :=
    (Arche.Lessons.Cosets.NormalSubgroups.symmetricFourNormalSubgroupsByClassSizes H).mp normal
  refine ⟨classified, ?_⟩
  rcases classified with rfl | rfl | rfl | rfl
  · exact ⟨⊤, ⟨_root_.QuotientGroup.quotientBot.trans Subgroup.topEquiv.symm⟩⟩
  · exact ⟨q17Stab, ⟨quotientGroupS4KleinIsomorphism.trans q17StabModel⟩⟩
  · have size : Nat.card (QGS4 ⧸ QGA4) = 2 := alternatingGroup.index_eq_two
    have transposition : Nat.card (zpowers qP12) = 2 :=
      (Nat.card_zpowers _).trans (orderOf_eq_prime (p := 2) (by decide) (by decide))
    exact ⟨zpowers qP12, ⟨(q17PrimeSizeTwo size).trans (q17PrimeSizeTwo transposition).symm⟩⟩
  · exact ⟨⊥, ⟨q17TrivialSubgroup⟩⟩

end

section

open AddSubgroup

abbrev qzGroup := AddCircle (1 : ℚ)

def qzSubgroup (n : ℕ) : AddSubgroup qzGroup :=
  zmultiples ((1 / (n : ℚ) : ℚ) : qzGroup)

private abbrev qzRep : ℚ →+ qzGroup := QuotientAddGroup.mk' (zmultiples (1 : ℚ))

private theorem qzRepresented (y : qzGroup) : ∃ a : ℚ, qzRep a = y :=
  QuotientAddGroup.mk'_surjective _ y

private theorem qzOrderOfGenerator {n : ℕ} (pos : 0 < n) :
    addOrderOf (qzRep (1 / (n : ℚ))) = n := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) pos

theorem exerciseRationalCircleMultiplesKernel {n : ℕ} (pos : 0 < n) (y : qzGroup) :
    n • y = 0 ↔ y ∈ qzSubgroup n := by
  constructor
  · intro hn
    obtain ⟨a, rfl⟩ := qzRepresented y
    have e : qzRep ((n : ℚ)*a) = 0 := by
      rw [← nsmul_eq_mul, map_nsmul]
      exact hn
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp e
    have ne : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have ac : a = (k : ℚ) / (n : ℚ) := by
      apply (eq_div_iff ne).mpr
      simpa only [zsmul_eq_mul, mul_one, mul_comm] using hk.symm
    apply AddSubgroup.mem_zmultiples_iff.mpr
    use k
    change k • qzRep (1 / (n : ℚ)) = qzRep a
    rw [← map_zsmul]
    congr 1
    rw [ac, zsmul_eq_mul]
    ring
  · intro mem
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    have an : n • qzRep (1 / (n : ℚ)) = 0 := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
      rw [qzOrderOfGenerator pos]
    let scale : qzGroup →+ qzGroup :=
      { toFun := fun x => n • x
        map_zero' := nsmul_zero _
        map_add' := fun x y => nsmul_add x y n }
    change scale (k • qzRep (1 / (n : ℚ))) = 0
    rw [map_zsmul, show scale (qzRep (1 / (n : ℚ))) = 0 from an, zsmul_zero]

theorem exerciseRationalCircleSubgroupOrder {n : ℕ} (pos : 0 < n) :
    Nat.card (qzSubgroup n) = n := (Nat.card_zmultiples _).trans (qzOrderOfGenerator pos)

theorem exerciseRationalCircleSubgroupList {n : ℕ} (pos : 0 < n) (y : qzGroup) :
    y ∈ qzSubgroup n ↔ ∃ k : ℕ, k < n ∧ y = qzRep ((k : ℚ) / (n : ℚ)) := by
  constructor
  · intro m
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp m
    let j := k % (n : ℤ)
    have jge : 0 ≤ j := Int.emod_nonneg _ (by exact_mod_cast pos.ne')
    have jlt : j < (n : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast pos)
    refine ⟨j.toNat, by omega, ?_⟩
    have split : k = (n : ℤ) * (k / n) + j := by
      dsimp [j]
      simpa only [add_comm] using (Int.emod_add_mul_ediv k n).symm
    have qzero : (n : ℤ) • qzRep (1 / (n : ℚ)) = 0 := by
      rw [natCast_zsmul]
      exact (exerciseRationalCircleMultiplesKernel pos _).mpr (AddSubgroup.mem_zmultiples _)
    rw [← hk]
    change k • qzRep (1 / (n : ℚ)) = _
    nth_rw 1 [split]
    rw [add_zsmul, mul_comm (n : ℤ), mul_zsmul, qzero, zsmul_zero, zero_add, ← map_zsmul]
    congr 1
    have cast : (j.toNat : ℚ) = (j : ℚ) := by exact_mod_cast Int.toNat_of_nonneg jge
    rw [zsmul_eq_mul, mul_one_div, cast]
  · rintro ⟨k, _, rfl⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), ?_⟩
    change (k : ℤ) • qzRep (1 / (n : ℚ)) = _
    rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_one_div]

theorem exerciseRationalCircleUniqueSubgroup {n : ℕ} (pos : 0 < n)
    (B : AddSubgroup qzGroup) (size : Nat.card B = n) : B = qzSubgroup n := by
  let : Finite (qzSubgroup n) := Nat.finite_of_card_ne_zero ((exerciseRationalCircleSubgroupOrder pos).trans_ne pos.ne')
  have inside : B ≤ qzSubgroup n := by
    intro x hx
    let y : B := ⟨x, hx⟩
    have annihilation : n • y = 0 := by
      rw [← size]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (_root_.addOrderOf_dvd_natCard y)
    apply (exerciseRationalCircleMultiplesKernel pos x).mp
    exact congrArg (fun z : B => z.val) annihilation
  exact AddSubgroup.eq_of_le_of_card_ge inside (by rw [size, exerciseRationalCircleSubgroupOrder pos])

private theorem qzMultiplesOnto {n : ℕ} (pos : 0 < n) (y : qzGroup) :
    ∃ x : qzGroup, n • x = y := by
  obtain ⟨a, rfl⟩ := qzRepresented y
  refine ⟨qzRep (a / n), ?_⟩
  rw [← map_nsmul, nsmul_eq_mul]
  congr 1
  have ne : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp

theorem exerciseRationalCircleFiniteIndexIsWhole (B : AddSubgroup qzGroup)
    (finite : B.index ≠ 0) : B = ⊤ := by
  let : Finite (qzGroup ⧸ B) := AddSubgroup.index_ne_zero_iff_finite.mp finite
  apply (AddSubgroup.eq_top_iff' B).mpr
  intro y
  let q := QuotientAddGroup.mk' B
  obtain ⟨x, rfl⟩ := qzMultiplesOnto (Nat.pos_of_ne_zero finite) y
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q (B.index • x) = 0
  rw [map_nsmul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (_root_.addOrderOf_dvd_natCard (q x))

private def qzScale (n : ℕ) : qzGroup →+ qzGroup :=
  { toFun := fun x => n • x
    map_zero' := nsmul_zero _
    map_add' := fun x y => nsmul_add x y n }

private def qzScaleOnQuotient {n : ℕ} (pos : 0 < n) : (qzGroup ⧸ qzSubgroup n) →+ qzGroup :=
  QuotientAddGroup.lift (qzSubgroup n) (qzScale n)
    (fun x mem => show n • x = 0 from (exerciseRationalCircleMultiplesKernel pos x).mpr mem)

private theorem qzScaleOnQuotientApply {n : ℕ} (pos : 0 < n) (x : qzGroup) :
    qzScaleOnQuotient pos (QuotientAddGroup.mk x) = n • x := rfl

noncomputable def exerciseRationalCircleQuotientIsSelf {n : ℕ} (pos : 0 < n) :
    (qzGroup ⧸ qzSubgroup n) ≃+ qzGroup :=
  AddEquiv.ofBijective (qzScaleOnQuotient pos) ⟨by
    intro a b eq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (qzSubgroup n) a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (qzSubgroup n) b
    change n • x = n • y at eq
    have rel := (exerciseRationalCircleMultiplesKernel pos (-x+y)).mp (by
      change qzScale n (-x+y) = 0
      rw [map_add, map_neg]
      change -(n • x) + n • y = 0
      rw [eq, neg_add_cancel])
    exact QuotientAddGroup.eq.mpr rel,
    fun y => by
      obtain ⟨x, hx⟩ := qzMultiplesOnto pos y
      exact ⟨QuotientAddGroup.mk x, hx⟩⟩

theorem exerciseRationalCircleSelfQuotientSubgroupNontrivial {n : ℕ} (hn : 2 ≤ n) :
    qzSubgroup n ≠ ⊥ := by
  intro bot
  have eq := exerciseRationalCircleSubgroupOrder (by omega : 0 < n)
  rw [bot, AddSubgroup.card_bot] at eq
  omega

theorem exerciseNoFiniteGroupIsomorphicToProperQuotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (equiv : (G ⧸ N) ≃* G) : N = ⊥ := by
  have card := Nat.card_congr equiv.toEquiv
  have c := N.index_mul_card
  rw [Subgroup.index_eq_card, card] at c
  apply Subgroup.card_eq_one.mp
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card G from Nat.card_pos)
  simpa only [mul_one] using c

end

section

private abbrev q19RealCircle := AddCircle (1 : ℝ)

private noncomputable def q19Phase : ℝ →+ Additive Circle where
  toFun x := Additive.ofMul (Circle.exp (2 * Real.pi * x))
  map_zero' := by
    change Circle.exp (2 * Real.pi * 0) = 1
    simp
  map_add' x y := by
    change Circle.exp (2 * Real.pi * (x+y)) =
      Circle.exp (2 * Real.pi * x) * Circle.exp (2 * Real.pi * y)
    rw [mul_add, Circle.exp_add]

private theorem q19PhaseZero (x : ℝ) :
    q19Phase x = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  change Circle.exp (2 * Real.pi * x) = 1 ↔ _
  rw [← Circle.exp_zero, Circle.exp_eq_exp, AddSubgroup.mem_zmultiples_iff]
  have period : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    apply mul_left_cancel₀ period
    simpa only [zero_add, mul_comm (m : ℝ) (2 * Real.pi)] using hm.symm
  · rintro ⟨m, rfl⟩
    exact ⟨m, by simp only [zero_add, zsmul_eq_mul, mul_one]; ring⟩

private noncomputable def q19RealPhase : q19RealCircle →+ Additive Circle :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) q19Phase
    (fun x mem => (q19PhaseZero x).mpr mem)

private theorem q19RealPhaseBijective : Function.Bijective q19RealPhase := by
  constructor
  · intro a b eq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) b
    change q19Phase x = q19Phase y at eq
    apply QuotientAddGroup.eq.mpr
    apply (q19PhaseZero _).mp
    rw [map_add, map_neg, eq, neg_add_cancel]
  · intro y
    have period : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine ⟨QuotientAddGroup.mk (Complex.arg y.toMul / (2 * Real.pi)), ?_⟩
    change Circle.exp (2 * Real.pi * (Complex.arg y.toMul / (2 * Real.pi))) = y.toMul
    rw [mul_div_cancel₀ _ period, Circle.exp_arg]

noncomputable def exerciseRealQuotientByIntegersIsCircle : q19RealCircle ≃+ Additive Circle :=
  AddEquiv.ofBijective q19RealPhase q19RealPhaseBijective

private noncomputable def q19NormToPositive : ℂˣ →* Units.posSubgroup ℝ where
  toFun z := ⟨Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero),
    norm_pos_iff.mpr z.ne_zero⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact norm_one
  map_mul' z w := by
    apply Subtype.ext
    apply Units.ext
    exact norm_mul (z : ℂ) (w : ℂ)

noncomputable def q19UnitCircle : Subgroup ℂˣ := q19NormToPositive.ker

theorem exerciseComplexUnitInCircleIffNormOne (z : ℂˣ) :
    z ∈ q19UnitCircle ↔ ‖(z : ℂ)‖ = 1 := by
  change q19NormToPositive z = 1 ↔ _
  exact ⟨congrArg (fun y : Units.posSubgroup ℝ => (y.val : ℝ)),
    fun eq => Subtype.ext (Units.ext eq)⟩

theorem exerciseComplexUnitCircleIsCircleImage :
    q19UnitCircle = Circle.toUnits.range := by
  ext z
  rw [exerciseComplexUnitInCircleIffNormOne]
  constructor
  · intro nz
    let x : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr nz⟩
    exact ⟨x, Units.ext rfl⟩
  · rintro ⟨w, rfl⟩
    exact w.norm_coe

private noncomputable def q19QuotientNorm : (ℂˣ ⧸ q19UnitCircle) →* Units.posSubgroup ℝ :=
  _root_.QuotientGroup.lift q19UnitCircle q19NormToPositive le_rfl

private theorem q19NormBijective : Function.Bijective q19QuotientNorm := by
  constructor
  · intro a b eq
    obtain ⟨z, rfl⟩ := _root_.QuotientGroup.mk'_surjective q19UnitCircle a
    obtain ⟨w, rfl⟩ := _root_.QuotientGroup.mk'_surjective q19UnitCircle b
    apply _root_.QuotientGroup.eq.mpr
    change q19NormToPositive (z⁻¹*w) = 1
    change q19NormToPositive z = q19NormToPositive w at eq
    rw [map_mul, map_inv, eq, inv_mul_cancel]
  · intro y
    have yp : 0 < (y.val : ℝ) := y.property
    let z : ℂˣ := Units.mk0 ((y.val : ℝ) : ℂ) (by exact_mod_cast yp.ne')
    refine ⟨_root_.QuotientGroup.mk z, ?_⟩
    change q19NormToPositive z = y
    apply Subtype.ext
    apply Units.ext
    change ‖((y.val : ℝ) : ℂ)‖ = (y.val : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos yp]

noncomputable def exerciseComplexQuotientByCircleIsPositive :
    (ℂˣ ⧸ q19UnitCircle) ≃* Units.posSubgroup ℝ :=
  MulEquiv.ofBijective q19QuotientNorm q19NormBijective

end

section

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private def q21IdentityBlock (P : Setoid G)
    (right : ∀ {a a' : G}, P.r a a' → ∀ b : G, P.r (a*b) (a'*b)) : Subgroup G where
  carrier := {a | P.r a 1}
  one_mem' := P.refl 1
  mul_mem' := by
    intro h k hh hk
    exact P.trans (by simpa only [one_mul] using right hh k) hk
  inv_mem' := by
    intro h hh
    exact P.symm (by simpa only [mul_inv_cancel, one_mul] using right hh h⁻¹)

theorem exerciseRightCompatibleBlocksAreRightCosets (P : Setoid G)
    (right : ∀ {a a' : G}, P.r a a' → ∀ b : G, P.r (a*b) (a'*b)) (g : G) :
    {x | P.r x g} = op g • (q21IdentityBlock P right : Set G) := by
  ext x
  have member : P.r x g ↔ x*g⁻¹ ∈ q21IdentityBlock P right := by
    constructor
    · intro h
      change P.r (x*g⁻¹) 1
      simpa only [mul_inv_cancel] using right h g⁻¹
    · intro h
      change P.r (x*g⁻¹) 1 at h
      simpa only [inv_mul_cancel_right, one_mul] using right h g
  change P.r x g ↔ x ∈ (fun h => h*g) '' (q21IdentityBlock P right : Set G)
  rw [member]
  constructor
  · intro h
    exact ⟨x*g⁻¹, h, inv_mul_cancel_right _ _⟩
  · rintro ⟨h, hg, rfl⟩
    rwa [mul_inv_cancel_right]

theorem exerciseRightCosetsAreRightCompatible (H : Subgroup G)
    {a a' : G} (same : op a • (H : Set G) = op a' • (H : Set G)) (b : G) :
    op (a*b) • (H : Set G) = op (a'*b) • (H : Set G) := by
  have e := congrArg (fun S : Set G => op b • S) same
  simpa only [smul_smul, ← op_mul] using e

theorem exerciseBothSidesEquivalentToCompatibility (P : Setoid G) :
    (∀ {a a' b b' : G}, P.r a a' → P.r b b' → P.r (a*b) (a'*b')) ↔
      (∀ {a a' : G}, P.r a a' → ∀ b : G, P.r (a*b) (a'*b)) ∧
        (∀ {b b' : G}, P.r b b' → ∀ a : G, P.r (a*b) (a*b')) := by
  constructor
  · intro both
    exact ⟨fun h b => both h (P.refl b), fun h a => both (P.refl a) h⟩
  · rintro ⟨right, left⟩ a a' b b' ha hb
    exact P.trans (right ha b) (left hb a')

private abbrev Q21S3 := Equiv.Perm (Fin 3)
private def q21h : Q21S3 := Equiv.swap 0 1
private def q21g : Q21S3 := Equiv.swap 0 2
private def q21b : Q21S3 := Equiv.swap 1 2
private def q21c : Q21S3 := List.formPerm [0,1,2]
private def q21H : Finset Q21S3 := {1, q21h}

theorem exerciseS3RightCosetPartitionFailsOnTheLeft :
    (1 : Q21S3) * q21h⁻¹ ∈ q21H ∧
    q21g * (q21g * q21h)⁻¹ ∉ q21H ∧ q21g * q21h = q21c ∧
    q21H.image (· * q21g) = {q21g, q21c⁻¹} ∧
    q21H.image (· * q21b) = {q21b, q21c} ∧
    q21c ∈ q21H.image (· * q21b) ∧ q21c ∉ q21H.image (· * q21g) := by
  decide

theorem exerciseNormalOfCoprimeIndexUniqueByQuotientOrders (N : Subgroup G) [N.Normal]
    [Finite N] (idx : N.index ≠ 0) (coprime : Nat.Coprime (Nat.card N) N.index)
    (H : Subgroup G) (size : Nat.card H = Nat.card N) : H = N := by
  let : Finite (G ⧸ N) := Subgroup.index_ne_zero_iff_finite.mp idx
  have incl : H ≤ N := by
    intro h hh
    let x : H := ⟨h, hh⟩
    let q := _root_.QuotientGroup.mk' N
    have d₁ : orderOf (q h) ∣ orderOf h := orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow, pow_orderOf_eq_one, map_one])
    have d₂ : orderOf h ∣ Nat.card N := by
      have orders : orderOf h = orderOf x := orderOf_injective H.subtype H.subtype_injective x
      rw [← size, orders]
      exact _root_.orderOf_dvd_natCard x
    have d₃ : orderOf (q h) ∣ N.index := _root_.orderOf_dvd_natCard _
    have one : orderOf (q h) = 1 := Nat.dvd_one.mp (coprime.gcd_eq_one ▸ Nat.dvd_gcd (d₁.trans d₂) d₃)
    exact (_root_.QuotientGroup.eq_one_iff h).mp (orderOf_eq_one_iff.mp one)
  exact Subgroup.eq_of_le_of_card_ge incl size.ge

end

section

private def q23Relation (m p a b : ℕ) : Prop :=
  a = b ∨ (m ≤ a ∧ m ≤ b ∧ a ≡ b [MOD p])

private def q23Setoid (m p : ℕ) : Setoid ℕ where
  r := q23Relation m p
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨a,b,c⟩ => Or.inr ⟨b,a,c.symm⟩),
    fun h k => by
      rcases h with rfl | ⟨a,b,ab⟩
      · exact k
      · rcases k with rfl | ⟨_,c,bc⟩
        · exact Or.inr ⟨a,b,ab⟩
        · exact Or.inr ⟨a,c,ab.trans bc⟩⟩

private def q23Compatible (P : Setoid ℕ) : Prop :=
  ∀ {a a' b b' : ℕ}, P.r a a' → P.r b b' → P.r (a+b) (a'+b')

theorem exerciseNaturalTailResidueCompatible (m p : ℕ) :
    q23Compatible (q23Setoid m p) := by
  intro a a' b b' ha hb
  rcases ha with rfl | ⟨lo,lo',same⟩
  · rcases hb with rfl | ⟨bmin,b'min,eq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega, (Nat.ModEq.refl a).add eq⟩
  · have other : b ≡ b' [MOD p] := hb.elim (fun e => e ▸ Nat.ModEq.refl _) (fun h => h.2.2)
    exact Or.inr ⟨by omega, by omega, same.add other⟩

theorem exerciseClassifyNaturalCompatiblePartitions (P : Setoid ℕ) (compatible : q23Compatible P) :
    (∀ a b : ℕ, P.r a b ↔ a = b) ∨ ∃ m p : ℕ, 0 < p ∧ ∀ a b, P.r a b ↔ q23Relation m p a b := by
  classical
  by_cases hasPair : ∃ a b : ℕ, a < b ∧ P.r a b
  · right
    let m := Nat.find hasPair
    have least {a b : ℕ} (lt : a < b) (rel : P.r a b) : m ≤ a :=
      Nat.find_min' hasPair ⟨b, lt, rel⟩
    have positiveGap : ∃ q : ℕ, 0 < q ∧ P.r m (m+q) := by
      obtain ⟨b, mb, same⟩ := Nat.find_spec hasPair
      exact ⟨b-m, by omega, (show b = m+(b-m) by omega) ▸ same⟩
    let p := Nat.find positiveGap
    have positive : 0 < p := (Nat.find_spec positiveGap).1
    have first : P.r m (m+p) := (Nat.find_spec positiveGap).2
    have jump (i : ℕ) (start : m ≤ i) : P.r i (i+p) := by
      have h := compatible first (P.refl (i-m))
      rwa [show m + (i-m) = i by omega, show m+p+(i-m)=i+p by omega] at h
    have jumps (i : ℕ) (start : m ≤ i) (j : ℕ) : P.r i (i+j*p) := by
      induction j with
      | zero => simpa only [zero_mul, add_zero] using P.refl i
      | succ j ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact P.trans ih (jump (i+j*p) (by omega))
    have sameResidue {a b : ℕ} (ha : m ≤ a) (hb : m ≤ b)
        (eq : a ≡ b [MOD p]) : P.r a b := by
      wlog order : a ≤ b generalizing a b
      · exact P.symm (this hb ha eq.symm (by omega))
      obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' order).mp eq
      have e : b = a + j*p := by rw [Nat.mul_comm j p]; omega
      exact e.symm ▸ jumps a ha j
    have onlyResidue {a b : ℕ} (order : a < b) (rel : P.r a b) :
        a ≡ b [MOD p] := by
      have start : m ≤ a := least order rel
      let q := b-a
      let t := m+a*p-a
      have le : a ≤ m+a*p := by
        have h : a*1 ≤ a*p := Nat.mul_le_mul_left _ positive
        omega
      have ae : a+t = m+a*p := by dsimp [t]; omega
      have be : b+t = m+q%p+(a+q/p)*p := by
        have div : q%p + p*(q/p) = q := Nat.mod_add_div q p
        rw [Nat.add_mul, Nat.mul_comm (q/p) p]
        dsimp only [t, q] at div ⊢
        omega
      have shift : P.r (a+t) (b+t) := compatible rel (P.refl t)
      have left : P.r m (a+t) := ae ▸ jumps m le_rfl a
      have right : P.r (m+q%p) (b+t) := be ▸ jumps (m+q%p) (by omega) (a+q/p)
      have remainder : P.r m (m+q%p) := P.trans (P.trans left shift) (P.symm right)
      have modZero : q%p = 0 := by
        by_contra nz
        have bound := Nat.find_min' positiveGap ⟨Nat.pos_of_ne_zero nz, remainder⟩
        exact (Nat.not_lt_of_ge bound) (Nat.mod_lt q positive)
      exact (Nat.modEq_iff_dvd' order.le).mpr (Nat.dvd_of_mod_eq_zero modZero)
    refine ⟨m, p, positive, ?_⟩
    intro a b
    constructor
    · intro rel
      rcases lt_trichotomy a b with order | rfl | order
      · exact Or.inr ⟨least order rel, (least order rel).trans order.le, onlyResidue order rel⟩
      · exact Or.inl rfl
      · have rev := P.symm rel
        exact Or.inr ⟨(least order rev).trans order.le, least order rev, (onlyResidue order rev).symm⟩
    · rintro (rfl | ⟨ha,hb,eq⟩)
      · exact P.refl a
      · exact sameResidue ha hb eq
  · left
    intro a b
    constructor
    · intro rel
      rcases lt_trichotomy a b with ord | e | ord
      · exact (hasPair ⟨a,b,ord,rel⟩).elim
      · exact e
      · exact (hasPair ⟨b,a,ord,P.symm rel⟩).elim
    · rintro rfl
      exact P.refl a

theorem exerciseNaturalTailComparisonWithIntegerCosets (p a b : ℕ) :
    ((b : ℤ) - a ∈ AddSubgroup.zmultiples (p : ℤ) ↔ a ≡ b [MOD p]) ∧
    q23Relation 0 p a b = (a ≡ b [MOD p]) := by
  refine ⟨Int.mem_zmultiples_iff.trans Nat.modEq_iff_dvd.symm, propext ?_⟩
  constructor
  · rintro (rfl | ⟨_,_,h⟩)
    · exact Nat.ModEq.refl _
    · exact h
  · exact fun h => Or.inr ⟨Nat.zero_le _, Nat.zero_le _, h⟩

theorem exerciseNaturalTailBlockZeroAndFailureToRestrict {m p : ℕ}
    (positiveM : 0 < m) (positiveP : 0 < p) :
    (∀ a : ℕ, q23Relation m p a 0 ↔ a = 0) ∧
    ¬ ∃ d : ℕ, ∀ a b : ℕ, q23Relation m p a b ↔
      (b : ℤ) - a ∈ AddSubgroup.zmultiples (d : ℤ) := by
  have zeroSingleton (a : ℕ) : q23Relation m p a 0 ↔ a = 0 := by
    refine ⟨fun h => h.elim id (fun ⟨_,hm,_⟩ => by omega), Or.inl⟩
  refine ⟨zeroSingleton, ?_⟩
  rintro ⟨d,h⟩
  have initial : q23Relation m p m (m+p) := Or.inr ⟨le_rfl, by omega,
    (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)⟩
  have hdiv := Int.mem_zmultiples_iff.mp ((h m (m+p)).mp initial)
  have pd : (d : ℤ) ∣ (p : ℤ) := by
    simpa only [Nat.cast_add, add_sub_cancel_left] using hdiv
  have moved : q23Relation m p 0 p := (h 0 p).mpr (Int.mem_zmultiples_iff.mpr (by simpa using pd))
  have pZero := (zeroSingleton p).mp ((q23Setoid m p).symm moved)
  omega

end

end Arche.Lessons.Cosets.QuotientGroup
