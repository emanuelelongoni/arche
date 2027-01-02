import Arche.Lessons.Next.N9Corners.SharedB
import Arche.Lessons.First.W2Structures.Signatures
import Arche.Lessons.First.W2Structures.Subdirect
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The square and the quaternions

Atom: `alg.corners.eg-square-quaternions`. The group `D` is `DihedralGroup 4`, with the rotations
`r k` and the reflections `sr k`. The group `Q` is `QuaternionGroup 2`, with `i = a 1`, `j = xa 0`
and `-1 = a 2`. -/

namespace Arche.Lessons.Next.N9Corners.SquareQuaternions
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.First.W2Structures.Basic Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Structures.OneClass (eqCong)
open Arche.Lessons.First.W2Structures.Subdirect
open SharedB
universe x

abbrev D := DihedralGroup 4
abbrev Q := QuaternionGroup 2
/-- The cyclic group of order `4`, with the generator `t`. -/
abbrev T := Multiplicative (ZMod 4)
def t : T := Multiplicative.ofAdd 1

/-! ## Laws of groups -/

/-- A homomorphism of groups, as a homomorphism of algebras. -/
def hom {G H : Type} [Group G] [Group H] (f : G →* H) : Hom (groupAlg G) (groupAlg H) where
  toFun := f
  map_op
    | .mul, _ => f.map_mul _ _
    | .inv, _ => f.map_inv _
    | .one, _ => f.map_one

/-- Laws pass to subgroups. -/
lemma holds_sub' {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Injective f)
    {X : Type x} {p q : Term groupSig X} (h : Holds (groupAlg H) p q) : Holds (groupAlg G) p q :=
  holds_of_separated (I := Unit) (fun _ => hom f) (fun _ _ e => hf (e ())) fun _ => h

/-- The laws of `G` hold in `T`, in `G × T`, in the quotient, and in a subgroup of the quotient. -/
lemma laws_pass {G H : Type} [Group G] [Group H] (ψ : T →* G) (hψ : Function.Injective ψ)
    (N : Subgroup (G × T)) [N.Normal] (φ : H →* (G × T) ⧸ N) (hφ : Function.Injective φ)
    {X : Type x} {p q : Term groupSig X} (h : Holds (groupAlg G) p q) :
    Holds (groupAlg H) p q := by
  have hT : Holds (groupAlg T) p q := holds_sub' ψ hψ h
  have hP : Holds (groupAlg (G × T)) p q := by
    refine holds_of_separated (I := Bool) (A := fun b => bif b then groupAlg G else groupAlg T)
      (fun | true => hom (MonoidHom.fst G T) | false => hom (MonoidHom.snd G T))
      (fun a b e => Prod.ext (e true) (e false)) ?_
    rintro (_ | _)
    · exact hT
    · exact h
  exact holds_sub' φ hφ (holds_image (hom (QuotientGroup.mk' N)) (QuotientGroup.mk'_surjective N) hP)

/-! ## The two quotients -/

/-- `(-1, t²)` in `Q × T`. -/
def zQ : Q × T := (.a 2, t ^ 2)
/-- `(ρ², t²)` in `D × T`. -/
def zD : D × T := (.r 2, t ^ 2)

lemma zQ_central : ∀ g, g * zQ = zQ * g := by decide
lemma zD_central : ∀ g, g * zD = zD * g := by decide

lemma normal_of_central {G : Type} [Group G] {z : G} (h : ∀ g, g * z = z * g) :
    (Subgroup.zpowers z).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  rw [((show Commute g z from h g).zpow_right k).eq, mul_inv_cancel_right]
  exact hn

instance : (Subgroup.zpowers zQ).Normal := normal_of_central zQ_central
instance : (Subgroup.zpowers zD).Normal := normal_of_central zD_central

lemma mem_two {G : Type} [Group G] {z : G} (h : z * z = 1) (g : G) :
    g ∈ Subgroup.zpowers z ↔ g = 1 ∨ g = z := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have h2 : z ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact .inl (by rw [zpow_mul, h2, one_zpow])
    · exact .inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers g

abbrev P := (Q × T) ⧸ Subgroup.zpowers zQ
abbrev P' := (D × T) ⧸ Subgroup.zpowers zD

/-- The classes of `i`, `j`, `-1` and `t` in `P`. -/
def pi : P := QuotientGroup.mk (.a 1, 1)
def pj : P := QuotientGroup.mk (.xa 0, 1)
def pneg : P := QuotientGroup.mk (.a 2, 1)
def pt : P := QuotientGroup.mk (1, t)

/-- The classes of `ρ`, `σ` and `t` in `P'`. -/
def pr : P' := QuotientGroup.mk (.r 1, 1)
def ps : P' := QuotientGroup.mk (.sr 0, 1)
def pt' : P' := QuotientGroup.mk (1, t)

lemma eq_P {a b : Q × T} : (QuotientGroup.mk a : P) = QuotientGroup.mk b ↔
    a⁻¹ * b = 1 ∨ a⁻¹ * b = zQ := QuotientGroup.eq.trans (mem_two (by decide) _)
lemma eq_P' {a b : D × T} : (QuotientGroup.mk a : P') = QuotientGroup.mk b ↔
    a⁻¹ * b = 1 ∨ a⁻¹ * b = zD := QuotientGroup.eq.trans (mem_two (by decide) _)

/-- In `P`: `t² = -1`, `t` is central, `(it)² = i²t² = 1`, `(it)j(it)⁻¹ = iji⁻¹ = -j = j⁻¹`. -/
lemma relations_P : pt ^ 2 = pneg ∧ (∀ p : P, pt * p = p * pt) ∧ (pi * pt) ^ 2 = pi ^ 2 * pt ^ 2 ∧
    pi ^ 2 * pt ^ 2 = 1 ∧ (pi * pt) * pj * (pi * pt)⁻¹ = pi * pj * pi⁻¹ ∧
    pi * pj * pi⁻¹ = pneg * pj ∧ pneg * pj = pj⁻¹ := by
  have ht (p : P) : pt * p = p * pt := by
    induction p using QuotientGroup.induction_on with
    | H p => exact congrArg QuotientGroup.mk ((by decide : ∀ p : Q × T, (1, t) * p = p * (1, t)) p)
  refine ⟨eq_P.mpr (by decide), ht, (show Commute pi pt from (ht pi).symm).mul_pow 2,
    eq_P.mpr (by decide), eq_P.mpr (by decide), eq_P.mpr (by decide), eq_P.mpr (by decide)⟩

/-- In `P'`: `(σt)² = t² = ρ²` and `(σt)ρ(σt)⁻¹ = ρ⁻¹`. -/
lemma relations_P' : (ps * pt') ^ 2 = pt' ^ 2 ∧ pt' ^ 2 = pr ^ 2 ∧
    (ps * pt') * pr * (ps * pt')⁻¹ = pr⁻¹ :=
  ⟨eq_P'.mpr (by decide), eq_P'.mpr (by decide), eq_P'.mpr (by decide)⟩

/-- The map `D → P` with `ρ^k ↦ j^k` and `σρ^k ↦ (it)j^k`, on representatives. -/
def toP : D → Q × T
  | .r k => (.xa 0, 1) ^ k.val
  | .sr k => ((.a 1, 1) * (1, t)) * (.xa 0, 1) ^ k.val

/-- The map `Q → P'` with `i^k ↦ ρ^k` and `j i^k ↦ (σt)ρ^k`, on representatives. -/
def toP' : Q → D × T
  | .a k => (.r 1, 1) ^ k.val
  | .xa k => ((.sr 0, 1) * (1, t)) * (.r 1, 1) ^ k.val

/-- `D → P` is a homomorphism because of the relations between `it` and `j`. -/
def φ : D →* P := MonoidHom.mk' (fun g => QuotientGroup.mk (toP g)) fun g h =>
  eq_P.mpr ((by decide : ∀ g h : D, (toP (g * h))⁻¹ * (toP g * toP h) = 1 ∨
    (toP (g * h))⁻¹ * (toP g * toP h) = zQ) g h)

def φ' : Q →* P' := MonoidHom.mk' (fun g => QuotientGroup.mk (toP' g)) fun g h =>
  eq_P'.mpr ((by decide : ∀ g h : Q, (toP' (g * h))⁻¹ * (toP' g * toP' h) = 1 ∨
    (toP' (g * h))⁻¹ * (toP' g * toP' h) = zD) g h)

lemma φ_injective : Function.Injective φ := fun g h e =>
  (by decide : ∀ g h : D, ((toP g)⁻¹ * toP h = 1 ∨ (toP g)⁻¹ * toP h = zQ) → g = h) g h
    (eq_P.mp e)

lemma φ'_injective : Function.Injective φ' := fun g h e =>
  (by decide : ∀ g h : Q, ((toP' g)⁻¹ * toP' h = 1 ∨ (toP' g)⁻¹ * toP' h = zD) → g = h) g h
    (eq_P'.mp e)

/-- `it` and `j` generate the image of `D`. -/
lemma φ_range : φ.range = Subgroup.closure {pi * pt, pj} := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have h1 : pi * pt ∈ Subgroup.closure {pi * pt, pj} := Subgroup.subset_closure (.inl rfl)
    have h2 : pj ∈ Subgroup.closure {pi * pt, pj} := Subgroup.subset_closure (.inr rfl)
    rcases g with k | k
    · exact pow_mem h2 k.val
    · exact mul_mem h1 (pow_mem h2 k.val)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨.sr 0, eq_P.mpr (by decide)⟩
    · exact ⟨.r 1, eq_P.mpr (by decide)⟩

/-- `σt` and `ρ` generate the image of `Q`. -/
lemma φ'_range : φ'.range = Subgroup.closure {ps * pt', pr} := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    have h1 : ps * pt' ∈ Subgroup.closure {ps * pt', pr} := Subgroup.subset_closure (.inl rfl)
    have h2 : pr ∈ Subgroup.closure {ps * pt', pr} := Subgroup.subset_closure (.inr rfl)
    rcases g with k | k
    · exact pow_mem h2 k.val
    · exact mul_mem h1 (pow_mem h2 k.val)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨.xa 0, eq_P'.mpr (by decide)⟩
    · exact ⟨.a 1, eq_P'.mpr (by decide)⟩

/-- `j` has order `4` in `P`, and `it` is not a power of `j`. -/
lemma order_P : orderOf pj = 4 ∧ pi * pt ∉ Subgroup.zpowers pj := by
  have e : φ (.r 1) = pj := eq_P.mpr (by decide)
  have e' : φ (.sr 0) = pi * pt := eq_P.mpr (by decide)
  constructor
  · rw [← e, orderOf_injective φ φ_injective, DihedralGroup.orderOf_r_one]
  · rw [← e, ← e']
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← map_zpow, DihedralGroup.r_one_zpow] at hk
    cases φ_injective hk

/-- `T` is isomorphic to `{±1, ±i}` and to the subgroup of the rotations. -/
def inQ : T →* Q := MonoidHom.mk' (fun k => .a k.toAdd) fun _ _ => (QuaternionGroup.a_mul_a _ _).symm
def inD : T →* D := MonoidHom.mk' (fun k => .r k.toAdd) fun _ _ => (DihedralGroup.r_mul_r _ _).symm

lemma inQ_injective : Function.Injective inQ := by decide
lemma inD_injective : Function.Injective inD := by decide

/-! ## The centres -/

lemma order_two {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card {g : G // orderOf g = 2} = (Finset.univ.filter fun g : G => g ^ 2 = 1 ∧ g ≠ 1).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => orderOf_eq_prime_iff (p := 2)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a group of order `8` whose centre has two elements the centre is the least normal subgroup
with more than one element: such a subgroup contains a central element other than `1`. -/
lemma center_least {G : Type} [Group G] [Finite G] (h8 : Nat.card G = 8)
    (h2 : Nat.card (Subgroup.center G) = 2) :
    Subgroup.center G ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Subgroup.center G ≤ N := by
  have pg : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [h8]; rfl)
  refine ⟨fun e => by rw [e, Subgroup.card_bot] at h2; omega, fun N hN ne => ?_⟩
  -- `N` meets the centre
  obtain ⟨n, hn, hc, h1⟩ : ∃ n ∈ N, n ∈ Subgroup.center G ∧ n ≠ 1 := by
    have : Group.IsNilpotent G := pg.isNilpotent
    obtain ⟨⟨n, hn⟩, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      (Group.IsNilpotent.inf_center_ne_bot_of_normal ne)
    exact ⟨n, hn.1, hn.2, fun e => h1 (Subtype.ext e)⟩
  intro c hc'
  by_contra hcN
  have : 2 < Nat.card (Subgroup.center G) := by
    have inj : Function.Injective (![⟨1, one_mem _⟩, ⟨n, hc⟩, ⟨c, hc'⟩] :
        Fin 3 → Subgroup.center G) := by
      have a1 : (1 : G) ≠ n := h1.symm
      have a2 : (1 : G) ≠ c := fun e => hcN (e ▸ one_mem N)
      have a3 : n ≠ c := fun e => hcN (e ▸ hn)
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    have := Nat.card_le_card_of_injective _ inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-- A group with a least normal subgroup other than the trivial one is subdirectly irreducible. -/
lemma irreducible_of_least {G : Type} [Group G] (Z : Subgroup G) [Z.Normal] (hZ : Z ≠ ⊥)
    (least : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Z ≤ N) : Irreducible (groupAlg G) := by
  refine (irreducible_iff_least _).mpr ⟨ker (hom (QuotientGroup.mk' Z)), fun e => ?_, fun β hβ => ?_⟩
  · refine hZ ((Subgroup.eq_bot_iff_forall Z).mpr fun z hz => ?_)
    refine (eq_eqCong_iff _).mp e z (1 : G) ?_
    exact ((QuotientGroup.eq_one_iff z).mpr hz).trans (QuotientGroup.mk' Z).map_one.symm
  · -- the class of `1` is a normal subgroup
    have rf := β.equiv.refl
    have mul {a a' b b' : G} (h : β.rel a a') (k : β.rel b b') : β.rel (a * b : G) (a' * b' : G) :=
      β.respects .mul ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
    have inv {a a' : G} (h : β.rel a a') : β.rel (a⁻¹ : G) (a'⁻¹ : G) :=
      β.respects .inv (fun _ => a) (fun _ => a') fun _ => h
    let N : Subgroup G :=
      { carrier := {n | β.rel n (1 : G)}
        one_mem' := rf _
        mul_mem' := fun {a b} h k => by
          have := mul h k
          rwa [mul_one] at this
        inv_mem' := fun {a} h => by
          have := inv h
          rwa [inv_one] at this }
    have hN : N.Normal := ⟨fun n hn g => by
      have := mul (mul (rf g) hn) (rf (g⁻¹ : G))
      rwa [mul_one, mul_inv_cancel] at this⟩
    have diff (a b : G) : β.rel a b ↔ (a⁻¹ * b) ∈ N := by
      constructor
      · intro h
        have := mul (rf (a⁻¹ : G)) (β.equiv.symm h)
        rwa [inv_mul_cancel] at this
      · intro h
        have := mul (rf a) h
        rw [mul_one, mul_inv_cancel_left] at this
        exact β.equiv.symm this
    have ne : N ≠ ⊥ := by
      intro e
      refine hβ ((eq_eqCong_iff β).mpr fun (a b : G) h => ?_)
      have := (diff a b).mp h
      rw [e, Subgroup.mem_bot] at this
      exact inv_mul_eq_one (G := G) |>.mp this
    exact fun (a b : G) h => (diff a b).mpr (least N hN ne (QuotientGroup.eq.mp h))

lemma card_center {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup.center G) = (Finset.univ.filter fun z : G => ∀ g, g * z = z * g).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun z => Subgroup.mem_center_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma centre_D : Nat.card (Subgroup.center D) = 2 := by rw [card_center]; decide
lemma centre_Q : Nat.card (Subgroup.center Q) = 2 := by rw [card_center]; decide

lemma least_D : Subgroup.center D ≠ ⊥ ∧
    ∀ N : Subgroup D, N.Normal → N ≠ ⊥ → Subgroup.center D ≤ N := center_least (G := D) DihedralGroup.nat_card centre_D
lemma least_Q : Subgroup.center Q ≠ ⊥ ∧
    ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → Subgroup.center Q ≤ N := center_least (G := Q)
  (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) centre_Q

/-- `alg.corners.eg-square-quaternions`. `D` has five elements of order `2` and `Q` one, so they
are not isomorphic. In the quotient `P` of `Q × T` the elements `it` and `j` satisfy the relations
of the prose and generate a group isomorphic to `D`; in the quotient `P'` of `D × T` the elements
`σt` and `ρ` generate a group isomorphic to `Q`. The two groups satisfy the same laws. In both the
centre has two elements and is the least normal subgroup with more than one element, and both are
subdirectly irreducible. -/
theorem square_quaternions :
    (Nat.card D = 8 ∧ Nat.card Q = 8 ∧ Nat.card {g : D // orderOf g = 2} = 5 ∧
      Nat.card {g : Q // orderOf g = 2} = 1 ∧ IsEmpty (D ≃* Q)) ∧
    -- from `Q` to `D`
    (orderOf zQ = 2 ∧ (∀ g, g * zQ = zQ * g) ∧
      (pt ^ 2 = pneg ∧ (∀ p : P, pt * p = p * pt) ∧ (pi * pt) ^ 2 = pi ^ 2 * pt ^ 2 ∧
        pi ^ 2 * pt ^ 2 = 1 ∧ (pi * pt) * pj * (pi * pt)⁻¹ = pi * pj * pi⁻¹ ∧
        pi * pj * pi⁻¹ = pneg * pj ∧ pneg * pj = pj⁻¹) ∧
      (orderOf pj = 4 ∧ pi * pt ∉ Subgroup.zpowers pj) ∧
      Nonempty (D ≃* Subgroup.closure {pi * pt, pj})) ∧
    -- from `D` to `Q`
    (((ps * pt') ^ 2 = pt' ^ 2 ∧ pt' ^ 2 = pr ^ 2 ∧ (ps * pt') * pr * (ps * pt')⁻¹ = pr⁻¹) ∧
      Nonempty (Q ≃* Subgroup.closure {ps * pt', pr})) ∧
    -- the laws
    (∀ (X : Type x) (p q : Term groupSig X), Holds (groupAlg Q) p q ↔ Holds (groupAlg D) p q) ∧
    -- the centres
    (Nat.card (Subgroup.center D) = 2 ∧ Nat.card (Subgroup.center Q) = 2 ∧
      (∀ N : Subgroup D, N.Normal → N ≠ ⊥ → Subgroup.center D ≤ N) ∧
      (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → Subgroup.center Q ≤ N) ∧
      Irreducible (groupAlg D) ∧ Irreducible (groupAlg Q)) := by
  have five : Nat.card {g : D // orderOf g = 2} = 5 := by rw [order_two]; decide
  have one : Nat.card {g : Q // orderOf g = 2} = 1 := by rw [order_two]; decide
  refine ⟨⟨DihedralGroup.nat_card, by rw [Nat.card_eq_fintype_card, QuaternionGroup.card], five,
      one, ⟨fun e => ?_⟩⟩,
    ⟨orderOf_eq_prime (by decide) (by decide), zQ_central, relations_P, order_P,
      ⟨(MonoidHom.ofInjective φ_injective).trans (MulEquiv.subgroupCongr φ_range)⟩⟩,
    ⟨relations_P', ⟨(MonoidHom.ofInjective φ'_injective).trans (MulEquiv.subgroupCongr φ'_range)⟩⟩,
    fun X p q => ⟨laws_pass inQ inQ_injective _ φ φ_injective,
      laws_pass inD inD_injective _ φ' φ'_injective⟩,
    centre_D, centre_Q, least_D.2, least_Q.2, irreducible_of_least (Subgroup.center D) least_D.1 least_D.2,
    irreducible_of_least (Subgroup.center Q) least_Q.1 least_Q.2⟩
  have : Nat.card {g : D // orderOf g = 2} = Nat.card {g : Q // orderOf g = 2} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by rw [← e.orderOf_eq g]; rfl)
  omega

end Arche.Lessons.Next.N9Corners.SquareQuaternions
