import Arche.Developments.TwoLists.Claim5
import Arche.Developments.TwoLists.Claim6
import Arche.Lessons.First.W2Closure.OrderFour
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finiteness

set_option autoImplicit false

namespace Arche.Drills.Items.TwoLists

/-!
Certificates for the drills of `library/drills/dev.alg.closure.models-laws.two-lists.yaml`.

`Holds A t t'` says that the law `t ≈ t'` holds in the algebra `A`. `Ident X K` is `Id(K)`, for laws in the
variables `X`, and `ModelsOf E` is `Mod(E)`. For a group `G` written with addition, commutative or not,
`grpAlg G ∈ Satisfying n` says that all laws of `ℤ/n` hold in `G`.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures (groupSig groupAlg)
open Arche.Lessons.First.W2Laws.Derivation (Derives)
open Arche.Lessons.First.W2Laws.Values (occ)
open Arche.Lessons.First.W2Closure.Models hiding Mod
open Arche.Lessons.First.W2Closure.OrderFour
open Arche.Developments.TwoLists.Claim5 (sig algOf mul)
open Arche.Developments.TwoLists.Claim6 (laws_of_square diagonal)

universe s u v x

/-- `Mod(E)`, the class of the models of `E`. -/
abbrev ModelsOf {σ : Signature.{s}} {X : Type x} (E : Set (Term σ X × Term σ X)) : Set (Alg.{s, v} σ) :=
  Arche.Lessons.First.W2Closure.Models.Mod E

/-! ### Does the law hold? -/

/-- Drill `dev.alg.closure.models-laws.two-lists/laws-of-four-rotations`. Options 0, 1 and 4 hold in `ℤ/4`,
options 2 and 3 do not. -/
theorem laws_of_four_rotations :
    ((∀ x : ZMod 4, 6 • x = 2 • x) ∧ (∀ x : ZMod 4, 3 • x = -x) ∧ (¬ ∀ x : ZMod 4, 2 • x = 0) ∧
      (¬ ∀ x y : ZMod 4, 2 • x + 2 • y = 0) ∧ ∀ x y : ZMod 4, 5 • x + 2 • y = x - 2 • y) ∧
    -- on one side the first, the second and the last read `4x = 0`, `4x = 0` and `4x + 4y = 0`
    (∀ (G : Type u) [AddCommGroup G] (x y : G), (6 • x = 2 • x ↔ 4 • x = 0) ∧ (3 • x = -x ↔ 4 • x = 0) ∧
      (5 • x + 2 • y = x - 2 • y ↔ 4 • x + 4 • y = 0)) ∧
    -- in the third and the fourth `x = 1` and `y = 0` give the value `2`
    (2 • (1 : ZMod 4) = 2 ∧ 2 • (1 : ZMod 4) + 2 • 0 = 2 ∧ (2 : ZMod 4) ≠ 0) := by
  refine ⟨by decide, fun G _ x y => ⟨?_, ?_, ?_⟩, by decide⟩
  · rw [← sub_eq_zero, show 6 • x - 2 • x = 4 • x by abel]
  · rw [← sub_eq_zero, show 3 • x - -x = 4 • x by abel]
  · rw [← sub_eq_zero, show 5 • x + 2 • y - (x - 2 • y) = 4 • x + 4 • y by abel]

/-- In `ℤ/n` the law `kx = 0` holds exactly when `n` divides `k`. -/
theorem law_zmod_iff (n k : ℕ) : (∀ x : ZMod n, k • x = 0) ↔ n ∣ k := by
  constructor
  · intro h
    have := h 1
    rwa [nsmul_one, ZMod.natCast_eq_zero_iff] at this
  · rintro ⟨c, rfl⟩ x
    rw [mul_nsmul', nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- In a product it must hold in each component, so `k` is a multiple of the least common multiple. -/
theorem law_pair_iff (m n k : ℕ) : (∀ x : ZMod m × ZMod n, k • x = 0) ↔ Nat.lcm m n ∣ k := by
  rw [Nat.lcm_dvd_iff, ← law_zmod_iff, ← law_zmod_iff]
  constructor
  · exact fun h => ⟨fun x => congrArg Prod.fst (h (x, 0)), fun y => congrArg Prod.snd (h (0, y))⟩
  · exact fun h x => Prod.ext (h.1 x.1) (h.2 x.2)

theorem least_pair (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ x : ZMod m × ZMod n, k • x = 0} (Nat.lcm m n) :=
  ⟨⟨Nat.lcm_pos hm hn, (law_pair_iff m n _).mpr dvd_rfl⟩,
    fun _ hk => Nat.le_of_dvd hk.1 ((law_pair_iff m n _).mp hk.2)⟩

/-- Drill `dev.alg.closure.models-laws.two-lists/smallest-multiple`. The numbers are 12, 2, 9. -/
theorem smallest_multiple :
    (IsLeast {k : ℕ | 1 ≤ k ∧ ∀ x : ZMod 4 × ZMod 6, k • x = 0} 12 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ∀ x : ZMod 2 × ZMod 2, k • x = 0} 2 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ∀ x : ZMod 3 × ZMod 9, k • x = 0} 9) ∧
    -- the law must hold in each component, and in `ℤ/n` it holds exactly when `n` divides `k`
    (∀ m n k : ℕ, (∀ x : ZMod m × ZMod n, k • x = 0) ↔
      (∀ x : ZMod m, k • x = 0) ∧ ∀ y : ZMod n, k • y = 0) ∧
    (∀ n k : ℕ, (∀ x : ZMod n, k • x = 0) ↔ n ∣ k) ∧
    -- so the smallest `k` is the least common multiple
    ∀ m n : ℕ, 0 < m → 0 < n →
      IsLeast {k : ℕ | 1 ≤ k ∧ ∀ x : ZMod m × ZMod n, k • x = 0} (Nat.lcm m n) :=
  ⟨⟨least_pair 4 6 (by decide) (by decide), least_pair 2 2 (by decide) (by decide),
    least_pair 3 9 (by decide) (by decide)⟩, fun m n k => by
      rw [law_pair_iff, Nat.lcm_dvd_iff, law_zmod_iff, law_zmod_iff], law_zmod_iff, least_pair⟩

/-! ### Two directions -/

/-- The law `xy ≈ yx`. -/
def comm : Term sig ℕ × Term sig ℕ := (mul (.var 0) (.var 1), mul (.var 1) (.var 0))

/-- The law `(xy)z ≈ z(xy)`. -/
def commLong : Term sig ℕ × Term sig ℕ :=
  (mul (mul (.var 0) (.var 1)) (.var 2), mul (.var 2) (mul (.var 0) (.var 1)))

/-- It is another law: the letter `z` occurs in it. -/
theorem commLong_ne : commLong ≠ comm := by
  intro h
  have e : occ commLong.1 = occ comm.1 := congrArg (fun p => occ p.1) h
  have mem : 2 ∈ occ commLong.1 := Set.mem_iUnion.mpr ⟨(1 : Fin 2), rfl⟩
  rw [e] at mem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem
  have key : ∀ i : Fin 2, 2 ∉ occ ((![.var 0, .var 1] : Fin 2 → Term sig ℕ) i) :=
    Fin.forall_fin_two.mpr ⟨fun h : 2 = 0 => absurd h (by decide), fun h : 2 = 1 => absurd h (by decide)⟩
  exact key i hi

/-- It holds wherever `xy ≈ yx` holds: put the product `xy` for `x` and `z` for `y`. -/
theorem commLong_holds {A : Alg.{0, u} sig} (h : Holds A comm.1 comm.2) : Holds A commLong.1 commLong.2 := by
  let m (p q : A) : A := A.op () ![p, q]
  have m_eq (a : ℕ → A) (p q : Term sig ℕ) : value a (mul p q) = m (value a p) (value a q) :=
    congrArg (A.op ()) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  intro a
  have key (p q : A) : m p q = m q p := by
    have e := h fun i => if i = 0 then p else q
    unfold comm at e
    rwa [m_eq, m_eq] at e
  simp only [commLong, m_eq]
  exact key _ _

/-- In the algebra of two elements with `xy = x` the law `xy ≈ yx` fails. -/
theorem first_not_comm : ¬ Holds (algOf fun x _ : Fin 2 => x) comm.1 comm.2 := fun h =>
  absurd (h fun i => if i = 0 then (0 : Fin 2) else (1 : Fin 2)) (by decide : ¬ (0 : Fin 2) = 1)

/-- Drill `dev.alg.closure.models-laws.two-lists/there-and-back-for-laws`. Options 0, 2 and 3 are true for all
operation symbols, every infinite set of variables and all classes; options 1 and 4 are false for one operation
with two places. -/
theorem there_and_back_for_laws :
    ((∀ (σ : Signature.{s}) (X : Type x) [Infinite X] (K K' : Set (Alg.{s, v} σ)), K ⊆ K' →
        Ident X K' ⊆ Ident X K) ∧
      (¬ ∀ (σ : Signature.{0}) (X : Type) [Infinite X] (E E' : Set (Term σ X × Term σ X)), E ⊆ E' →
        ModelsOf.{0, 0} E ⊆ ModelsOf E') ∧
      (∀ (σ : Signature.{s}) (X : Type x) [Infinite X] (K : Set (Alg.{s, v} σ)),
        K ⊆ ModelsOf (Ident X K)) ∧
      (∀ (σ : Signature.{s}) (X : Type x) [Infinite X] (K : Set (Alg.{s, v} σ)),
        Ident X (ModelsOf.{s, v} (Ident X K)) = Ident X K) ∧
      ¬ ∀ (σ : Signature.{0}) (X : Type) [Infinite X] (E : Set (Term σ X × Term σ X)),
        Ident X (ModelsOf.{0, 0} E) = E) ∧
    -- more laws have fewer models
    (∀ (σ : Signature.{s}) (X : Type x) (E E' : Set (Term σ X × Term σ X)), E ⊆ E' →
      ModelsOf.{s, v} E' ⊆ ModelsOf E) ∧
    -- `Id(Mod(E))` contains what follows from `E`
    (∀ (σ : Signature.{s}) (X : Type x) (E : Set (Term σ X × Term σ X)) (t t' : Term σ X),
      Derives E t t' → (t, t') ∈ Ident X (ModelsOf.{s, v} E)) ∧
    -- if `E` consists only of `xy ≈ yx`, then `(xy)z ≈ z(xy)` belongs to it, and not to `E`
    (commLong ∈ Ident ℕ (ModelsOf.{0, u} {comm}) ∧ commLong ∉ ({comm} : Set (Term sig ℕ × Term sig ℕ))) := by
  have long : ∀ {A : Alg.{0, u} sig}, A ∈ ModelsOf {comm} → Holds A commLong.1 commLong.2 :=
    fun hA => commLong_holds (hA _ rfl)
  refine ⟨⟨fun _ _ _ _ _ => ident_anti, fun h => ?_, fun _ _ _ => subset_mod_ident, fun _ X _ K => ?_,
    fun h => ?_⟩, fun _ _ _ _ => mod_anti, fun _ X E t t' d => ?_, fun _ => long, commLong_ne⟩
  · exact first_not_comm (h sig ℕ ∅ {comm} (Set.empty_subset _)
      (show algOf (fun x _ : Fin 2 => x) ∈ ModelsOf ∅ from fun _ hp => hp.elim) comm rfl)
  · exact Set.Subset.antisymm (ident_anti (subset_mod_ident K)) (subset_ident_mod _)
  · refine commLong_ne ?_
    have e := h sig ℕ {comm}
    exact e.subset fun A hA => commLong_holds (hA _ rfl)
  · exact fun A hA => Arche.Lessons.First.W2Laws.Derivation.sound d fun p q m => hA (p, q) m

/-! ### Built from `ℤ/n` -/

/-- The term `x + ⋯ + x` with `n` summands. -/
def times (n : ℕ) : Tm := lin [((n : ℤ), 0)]

theorem times_means (n : ℕ) : Means.{u} (times n) n := fun G _ a => by
  rw [times, val_lin]
  simp

/-- `G` is an image of a subgroup of a product of copies of `ℤ/n`. -/
def Built (n : ℕ) (G : Type u) [AddGroup G] : Prop :=
  ∃ (I : Type u) (H : AddSubgroup (I → ZMod n)) (f : H →+ G), Function.Surjective f

/-- These are exactly the commutative groups with `n x = 0`. -/
theorem built_iff (n : ℕ) (G : Type u) [AddGroup G] :
    Built n G ↔ (∀ g h : G, g + h = h + g) ∧ ∀ g : G, n • g = 0 := by
  constructor
  · intro b
    have comm : ∀ g h : G, g + h = h + g := by
      obtain ⟨I, H, f, hf⟩ := b
      intro g h
      obtain ⟨x, rfl⟩ := hf g
      obtain ⟨y, rfl⟩ := hf h
      rw [← map_add, add_comm, map_add]
    let _ : AddCommGroup G := { ‹AddGroup G› with add_comm := comm }
    exact ⟨comm, (image_power (times_means n) (times_means n) G).mpr b⟩
  · rintro ⟨comm, h⟩
    let _ : AddCommGroup G := { ‹AddGroup G› with add_comm := comm }
    exact (image_power (times_means n) (times_means n) G).mp h

/-- They are also exactly the groups that satisfy all laws of `ℤ/n`. -/
theorem satisfying_iff (n : ℕ) (G : Type u) [AddGroup G] :
    grpAlg G ∈ Satisfying n ↔ (∀ g h : G, g + h = h + g) ∧ ∀ g : G, n • g = 0 :=
  group_iff (times_means n) (times_means n) G

/-- Drill `dev.alg.closure.models-laws.two-lists/built-from-six`. Options 0, 1 and 4 are images of subgroups of
products of copies of `ℤ/6`, options 2, 3 and 5 are not. The permutations are written with addition. -/
theorem built_from_six :
    (Built 6 (ZMod 2) ∧ Built 6 (ZMod 3 × ZMod 3) ∧ ¬ Built 6 (ZMod 4) ∧ ¬ Built 6 (ZMod 12) ∧
      Built 6 (ZMod 6 × ZMod 2) ∧ ¬ Built 6 (Additive (Equiv.Perm (Fin 3)))) ∧
    -- these are exactly the groups that satisfy all laws of `ℤ/6`, that is, the commutative groups with `6x = 0`
    (∀ (G : Type u) [AddGroup G], (Built 6 G ↔ grpAlg G ∈ Satisfying 6) ∧
      (Built 6 G ↔ (∀ g h : G, g + h = h + g) ∧ ∀ g : G, 6 • g = 0)) ∧
    -- in `ℤ/4` and `ℤ/12` the element `1` violates `6x = 0`
    (6 • (1 : ZMod 4) ≠ 0 ∧ 6 • (1 : ZMod 12) ≠ 0) ∧
    -- the permutations of three things do not commute, and only this excludes them
    ((¬ ∀ g h : Equiv.Perm (Fin 3), g * h = h * g) ∧ ∀ g : Equiv.Perm (Fin 3), g ^ 6 = 1) := by
  have noncomm : ¬ ∀ g h : Equiv.Perm (Fin 3), g * h = h * g := by decide
  refine ⟨⟨(built_iff 6 _).mpr (by decide), (built_iff 6 _).mpr (by decide), fun h => ?_, fun h => ?_,
    (built_iff 6 _).mpr (by decide), fun h => noncomm ((built_iff 6 _).mp h).1⟩,
    fun G _ => ⟨(built_iff 6 G).trans (satisfying_iff 6 G).symm, built_iff 6 G⟩, by decide, noncomm, by decide⟩
  · exact absurd (((built_iff 6 _).mp h).2 1) (by decide)
  · exact absurd (((built_iff 6 _).mp h).2 1) (by decide)

/-! ### What a small group knows -/

/-- `G` and `G × G` satisfy the same laws: what holds in one component holds in both, and `G` is isomorphic to a
part of `G × G`. -/
theorem same_laws_square (G : Type u) [Group G] {X : Type x} (t t' : Term groupSig X) :
    Holds (groupAlg G) t t' ↔ Holds (groupAlg (G × G)) t t' :=
  ⟨laws_of_square (MonoidHom.id (G × G)) Function.injective_id,
    laws_of_square _ (diagonal (MonoidHom.inl G G) fun _ _ e => congrArg Prod.fst e)⟩

/-- Drill `dev.alg.closure.models-laws.two-lists/same-laws`. The groups are written with multiplication. -/
theorem same_laws :
    -- the answer is no
    (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      (∀ (X : Type) (t t' : Term groupSig X), Holds (groupAlg G) t t' ↔ Holds (groupAlg H) t t') →
        Nonempty (G ≃* H)) ∧
    -- `ℤ/2` and `ℤ/2 × ℤ/2` satisfy the same laws, in any variables, and are not isomorphic
    ((∀ (X : Type x) (t t' : Term groupSig X), Holds (groupAlg (Multiplicative (ZMod 2))) t t' ↔
        Holds (groupAlg (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) t t') ∧
      ¬ Nonempty (Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    -- the reason: what holds in `G` and in `H` holds in `G × H`, and what holds in a group holds in its subgroups
    ((∀ (G H : Type u) [Group G] [Group H] (X : Type x) (t t' : Term groupSig X), Holds (groupAlg G) t t' →
        Holds (groupAlg H) t t' → Holds (groupAlg (G × H)) t t') ∧
      (∀ (G : Type u) [Group G] (H : Subgroup G) (X : Type x) (t t' : Term groupSig X),
        Holds (groupAlg G) t t' → Holds (groupAlg H) t t') ∧
      ∃ H : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
        Nonempty (Multiplicative (ZMod 2) ≃* H)) := by
  have no : ¬ Nonempty (Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
    rintro ⟨e⟩
    have := Fintype.card_congr e.toEquiv
    exact absurd this (by decide)
  refine ⟨fun h => no (h _ _ fun X => same_laws_square _), ⟨fun X => same_laws_square _, no⟩,
    fun G H _ _ X t t' h h' a => ?_, fun G _ H X t t' h => ?_,
    ⟨_, ⟨MonoidHom.ofInjective (f := MonoidHom.inl _ _) fun _ _ e => congrArg Prod.fst e⟩⟩⟩
  · have c1 := (Arche.Developments.TwoLists.Claim6.homOf (MonoidHom.fst G H)).map_value a
    have c2 := (Arche.Developments.TwoLists.Claim6.homOf (MonoidHom.snd G H)).map_value a
    exact Prod.ext ((c1 t).trans ((h _).trans (c1 t').symm)) ((c2 t).trans ((h' _).trans (c2 t').symm))
  · exact laws_of_square _ (diagonal H.subtype H.subtype_injective) h

/-! ### Groups with eight elements -/

theorem zero_or_one : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide

section eight
variable {G : Type u} [AddCommGroup G]

/-- An element with `4g ≠ 0` generates a group with `8` elements. -/
theorem cyclic_eight (h8 : Nat.card G = 8) {g : G} (hg : 4 • g ≠ 0) : Nonempty (G ≃+ ZMod 8) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ord : addOrderOf g = 2 ^ (2 + 1) :=
    addOrderOf_eq_prime_pow hg (by rw [show 2 ^ (2 + 1) = Nat.card G from h8.symm]; exact card_nsmul_eq_zero')
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have cyc : IsAddCyclic G := isAddCyclic_of_addOrderOf_eq_card g (ord.trans h8.symm)
  exact ⟨(zmodAddCyclicAddEquiv cyc).symm.trans (ZMod.ringEquivCongr h8).toAddEquiv⟩

/-- If `2x = 0` for all `x`, the group is a vector space of dimension `3` over the field with two elements. -/
theorem three_twos (h8 : Nat.card G = 8) (h : ∀ g : G, 2 • g = 0) :
    Nonempty (G ≃+ ZMod 2 × ZMod 2 × ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let _ : Module (ZMod 2) G := AddCommGroup.zmodModule h
  have dim (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (hV : Nat.card V = 8) :
      Module.finrank (ZMod 2) V = 3 := by
    have e := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [hV, Nat.card_zmod] at e
    exact Nat.pow_right_injective le_rfl (e.symm.trans (by norm_num : 8 = 2 ^ 3))
  refine ⟨(LinearEquiv.ofFinrankEq G (ZMod 2 × ZMod 2 × ZMod 2) ((dim G h8).trans ?_)).toAddEquiv⟩
  simp

/-- If `4x = 0` for all `x`, and not always `2x = 0`, an element `a` with `2a ≠ 0` and an element `b` with
`2b = 0` that is not a multiple of `a` give all elements. -/
theorem four_two (h8 : Nat.card G = 8) (h : ∀ g : G, 4 • g = 0) {a : G} (ha : 2 • a ≠ 0) :
    Nonempty (G ≃+ ZMod 4 × ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have ord : addOrderOf a = 2 ^ (1 + 1) := addOrderOf_eq_prime_pow ha (h a)
  rw [show 2 ^ (1 + 1) = 4 from rfl] at ord
  have cardA : Nat.card (AddSubgroup.zmultiples a) = 4 := (Nat.card_zmultiples a).trans ord
  have ind : (AddSubgroup.zmultiples a).index = 2 := by
    have := (AddSubgroup.zmultiples a).card_mul_index
    rw [cardA, h8] at this
    omega
  obtain ⟨b, hb⟩ : ∃ b, b ∉ AddSubgroup.zmultiples a := by
    by_contra! H
    have := AddSubgroup.index_eq_one.mpr ((AddSubgroup.eq_top_iff' _).mpr H)
    omega
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.two_smul_mem_of_index_two ind b)
  -- `2k a = 4b = 0`, so `k` is even
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := by
    have e : (2 * k) • a = 0 := by
      rw [mul_smul, hk, ← h b]
      abel
    have := (addOrderOf_dvd_iff_zsmul_eq_zero.mpr e)
    rw [ord] at this
    exact ⟨k / 2, by omega⟩
  let c : G := b - j • a
  have hc : c ∉ AddSubgroup.zmultiples a := fun H => hb (by
    have := add_mem H (AddSubgroup.zsmul_mem_zmultiples a j)
    rwa [sub_add_cancel] at this)
  have hc2 : 2 • c = 0 := by
    rw [smul_sub, ← hk, mul_smul]
    abel
  let fa : ZMod 4 →+ G := ZMod.lift 4 ⟨zmultiplesHom G a, by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact h a⟩
  let fc : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G c, by
    rw [zmultiplesHom_apply, natCast_zsmul]; exact hc2⟩
  have fa_eq (z : ℤ) : fa z = z • a := ZMod.lift_coe _ _ _
  have fc_one : fc 1 = c := by
    have : fc ((1 : ℤ) : ZMod 2) = (1 : ℤ) • c := ZMod.lift_coe _ _ _
    simpa using this
  have inj : Function.Injective (fa.coprod fc) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [AddMonoidHom.coprod_apply, fa_eq] at hxy
    rcases zero_or_one y with rfl | rfl
    · rw [map_zero, add_zero, ← addOrderOf_dvd_iff_zsmul_eq_zero, ord] at hxy
      exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd z 4).mpr hxy) rfl
    · rw [fc_one] at hxy
      refine absurd ?_ hc
      rw [← neg_eq_of_add_eq_zero_right hxy]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples a z)
  have bij : Function.Bijective (fa.coprod fc) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, by simp [h8]⟩
  exact ⟨(AddEquiv.ofBijective _ bij).symm⟩

end eight

/-- The three commutative groups with `8` elements. -/
def T : Fin 3 → Type
  | 0 => ZMod 8
  | 1 => ZMod 4 × ZMod 2
  | 2 => ZMod 2 × ZMod 2 × ZMod 2

instance : ∀ i, AddCommGroup (T i)
  | 0 => inferInstanceAs (AddCommGroup (ZMod 8))
  | 1 => inferInstanceAs (AddCommGroup (ZMod 4 × ZMod 2))
  | 2 => inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2 × ZMod 2))

/-- Up to isomorphism there are exactly `k` groups with the property `P`: a list of `k` groups with `P`, no two
of them isomorphic, such that every group with `P` is isomorphic to one of the list. -/
def UpToIso (P : ∀ (G : Type) [AddGroup G], Prop) (k : ℕ) : Prop :=
  ∃ (r : Fin k → Type) (_ : ∀ i, AddGroup (r i)), (∀ i, P (r i)) ∧
    (∀ i j, Nonempty (r i ≃+ r j) → i = j) ∧ ∀ (G : Type) [AddGroup G], P G → ∃ i, Nonempty (G ≃+ r i)

/-- The groups with `8` elements that satisfy all laws of `ℤ/n`. -/
def Eight (n : ℕ) (G : Type u) [AddGroup G] : Prop := Nat.card G = 8 ∧ grpAlg G ∈ Satisfying n

theorem T_card : ∀ i, Nat.card (T i) = 8 := by
  have h : ∀ i : Fin 3, Nat.card (T i) = 8
    | 0 => Nat.card_zmod 8
    | 1 => by change Nat.card (ZMod 4 × ZMod 2) = 8; simp
    | 2 => by change Nat.card (ZMod 2 × ZMod 2 × ZMod 2) = 8; simp
  exact h

/-- `2ᵏ x = 0` holds in the group with the number `i` exactly if `i + k ≥ 3`. -/
theorem T_law : ∀ i : Fin 3, ((∀ x : T i, 2 • x = 0) ↔ i = 2) ∧ ((∀ x : T i, 4 • x = 0) ↔ i ≠ 0) ∧
    ∀ x : T i, 8 • x = 0
  | 0 => (by decide : ((∀ x : ZMod 8, 2 • x = 0) ↔ (0 : Fin 3) = 2) ∧
      ((∀ x : ZMod 8, 4 • x = 0) ↔ (0 : Fin 3) ≠ 0) ∧ ∀ x : ZMod 8, 8 • x = 0)
  | 1 => (by decide : ((∀ x : ZMod 4 × ZMod 2, 2 • x = 0) ↔ (1 : Fin 3) = 2) ∧
      ((∀ x : ZMod 4 × ZMod 2, 4 • x = 0) ↔ (1 : Fin 3) ≠ 0) ∧ ∀ x : ZMod 4 × ZMod 2, 8 • x = 0)
  | 2 => (by decide : ((∀ x : ZMod 2 × ZMod 2 × ZMod 2, 2 • x = 0) ↔ (2 : Fin 3) = 2) ∧
      ((∀ x : ZMod 2 × ZMod 2 × ZMod 2, 4 • x = 0) ↔ (2 : Fin 3) ≠ 0) ∧ ∀ x : ZMod 2 × ZMod 2 × ZMod 2, 8 • x = 0)

theorem law_iso {G : Type u} {H : Type v} [AddGroup G] [AddGroup H] (e : G ≃+ H) (n : ℕ) :
    (∀ x : G, n • x = 0) ↔ ∀ x : H, n • x = 0 :=
  ⟨fun h x => by rw [← e.apply_symm_apply x, ← map_nsmul, h, map_zero],
    fun h x => e.injective (by rw [map_nsmul, h, map_zero])⟩

/-- No two of the three are isomorphic. -/
theorem T_distinct {i j : Fin 3} (h : Nonempty (T i ≃+ T j)) : i = j := by
  obtain ⟨e⟩ := h
  have h2 := ((T_law i).1.symm.trans (law_iso e 2)).trans (T_law j).1
  have h4 := ((T_law i).2.1.symm.trans (law_iso e 4)).trans (T_law j).2.1
  clear e
  revert i j
  decide

/-- Every commutative group with `8` elements is isomorphic to one of the three. -/
theorem classify (G : Type u) [AddCommGroup G] (h8 : Nat.card G = 8) : ∃ i, Nonempty (G ≃+ T i) := by
  by_cases h4 : ∀ g : G, 4 • g = 0
  · by_cases h2 : ∀ g : G, 2 • g = 0
    · exact ⟨2, three_twos h8 h2⟩
    · push Not at h2
      obtain ⟨a, ha⟩ := h2
      exact ⟨1, four_two h8 h4 ha⟩
  · push Not at h4
    obtain ⟨g, hg⟩ := h4
    exact ⟨0, cyclic_eight h8 hg⟩

theorem eight_T (n : ℕ) (i : Fin 3) : Eight n (T i) ↔ ∀ x : T i, n • x = 0 :=
  ⟨fun h => ((satisfying_iff n _).mp h.2).2, fun h => ⟨T_card i, (satisfying_iff n _).mpr ⟨add_comm, h⟩⟩⟩

theorem eight_iso {n : ℕ} {G : Type u} [AddGroup G] (h : Eight n G) :
    ∃ i, Nonempty (G ≃+ T i) ∧ Eight n (T i) := by
  obtain ⟨comm, law⟩ := (satisfying_iff n G).mp h.2
  let _ : AddCommGroup G := { ‹AddGroup G› with add_comm := comm }
  obtain ⟨i, ⟨e⟩⟩ := classify G h.1
  exact ⟨i, ⟨e⟩, (eight_T n i).mpr ((law_iso e n).mp law)⟩

/-- Drill `dev.alg.closure.models-laws.two-lists/eight-elements`. The numbers are 1, 2, 3. -/
theorem eight_elements :
    (UpToIso (fun G _ => Nat.card G = 8 ∧ grpAlg G ∈ Satisfying 2) 1 ∧
      UpToIso (fun G _ => Nat.card G = 8 ∧ grpAlg G ∈ Satisfying 4) 2 ∧
      UpToIso (fun G _ => Nat.card G = 8 ∧ grpAlg G ∈ Satisfying 8) 3) ∧
    -- all laws of `ℤ/n` hold in a group exactly when it is commutative and `n x = 0` for all `x`
    (∀ (n : ℕ) (G : Type u) [AddGroup G],
      grpAlg G ∈ Satisfying n ↔ (∀ g h : G, g + h = h + g) ∧ ∀ g : G, n • g = 0) ∧
    -- the commutative groups with `8` elements are `ℤ/8`, `ℤ/4 × ℤ/2` and `ℤ/2 × ℤ/2 × ℤ/2`
    (∀ (G : Type u) [AddCommGroup G], Nat.card G = 8 ↔ Nonempty (G ≃+ ZMod 8) ∨
      Nonempty (G ≃+ ZMod 4 × ZMod 2) ∨ Nonempty (G ≃+ ZMod 2 × ZMod 2 × ZMod 2)) ∧
    -- `2x = 0` holds only in the last one, `4x = 0` in the last two, and `8x = 0` in all
    ((¬ ∀ x : ZMod 8, 2 • x = 0) ∧ (¬ ∀ x : ZMod 4 × ZMod 2, 2 • x = 0) ∧
      ∀ x : ZMod 2 × ZMod 2 × ZMod 2, 2 • x = 0) ∧
    ((¬ ∀ x : ZMod 8, 4 • x = 0) ∧ (∀ x : ZMod 4 × ZMod 2, 4 • x = 0) ∧
      ∀ x : ZMod 2 × ZMod 2 × ZMod 2, 4 • x = 0) ∧
    ((∀ x : ZMod 8, 8 • x = 0) ∧ (∀ x : ZMod 4 × ZMod 2, 8 • x = 0) ∧
      ∀ x : ZMod 2 × ZMod 2 × ZMod 2, 8 • x = 0) := by
  refine ⟨⟨⟨fun _ => T 2, fun _ => inferInstance, fun _ => ?_, fun i j _ => Subsingleton.elim i j,
      fun G _ h => ?_⟩, ⟨fun i => T i.succ, fun _ => inferInstance, fun i => ?_, fun i j h => ?_,
      fun G _ h => ?_⟩, ⟨T, fun _ => inferInstance, fun i => ?_, fun i j h => T_distinct h,
      fun G _ h => ?_⟩⟩, fun n G _ => satisfying_iff n G, fun G _ => ⟨fun h => ?_, ?_⟩,
    by decide, by decide, by decide⟩
  · exact (eight_T 2 2).mpr ((T_law 2).1.mpr rfl)
  · obtain ⟨i, e, h'⟩ := eight_iso h
    obtain rfl := (T_law i).1.mp ((eight_T 2 i).mp h')
    exact ⟨0, e⟩
  · exact (eight_T 4 _).mpr ((T_law _).2.1.mpr (Fin.succ_ne_zero i))
  · exact Fin.succ_injective _ (T_distinct h)
  · obtain ⟨i, e, h'⟩ := eight_iso h
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr ((T_law i).2.1.mp ((eight_T 4 i).mp h'))
    exact ⟨j, e⟩
  · exact (eight_T 8 i).mpr (T_law i).2.2
  · obtain ⟨i, e, -⟩ := eight_iso h
    exact ⟨i, e⟩
  · obtain ⟨i, e⟩ := classify G h
    match i, e with
    | 0, e => exact .inl e
    | 1, e => exact .inr (.inl e)
    | 2, e => exact .inr (.inr e)
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;> rw [Nat.card_congr e.toEquiv] <;> simp

end Arche.Drills.Items.TwoLists
