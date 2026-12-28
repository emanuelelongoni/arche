import Mathlib
import Arche.Lessons.Catalogue.Sylow.OrderTwicePrime
import Arche.Lessons.Astra.ClassificationListUpTo1.Cover
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight

/-!
Witnesses of false claims about Bezout on exponents, semidirect products and checking on generators.
-/

namespace Arche.Lessons.Sol.L8.B36

open scoped commutatorElement

/-! ### Helpers -/

theorem comm_of_card_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6)
    (a b : G) : a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : IsCyclic G := isCyclic_of_prime_card hc
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  rcases (show Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 by omega) with h1 | h1 | h1 | h1 | h1
  · haveI : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact hcyc 2 Nat.prime_two h1
  · exact hcyc 3 Nat.prime_three h1
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [h1]; norm_num)
    exact mul_comm a b
  · exact hcyc 5 Nat.prime_five h1

/-! ### Factors without commuting -/

abbrev S3 := Equiv.Perm (Fin 3)

theorem commuting_case {G : Type*} [Group G] (a b : G) (hab : Commute a b)
    (hco : (orderOf a).Coprime (orderOf b)) :
    a ∈ Subgroup.zpowers (a * b) ∧ b ∈ Subgroup.zpowers (a * b) ∧
      orderOf (a * b) = orderOf a * orderOf b := by
  have key : ∀ x y : G, Commute x y → (orderOf x).Coprime (orderOf y) →
      x ∈ Subgroup.zpowers (x * y) := by
    intro x y hxy h
    have h1 : (x * y) ^ orderOf y = x ^ orderOf y := by
      rw [hxy.mul_pow, pow_orderOf_eq_one, mul_one]
    have h2 : (x ^ orderOf y) ^ ((orderOf x).gcdB (orderOf y)) = x := by
      have hb := Nat.gcd_eq_gcd_ab (orderOf x) (orderOf y)
      rw [h] at hb
      rw [← zpow_natCast, ← zpow_mul]
      have : (orderOf y : ℤ) * (orderOf x).gcdB (orderOf y)
          = 1 - (orderOf x : ℤ) * (orderOf x).gcdA (orderOf y) := by
        push_cast at hb; linarith
      rw [this, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        inv_one, mul_one]
    have h3 : (x ^ orderOf y) ^ ((orderOf x).gcdB (orderOf y)) ∈ Subgroup.zpowers (x * y) := by
      rw [← h1]
      exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _
    rwa [h2] at h3
  refine ⟨key a b hab hco, ?_, hab.orderOf_mul_eq_mul_orderOf_of_coprime hco⟩
  have := key b a hab.symm hco.symm
  rwa [hab.symm.eq] at this

/-- tech.bezout-on-exponents.false-factors-without-commuting.witness -/
theorem factors_without_commuting :
    (let a : S3 := Equiv.swap 0 1
     let b : S3 := finRotate 3
     orderOf a = 2 ∧ orderOf b = 3 ∧ (orderOf a).Coprime (orderOf b) ∧
      a * b = Equiv.swap 1 2 ∧ orderOf (a * b) = 2 ∧
      (∀ g : S3, g ∈ Subgroup.zpowers (a * b) ↔ g = 1 ∨ g = Equiv.swap 1 2) ∧
      b ∉ Subgroup.zpowers (a * b) ∧ (a * b) ^ (-3 : ℤ) = Equiv.swap 1 2 ∧
      (a * b) ^ (-3 : ℤ) ≠ a) ∧
    (¬ ∀ (G : Type) [Group G] (a b : G), (orderOf a).Coprime (orderOf b) →
      a ∈ Subgroup.zpowers (a * b) ∧ b ∈ Subgroup.zpowers (a * b) ∧
        orderOf (a * b) = orderOf a * orderOf b) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G,
      (orderOf a).Coprime (orderOf b) →
      a ∈ Subgroup.zpowers (a * b) ∧ b ∈ Subgroup.zpowers (a * b) ∧
        orderOf (a * b) = orderOf a * orderOf b) := by
  have ha : orderOf (Equiv.swap 0 1 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf (finRotate 3 : S3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hab : (Equiv.swap 0 1 : S3) * finRotate 3 = Equiv.swap 1 2 := by decide
  have hc : orderOf (Equiv.swap 1 2 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hmem : ∀ g : S3, g ∈ Subgroup.zpowers (Equiv.swap 1 2 : S3) ↔
      g = 1 ∨ g = Equiv.swap 1 2 := by
    intro g
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : (Equiv.swap 1 2 : S3) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; simp only; rw [zpow_mul, h2, one_zpow]
      · right; simp only; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have hbn : (finRotate 3 : S3) ∉ Subgroup.zpowers (Equiv.swap 1 2 : S3) := by
    rw [hmem]; decide
  have h3 : (Equiv.swap 1 2 : S3) ^ (-3 : ℤ) = Equiv.swap 1 2 := by decide
  have hco : (orderOf (Equiv.swap 0 1 : S3)).Coprime (orderOf (finRotate 3 : S3)) := by
    rw [ha, hb]; decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hab]
    exact ⟨ha, hb, hco, rfl, hc, hmem, hbn, h3, by rw [h3]; decide⟩
  · intro h
    have := (h S3 (Equiv.swap 0 1) (finRotate 3) hco).2.1
    rw [hab] at this
    exact hbn this
  · intro G _ _ hG a b h
    exact commuting_case a b (comm_of_card_lt_six hG a b) h

/-! ### Power maps -/

/-- tech.bezout-on-exponents.false-power-map-is-an-automorphism.witness -/
theorem power_map_not_automorphism :
    (Nat.Coprime 5 (Nat.card S3) ∧ (∀ x : S3, x ^ 5 = x⁻¹) ∧
      (let x : S3 := Equiv.swap 0 1
       let y : S3 := Equiv.swap 0 2
       (x * y) 0 = 2 ∧ (x * y) 2 = 1 ∧ (x * y) 1 = 0 ∧
       (x * y) ^ 5 = (x * y)⁻¹ ∧ x ^ 5 * y ^ 5 = x * y ∧ (x * y) ^ 5 ≠ x ^ 5 * y ^ 5) ∧
      ¬ ∃ e : S3 ≃* S3, ∀ x, e x = x ^ 5) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (k : ℕ), k.Coprime (Nat.card G) →
      ∃ e : G ≃* G, ∀ x, e x = x ^ k) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ k : ℕ, k.Coprime (Nat.card G) →
      ∃ e : G ≃* G, ∀ x, e x = x ^ k) ∧
    (∀ k : ℤ, IsCoprime k 6 → (∀ x : S3, x ^ k = x) ∨ (∀ x : S3, x ^ k = x⁻¹)) := by
  have hcard : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have h5 : ∀ x : S3, x ^ 5 = x⁻¹ := by decide
  have hne : ¬ ∃ e : S3 ≃* S3, ∀ x, e x = x ^ 5 := by
    rintro ⟨e, he⟩
    have h := map_mul e (Equiv.swap 0 1) (Equiv.swap 0 2)
    rw [he, he, he] at h
    exact absurd h (by decide)
  refine ⟨⟨by rw [hcard]; decide, h5, by decide, hne⟩, ?_, ?_, ?_⟩
  · intro h
    exact hne (h S3 5 (by rw [hcard]; decide))
  · intro G _ _ hG k hk
    have hk' : (Nat.card G).Coprime k := hk.symm
    refine ⟨{ powCoprime hk' with map_mul' := fun x y => ?_ }, fun x => rfl⟩
    exact (show Commute x y from comm_of_card_lt_six hG x y).mul_pow k
  · intro k hk
    have h6 : ∀ x : S3, x ^ (6 : ℤ) = 1 := by
      have : ∀ x : S3, x ^ 6 = 1 := by decide
      intro x; exact_mod_cast this x
    have hred : ∀ x : S3, x ^ k = x ^ (k % 6) := by
      intro x
      conv_lhs => rw [← Int.emod_add_mul_ediv k 6]
      rw [zpow_add, zpow_mul, h6, one_zpow, mul_one]
    have hk2 : ¬ (2 : ℤ) ∣ k := by
      intro h
      have := hk.isUnit_of_dvd' h (by norm_num)
      rw [Int.isUnit_iff] at this; omega
    have hk3 : ¬ (3 : ℤ) ∣ k := by
      intro h
      have := hk.isUnit_of_dvd' h (by norm_num)
      rw [Int.isUnit_iff] at this; omega
    rcases (show k % 6 = 1 ∨ k % 6 = 5 by omega) with h | h
    · left; intro x; rw [hred, h, zpow_one]
    · right; intro x; rw [hred, h]; exact_mod_cast h5 x

/-! ### Semidirect products: common tools -/

instance {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) [Fintype N] [Fintype H] :
    Fintype (N ⋊[φ] H) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

instance {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) [DecidableEq N] [DecidableEq H] :
    DecidableEq (N ⋊[φ] H) := SemidirectProduct.equivProd.decidableEq

abbrev Cyc (n : ℕ) := Multiplicative (ZMod n)

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

/-- The action of `C₂` by an automorphism of square one. -/
def act {N : Type*} [Group N] (σ : MulAut N) (hσ : σ * σ = 1) : Cyc 2 →* MulAut N where
  toFun h := if h = 1 then 1 else σ
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    have key : ∀ x : Cyc 2, x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 : Cyc 2) * Multiplicative.ofAdd 1 = 1 := by decide
    have h1 : (Multiplicative.ofAdd 1 : Cyc 2) ≠ 1 := by decide
    rcases key x with rfl | rfl <;> rcases key y with rfl | rfl <;> simp [h1, h2, hσ]

theorem act_gen {N : Type*} [Group N] (σ : MulAut N) (hσ : σ * σ = 1) :
    act σ hσ (Multiplicative.ofAdd 1) = σ :=
  by
  change (if (Multiplicative.ofAdd 1 : Cyc 2) = 1 then 1 else σ) = σ
  exact ite_eq_right (by decide)

def s1 : MulAut V4 where
  toFun v := Multiplicative.ofAdd (v.toAdd.2, v.toAdd.1)
  invFun v := Multiplicative.ofAdd (v.toAdd.2, v.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

def s2 : MulAut V4 where
  toFun v := Multiplicative.ofAdd (v.toAdd.1, v.toAdd.1 + v.toAdd.2)
  invFun v := Multiplicative.ofAdd (v.toAdd.1, v.toAdd.1 + v.toAdd.2)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

def s3 : MulAut V4 where
  toFun v := Multiplicative.ofAdd (v.toAdd.1 + v.toAdd.2, v.toAdd.2)
  invFun v := Multiplicative.ofAdd (v.toAdd.1 + v.toAdd.2, v.toAdd.2)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

theorem s1_sq : s1 * s1 = 1 := MulEquiv.ext (by decide)
theorem s2_sq : s2 * s2 = 1 := MulEquiv.ext (by decide)
theorem s3_sq : s3 * s3 = 1 := MulEquiv.ext (by decide)

abbrev f1 := act s1 s1_sq
abbrev f2 := act s2 s2_sq
abbrev f3 := act s3 s3_sq

/-- The map from `D₄` determined by the images of the rotation and of a reflection. -/
def dmap {G : Type*} [Group G] (R S : G) : DihedralGroup 4 → G
  | .r i => R ^ ZMod.val (n := 4) i
  | .sr i => S * R ^ ZMod.val (n := 4) i

theorem dihedral_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] (R S : G)
    (hm : ∀ x y, dmap R S (x * y) = dmap R S x * dmap R S y)
    (hi : Function.Injective (dmap R S)) (hc : Fintype.card G = 8) :
    Nonempty (G ≃* DihedralGroup 4) := by
  have hb : Function.Bijective (dmap R S) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, by rw [hc]; rfl⟩
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' (dmap R S) hm) hb).symm⟩

def v (x y : ZMod 2) : V4 := Multiplicative.ofAdd (x, y)
def b : Cyc 2 := Multiplicative.ofAdd 1

theorem iso1 : Nonempty (V4 ⋊[f1] Cyc 2 ≃* DihedralGroup 4) :=
  dihedral_of ⟨v 1 0, b⟩ ⟨v 1 0, 1⟩ (by decide) (by decide) (by decide)

theorem iso2 : Nonempty (V4 ⋊[f2] Cyc 2 ≃* DihedralGroup 4) :=
  dihedral_of ⟨v 1 0, b⟩ ⟨v 1 0, 1⟩ (by decide) (by decide) (by decide)

theorem iso3 : Nonempty (V4 ⋊[f3] Cyc 2 ≃* DihedralGroup 4) :=
  dihedral_of ⟨v 0 1, b⟩ ⟨v 0 1, 1⟩ (by decide) (by decide) (by decide)

theorem aut_trivial_of_card_le_two {N : Type*} [Group N] [Finite N] (h : Nat.card N ≤ 2)
    (α : MulAut N) : α = 1 := by
  classical
  haveI := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card] at h
  refine MulEquiv.ext fun x => ?_
  change α x = x
  by_cases hx : x = 1
  · rw [hx, map_one]
  · by_contra hne
    have h1 : α x ≠ 1 := fun e => hx (α.injective (e.trans (map_one α).symm))
    have : ({1, x, α x} : Finset N).card ≤ 2 := (Finset.card_le_univ _).trans h
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne)] at this
    · omega
    · simp [Ne.symm hx, Ne.symm h1]

/-- A nontrivial automorphism of a cyclic group of order 3 or 4 is inversion. -/
theorem aut_cyclic_small {N : Type*} [Group N] [IsCyclic N] (h : Nat.card N = 3 ∨ Nat.card N = 4)
    (α : MulAut N) (hα : α ≠ 1) (x : N) : α x = x⁻¹ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
  have hord : orderOf g = Nat.card N := orderOf_eq_card_of_forall_mem_zpowers hg
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  haveI : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have hmem : α g ∈ Submonoid.powers g := hfin.mem_powers_iff_mem_zpowers.2 (hg _)
  classical
  rw [hfin.mem_powers_iff_mem_range_orderOf, Finset.mem_image] at hmem
  obtain ⟨k, hk, hk'⟩ := hmem
  rw [Finset.mem_range] at hk
  have ho : orderOf (α g) = orderOf g := MulEquiv.orderOf_eq α g
  rw [← hk', orderOf_pow] at ho
  have hg1 : α g ≠ g := by
    intro e
    apply hα
    refine MulEquiv.ext fun y => ?_
    obtain ⟨n, rfl⟩ := hg y
    change α (g ^ n) = g ^ n
    rw [map_zpow, e]
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hg1 (by rw [← hk', pow_one])
  have hkg : k = orderOf g - 1 := by
    rcases h with h | h <;> rw [hord, h] at hk ho ⊢
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · norm_num at ho
      · exact absurd rfl hk1
      · rfl
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · norm_num at ho
      · exact absurd rfl hk1
      · have h2 : Nat.gcd 4 2 = 2 := by decide
        rw [h2] at ho; omega
      · rfl
  have hinv : α g = g⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hk', ← pow_succ, hkg, Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
  obtain ⟨n, rfl⟩ := hg x
  change α (g ^ n) = (g ^ n)⁻¹
  rw [map_zpow, hinv, inv_zpow]

theorem action_unique {N H : Type*} [Group N] [Group H] [IsCyclic N]
    (hN : Nat.card N = 3 ∨ Nat.card N = 4) (hH : Nat.card H = 2)
    (f f' : H →* MulAut N) (hf : f ≠ 1) (hf' : f' ≠ 1) : f = f' := by
  obtain ⟨y, hy, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).1 hH
  have key : ∀ g : H →* MulAut N, g ≠ 1 → g y ≠ 1 := by
    intro g hg e
    apply hg
    refine MonoidHom.ext fun h => ?_
    by_cases h1 : h = 1
    · rw [h1, map_one, MonoidHom.one_apply]
    · rw [huniq h h1, e, MonoidHom.one_apply]
  refine MonoidHom.ext fun h => ?_
  by_cases h1 : h = 1
  · rw [h1, map_one, map_one]
  · rw [huniq h h1]
    refine MulEquiv.ext fun x => ?_
    rw [aut_cyclic_small hN _ (key f hf), aut_cyclic_small hN _ (key f' hf')]

def m2 : MulAut (Cyc 7) where
  toFun x := x ^ 2
  invFun x := x ^ 4
  left_inv := by decide
  right_inv := by decide
  map_mul' x y := mul_pow x y 2

def m4 : MulAut (Cyc 7) := m2 * m2

def g7 : Cyc 3 →* MulAut (Cyc 7) where
  toFun h := m2 ^ h.toAdd.val
  map_one' := rfl
  map_mul' x y := by
    have h3 : m2 ^ 3 = 1 := MulEquiv.ext (by decide)
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ h3]

def g7' : Cyc 3 →* MulAut (Cyc 7) where
  toFun h := m4 ^ h.toAdd.val
  map_one' := rfl
  map_mul' x y := by
    have h3 : m4 ^ 3 = 1 := MulEquiv.ext (by decide)
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ h3]

def e7 : Cyc 7 ⋊[g7] Cyc 3 ≃ Cyc 7 ⋊[g7'] Cyc 3 where
  toFun p := ⟨p.left, p.right ^ 2⟩
  invFun p := ⟨p.left, p.right ^ 2⟩
  left_inv := by decide
  right_inv := by decide

theorem iso7 : Nonempty (Cyc 7 ⋊[g7] Cyc 3 ≃* Cyc 7 ⋊[g7'] Cyc 3) := by
  have h : ∀ (n n' : Cyc 7) (h h' : Cyc 3),
      e7 (⟨n, h⟩ * ⟨n', h'⟩) = e7 ⟨n, h⟩ * e7 ⟨n', h'⟩ := by
    have key : ∀ (n' : Cyc 7) (h : Cyc 3), g7' (h ^ 2) n' = g7 h n' := by decide
    intro n n' h h'
    refine SemidirectProduct.ext ?_ ?_
    · change n * g7 h n' = n * g7' (h ^ 2) n'
      rw [key]
    · exact mul_pow h h' 2
  exact ⟨{ e7 with map_mul' := fun x y => h x.left y.left x.right y.right }⟩

theorem aut_V4_involution_table : ∀ a c : V4, ∀ p : V4 → V4, p (v 1 0) = a → p (v 0 1) = c →
    (∀ x y, p (x * y) = p x * p y) → (∀ x, p (p x) = x) → (¬ ∀ x, p x = x) →
    (p (v 1 0) = s1 (v 1 0) ∧ p (v 0 1) = s1 (v 0 1)) ∨
    (p (v 1 0) = s2 (v 1 0) ∧ p (v 0 1) = s2 (v 0 1)) ∨
    (p (v 1 0) = s3 (v 1 0) ∧ p (v 0 1) = s3 (v 0 1)) := by
  intro a c p ha hc hm hi hn
  have h1 : ∀ x : V4, x = 1 ∨ x = v 1 0 ∨ x = v 0 1 ∨ x = v 1 0 * v 0 1 := by decide
  have hp1 : p 1 = 1 := by
    have := hm 1 1
    rw [one_mul] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  have hp : ∀ x, p x = if x = 1 then 1 else if x = v 1 0 then a else
      if x = v 0 1 then c else a * c := by
    intro x
    rcases h1 x with rfl | rfl | rfl | rfl
    · simpa using hp1
    · rw [ite_eq_right (by decide), ite_eq_left rfl, ha]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hc]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), hm, ha, hc]
  have key : ∀ a c : V4,
      let q : V4 → V4 := fun x => if x = 1 then 1 else if x = v 1 0 then a else
        if x = v 0 1 then c else a * c
      (∀ x, q (q x) = x) → (¬ ∀ x, q x = x) →
      (a = s1 (v 1 0) ∧ c = s1 (v 0 1)) ∨ (a = s2 (v 1 0) ∧ c = s2 (v 0 1)) ∨
      (a = s3 (v 1 0) ∧ c = s3 (v 0 1)) := by decide
  have := key a c (fun x => by
      show (fun x => if x = 1 then 1 else if x = v 1 0 then a else
        if x = v 0 1 then c else a * c) _ = x
      have e : (fun x => if x = 1 then 1 else if x = v 1 0 then a else
        if x = v 0 1 then c else a * c) = p := (funext hp).symm
      rw [e]; exact hi x)
    (fun h => hn fun x => (hp x).trans (h x))
  rw [ha, hc]; exact this

/-- tech.build-a-semidirect-product.false-different-actions-give-different-groups.witness -/
theorem different_actions_same_group :
    (∀ α : MulAut V4, orderOf α = 2 ↔ α = s1 ∨ α = s2 ∨ α = s3) ∧
    (s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3) ∧
    (∀ σ ∈ [s1, s2, s3], ∀ τ ∈ [s1, s2, s3], ∃ β : MulAut V4, β * σ * β⁻¹ = τ) ∧
    (f1 ≠ 1 ∧ f2 ≠ 1 ∧ f3 ≠ 1 ∧ f1 ≠ f2 ∧ f1 ≠ f3 ∧ f2 ≠ f3) ∧
    (∀ f ∈ [f1, f2, f3], Nat.card (V4 ⋊[f] Cyc 2) = 8 ∧ (∃ x y : V4 ⋊[f] Cyc 2, x * y ≠ y * x) ∧
      (Finset.univ.filter fun g : V4 ⋊[f] Cyc 2 => g * g = 1 ∧ g ≠ 1).card = 5 ∧
      Nonempty (V4 ⋊[f] Cyc 2 ≃* DihedralGroup 4)) ∧
    (¬ ∀ (N H : Type) [Group N] [Group H] (f f' : H →* MulAut N), f ≠ 1 → f' ≠ 1 → f ≠ f' →
      IsEmpty (N ⋊[f] H ≃* N ⋊[f'] H)) ∧
    (∀ (N H : Type*) [Group N] [Group H] [Finite N] [Finite H],
      Nat.card N * Nat.card H < 8 → ∀ f f' : H →* MulAut N, f ≠ 1 → f' ≠ 1 → f = f') ∧
    (∀ (N H : Type*) [Group N] [Group H] [IsCyclic N] [Finite N] [Finite H],
      Nat.card N * Nat.card H = 8 → ∀ f f' : H →* MulAut N, f ≠ 1 → f' ≠ 1 → f = f') ∧
    (g7 ≠ 1 ∧ g7' ≠ 1 ∧ g7 ≠ g7' ∧ (∀ x, g7 (Multiplicative.ofAdd 1) x = x ^ 2) ∧
      (∀ x, g7' (Multiplicative.ofAdd 1) x = x ^ 4) ∧
      Nonempty (Cyc 7 ⋊[g7] Cyc 3 ≃* Cyc 7 ⋊[g7'] Cyc 3)) := by
  have d12 : s1 ≠ s2 := fun h => absurd (DFunLike.congr_fun h (v 1 0)) (by decide)
  have d13 : s1 ≠ s3 := fun h => absurd (DFunLike.congr_fun h (v 1 0)) (by decide)
  have d23 : s2 ≠ s3 := fun h => absurd (DFunLike.congr_fun h (v 1 0)) (by decide)
  have n1 : s1 ≠ 1 := fun h => absurd (DFunLike.congr_fun h (v 1 0)) (by decide)
  have n2 : s2 ≠ 1 := fun h => absurd (DFunLike.congr_fun h (v 1 0)) (by decide)
  have n3 : s3 ≠ 1 := fun h => absurd (DFunLike.congr_fun h (v 0 1)) (by decide)
  have hne : ∀ (σ τ : MulAut V4) (hσ : σ * σ = 1) (hτ : τ * τ = 1), σ ≠ τ →
      act σ hσ ≠ act τ hτ := by
    intro σ τ hσ hτ h e
    have := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
    rw [act_gen, act_gen] at this
    exact h this
  have hne1 : ∀ (σ : MulAut V4) (hσ : σ * σ = 1), σ ≠ 1 → act σ hσ ≠ 1 := by
    intro σ hσ h e
    have := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
    rw [act_gen] at this
    exact h this
  have hf12 : f1 ≠ f2 := hne _ _ _ _ d12
  have conj : ∀ σ ∈ [s1, s2, s3], ∀ τ ∈ [s1, s2, s3], ∃ β : MulAut V4, β * σ * β⁻¹ = τ := by
    have key : ∀ β σ τ : MulAut V4, (∀ x, β (σ x) = τ (β x)) → β * σ * β⁻¹ = τ :=
      fun β σ τ h => mul_inv_eq_of_eq_mul (MulEquiv.ext h)
    intro σ hσ τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ hτ
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl
    exacts [⟨1, key _ _ _ (by decide)⟩, ⟨s3, key _ _ _ (by decide)⟩, ⟨s2, key _ _ _ (by decide)⟩,
      ⟨s3, key _ _ _ (by decide)⟩, ⟨1, key _ _ _ (by decide)⟩, ⟨s1, key _ _ _ (by decide)⟩,
      ⟨s2, key _ _ _ (by decide)⟩, ⟨s1, key _ _ _ (by decide)⟩, ⟨1, key _ _ _ (by decide)⟩]
  refine ⟨?_, ⟨d12, d13, d23⟩, conj, ⟨hne1 _ _ n1, hne1 _ _ n2, hne1 _ _ n3, hf12, hne _ _ _ _ d13,
    hne _ _ _ _ d23⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    constructor
    · intro h
      have h2 : α * α = 1 := by
        have := pow_orderOf_eq_one α
        rwa [h, pow_two] at this
      have h1 : α ≠ 1 := by
        intro e; rw [e, orderOf_one] at h; omega
      have gen : ∀ x : V4, x = 1 ∨ x = v 1 0 ∨ x = v 0 1 ∨ x = v 1 0 * v 0 1 := by decide
      have ext2 : ∀ σ : MulAut V4, α (v 1 0) = σ (v 1 0) → α (v 0 1) = σ (v 0 1) → α = σ := by
        intro σ e1 e2
        refine MulEquiv.ext fun x => ?_
        rcases gen x with rfl | rfl | rfl | rfl
        · rw [map_one, map_one]
        · exact e1
        · exact e2
        · rw [map_mul, map_mul, e1, e2]
      rcases aut_V4_involution_table (α (v 1 0)) (α (v 0 1)) α rfl rfl (map_mul α)
        (fun x => DFunLike.congr_fun h2 x) (fun e => h1 (MulEquiv.ext e)) with e | e | e
      · exact Or.inl (ext2 _ e.1 e.2)
      · exact Or.inr (Or.inl (ext2 _ e.1 e.2))
      · exact Or.inr (Or.inr (ext2 _ e.1 e.2))
    · rintro (rfl | rfl | rfl)
      · exact orderOf_eq_prime (by rw [pow_two, s1_sq]) n1
      · exact orderOf_eq_prime (by rw [pow_two, s2_sq]) n2
      · exact orderOf_eq_prime (by rw [pow_two, s3_sq]) n3
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by decide, by decide, iso1⟩
    · refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by decide, by decide, iso2⟩
    · refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by decide, by decide, iso3⟩
  · intro h
    obtain ⟨a⟩ := iso1
    obtain ⟨c⟩ := iso2
    exact (h V4 (Cyc 2) f1 f2 (hne1 _ _ n1) (hne1 _ _ n2) hf12).false (a.trans c.symm)
  · intro N H _ _ _ _ hc f f' hf hf'
    have hH : Nat.card H ≠ 1 := by
      intro h
      haveI : Subsingleton H := (Nat.card_eq_one_iff_unique.1 h).1
      exact hf (MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one])
    have hN : ¬ Nat.card N ≤ 2 := fun h =>
      hf (MonoidHom.ext fun x => aut_trivial_of_card_le_two h _)
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hH2 : 2 ≤ Nat.card H := by omega
    have h3 : Nat.card N = 3 := by
      have := Nat.mul_le_mul_left (Nat.card N) hH2
      omega
    have h2 : Nat.card H = 2 := by
      rw [h3] at hc; omega
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : IsCyclic N := isCyclic_of_prime_card h3
    exact action_unique (Or.inl h3) h2 f f' hf hf'
  · intro N H _ _ _ _ _ hc f f' hf hf'
    have hH : Nat.card H ≠ 1 := by
      intro h
      haveI : Subsingleton H := (Nat.card_eq_one_iff_unique.1 h).1
      exact hf (MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one])
    have hN : ¬ Nat.card N ≤ 2 := fun h =>
      hf (MonoidHom.ext fun x => aut_trivial_of_card_le_two h _)
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hH2 : 2 ≤ Nat.card H := by omega
    have hN4 : Nat.card N ≤ 4 := by
      have := Nat.mul_le_mul_left (Nat.card N) hH2
      omega
    have h4 : Nat.card N = 4 := by
      rcases (show Nat.card N = 3 ∨ Nat.card N = 4 by omega) with h | h
      · rw [h] at hc; omega
      · exact h
    have h2 : Nat.card H = 2 := by
      rw [h4] at hc; omega
    exact action_unique (Or.inr h4) h2 f f' hf hf'
  · have a : ∀ x : Cyc 7, g7 (Multiplicative.ofAdd 1) x = x ^ 2 := by decide
    have c : ∀ x : Cyc 7, g7' (Multiplicative.ofAdd 1) x = x ^ 4 := by decide
    refine ⟨?_, ?_, ?_, a, c, iso7⟩
    · intro e
      have := DFunLike.congr_fun (DFunLike.congr_fun e (Multiplicative.ofAdd 1))
        (Multiplicative.ofAdd 1)
      rw [a] at this
      exact absurd this (by decide)
    · intro e
      have := DFunLike.congr_fun (DFunLike.congr_fun e (Multiplicative.ofAdd 1))
        (Multiplicative.ofAdd 1)
      rw [c] at this
      exact absurd this (by decide)
    · intro e
      have := DFunLike.congr_fun (DFunLike.congr_fun e (Multiplicative.ofAdd 1))
        (Multiplicative.ofAdd 1)
      rw [a, c] at this
      exact absurd this (by decide)

/-! ### Extensions need not split -/

/-- If `N` is all of `G` or trivial, `G` is a semidirect product of `N` and `G ⧸ N`. -/
theorem split_of_trivial_normal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : N = ⊥ ∨ N = ⊤) : ∃ f : G ⧸ N →* MulAut N, Nonempty (G ≃* N ⋊[f] (G ⧸ N)) := by
  refine ⟨1, ?_⟩
  suffices Nonempty (G ≃* N × (G ⧸ N)) from
    this.map fun e => e.trans SemidirectProduct.mulEquivProd.symm
  rcases h with rfl | rfl
  · exact ⟨QuotientGroup.quotientBot.symm.trans MulEquiv.uniqueProd.symm⟩
  · haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    letI : Unique (G ⧸ (⊤ : Subgroup G)) := uniqueOfSubsingleton 1
    exact ⟨Subgroup.topEquiv.symm.trans MulEquiv.prodUnique.symm⟩

theorem two_involutions {N H : Type*} [Group N] [Group H] (f : H →* MulAut N)
    (n : N) (h : H) (hn : n * n = 1) (hn1 : n ≠ 1) (hh : h * h = 1) (hh1 : h ≠ 1) :
    ∃ x y : N ⋊[f] H, x ≠ y ∧ (x * x = 1 ∧ x ≠ 1) ∧ (y * y = 1 ∧ y ≠ 1) := by
  refine ⟨SemidirectProduct.inl n, SemidirectProduct.inr h, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e
    have := congrArg SemidirectProduct.right e
    rw [SemidirectProduct.right_inl, SemidirectProduct.right_inr] at this
    exact hh1 this.symm
  · rw [← map_mul, hn, map_one]
  · intro e
    exact hn1 (SemidirectProduct.inl_injective (e.trans (map_one _).symm))
  · rw [← map_mul, hh, map_one]
  · intro e
    exact hh1 (SemidirectProduct.inr_injective (e.trans (map_one _).symm))

def mu3 : MulAut (Cyc 4) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := by decide
  right_inv := by decide
  map_mul' x y := mul_inv x y

theorem mu3_sq : mu3 * mu3 = 1 := MulEquiv.ext (by decide)

abbrev Q8 := QuaternionGroup 2

/-- tech.build-a-semidirect-product.false-every-extension-splits.witness -/
theorem extension_need_not_split :
    (let N : Subgroup (Cyc 4) := Subgroup.zpowers (Multiplicative.ofAdd 2)
     Nat.card N = 2 ∧ Nat.card (Cyc 4 ⧸ N) = 2 ∧ Nonempty (Cyc 4 ⧸ N ≃* Cyc 2) ∧
     Nat.card (MulAut (Cyc 2)) = 1 ∧
     (∀ f : Cyc 2 →* MulAut (Cyc 2), Nonempty (Cyc 2 ⋊[f] Cyc 2 ≃* Cyc 2 × Cyc 2) ∧
        ∀ x : Cyc 2 ⋊[f] Cyc 2, x ^ 2 = 1) ∧
     orderOf (Multiplicative.ofAdd 1 : Cyc 4) = 4 ∧
     (∀ x : Cyc 4, orderOf x = 2 → x ∈ N) ∧
     ∀ f : Cyc 4 ⧸ N →* MulAut N, IsEmpty (Cyc 4 ≃* N ⋊[f] (Cyc 4 ⧸ N))) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (H : Type) [Group H],
      Nonempty (G ⧸ N ≃* H) → ∃ f : H →* MulAut N, Nonempty (G ≃* N ⋊[f] H)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ (N : Subgroup G) [N.Normal],
      (N = ⊥ ∨ N = ⊤) ∧ ∃ f : G ⧸ N →* MulAut N, Nonempty (G ≃* N ⋊[f] (G ⧸ N))) ∧
    (let I : Subgroup Q8 := Subgroup.zpowers (QuaternionGroup.a 1)
     I.Normal ∧ Nat.card I = 4 ∧ Nat.card (Q8 ⧸ I) = 2 ∧
     (∀ g : Q8, g ∉ I → orderOf g = 4 ∧ g ^ 2 ∈ I) ∧
     (∀ K : Subgroup Q8, Nat.card K = 2 → K ≤ I) ∧
     (Finset.univ.filter fun g : Q8 => g * g = 1 ∧ g ≠ 1).card = 1 ∧
     (∀ f : Cyc 2 →* MulAut (Cyc 4), IsEmpty (Q8 ≃* Cyc 4 ⋊[f] Cyc 2)) ∧
     (Finset.univ.filter fun g : Cyc 4 ⋊[(1 : Cyc 2 →* MulAut (Cyc 4))] Cyc 2 =>
        g * g = 1 ∧ g ≠ 1).card = 3 ∧
     (∀ x, act mu3 mu3_sq (Multiplicative.ofAdd 1) x = x⁻¹) ∧
     (Finset.univ.filter fun g : Cyc 4 ⋊[act mu3 mu3_sq] Cyc 2 => g * g = 1 ∧ g ≠ 1).card = 5) := by
  have hN2 : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd 2 : Cyc 4)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have hQ2 : Nat.card (Cyc 4 ⧸ Subgroup.zpowers (Multiplicative.ofAdd 2 : Cyc 4)) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.zpowers (Multiplicative.ofAdd 2 : Cyc 4))
    rw [hN2, show Nat.card (Cyc 4) = 4 by simp] at h
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) h.symm
  have h1 : orderOf (Multiplicative.ofAdd 1 : Cyc 4) = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  have triv : ∀ (N : Type) [Group N] [Finite N], Nat.card N = 2 → ∀ α : MulAut N, α = 1 :=
    fun N _ _ h α => aut_trivial_of_card_le_two h.le α
  have nosplit : ∀ (N H : Type) [Group N] [Group H] [Finite N],
      Nat.card N = 2 → Nat.card H = 2 → ∀ (f : H →* MulAut N) (x : N ⋊[f] H), x ^ 2 = 1 := by
    intro N H _ _ _ hN hH f x
    have hf : f = 1 := MonoidHom.ext fun h => triv N hN _
    subst hf
    apply (SemidirectProduct.mulEquivProd (N := N) (G := H)).injective
    rw [map_pow, map_one]
    refine Prod.ext ?_ ?_
    · rw [Prod.pow_fst, ← hN]; exact pow_card_eq_one'
    · rw [Prod.pow_snd, ← hH]; exact pow_card_eq_one'
  have noC4 : ∀ (N H : Type) [Group N] [Group H] [Finite N],
      Nat.card N = 2 → Nat.card H = 2 → ∀ f : H →* MulAut N, IsEmpty (Cyc 4 ≃* N ⋊[f] H) := by
    intro N H _ _ _ hN hH f
    refine ⟨fun e => ?_⟩
    have := nosplit N H hN hH f (e (Multiplicative.ofAdd 1))
    rw [← map_pow, ← map_one e] at this
    exact absurd (e.injective this) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    refine ⟨hN2, hQ2, ⟨mulEquivOfPrimeCardEq (p := 2) hQ2 (by simp)⟩, ?_, ?_, h1, ?_,
      noC4 _ _ hN2 hQ2⟩
    · rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a c => by rw [triv (Cyc 2) (by simp) a, triv (Cyc 2) (by simp) c]⟩, ⟨1⟩⟩
    · intro f
      have hf : f = 1 := MonoidHom.ext fun h => triv (Cyc 2) (by simp) _
      refine ⟨?_, nosplit _ _ (by simp) (by simp) f⟩
      subst hf
      exact ⟨SemidirectProduct.mulEquivProd⟩
    · intro x hx
      have h2 : x ^ 2 = 1 := by
        have := pow_orderOf_eq_one x
        rwa [hx] at this
      have h3 : ∀ x : Cyc 4, x ^ 2 = 1 → x = 1 ∨ x = Multiplicative.ofAdd 2 := by decide
      rcases h3 x h2 with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  · intro h
    obtain ⟨f, ⟨e⟩⟩ := h (Cyc 4) (Subgroup.zpowers (Multiplicative.ofAdd 2)) _
      ⟨MulEquiv.refl _⟩
    exact (noC4 _ _ hN2 hQ2 f).false e
  · intro G _ _ hG N _
    have hN : N = ⊥ ∨ N = ⊤ := by
      have hd : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
      have hpos : 0 < Nat.card G := Nat.card_pos
      have : Nat.card N = 1 ∨ Nat.card N = Nat.card G := by
        have hle := Nat.le_of_dvd hpos hd
        have hNpos : 0 < Nat.card N := Nat.card_pos
        rcases (show Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 by omega) with h | h | h <;>
          rw [h] at hd hle ⊢
        · omega
        · omega
        · rcases (show Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 3 by omega) with h' | h' | h'
          · exact Or.inl h'
          · rw [h'] at hd; omega
          · exact Or.inr h'
      rcases this with h | h
      · exact Or.inl (Subgroup.card_eq_one.1 h)
      · exact Or.inr (Subgroup.eq_top_of_card_eq N h)
    exact ⟨hN, split_of_trivial_normal N hN⟩
  · dsimp only
    have hI4 : Nat.card (Subgroup.zpowers (QuaternionGroup.a 1 : Q8)) = 4 := by
      rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
    have hQ : Nat.card (Q8 ⧸ Subgroup.zpowers (QuaternionGroup.a 1 : Q8)) = 2 := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (Subgroup.zpowers (QuaternionGroup.a 1 : Q8))
      rw [hI4, show Nat.card Q8 = 8 by
        rw [Nat.card_eq_fintype_card, QuaternionGroup.card]] at h
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) h.symm
    have hmem : ∀ i : ZMod 4, (QuaternionGroup.a i : Q8) ∈
        Subgroup.zpowers (QuaternionGroup.a 1 : Q8) := by
      intro i
      refine ⟨(ZMod.val (n := 4) i : ℤ), ?_⟩
      have : ∀ i : ZMod 4, (QuaternionGroup.a 1 : Q8) ^ (ZMod.val (n := 4) i) =
          QuaternionGroup.a i := by decide
      simp only [zpow_natCast]
      exact this i
    have hout : ∀ g : Q8, g ∉ Subgroup.zpowers (QuaternionGroup.a 1 : Q8) →
        orderOf g = 4 ∧ g ^ 2 ∈ Subgroup.zpowers (QuaternionGroup.a 1 : Q8) := by
      intro g hg
      rcases g with i | i
      · exact absurd (hmem i) hg
      · refine ⟨QuaternionGroup.orderOf_xa i, ?_⟩
        have : ∀ i : ZMod 4, (QuaternionGroup.xa i : Q8) ^ 2 = QuaternionGroup.a 2 := by decide
        have e : (QuaternionGroup.xa i : Q8) ^ 2 = QuaternionGroup.a 2 := this i
        rw [e]; exact hmem _
    have hinv1 : (Finset.univ.filter fun g : Q8 => g * g = 1 ∧ g ≠ 1).card = 1 := by decide
    refine ⟨Subgroup.normal_of_index_eq_two hQ, hI4, hQ, hout, ?_, hinv1, ?_, by decide, ?_,
      by decide⟩
    · intro K hK g hg
      by_contra hgI
      have h2 : g ^ 2 = 1 := by
        have : (⟨g, hg⟩ : K) ^ Nat.card K = 1 := pow_card_eq_one'
        rw [hK] at this
        exact congrArg Subtype.val this
      have h4 := (hout g hgI).1
      have := orderOf_le_of_pow_eq_one (by norm_num) h2
      omega
    · intro f
      refine ⟨fun e => ?_⟩
      obtain ⟨x, y, hxy, hx, hy⟩ := two_involutions f (Multiplicative.ofAdd (2 : ZMod 4))
        (Multiplicative.ofAdd (1 : ZMod 2)) (by decide) (by decide) (by decide) (by decide)
      have key : ∀ z : Cyc 4 ⋊[f] Cyc 2, z * z = 1 ∧ z ≠ 1 → e.symm z = QuaternionGroup.a 2 := by
        intro z hz
        have h : ∀ g : Q8, g * g = 1 → g ≠ 1 → g = QuaternionGroup.a 2 := by decide
        refine h _ (by rw [← map_mul, hz.1, map_one]) fun c => hz.2 ?_
        exact e.symm.injective (c.trans (map_one e.symm).symm)
      exact hxy (e.symm.injective ((key x hx).trans (key y hy).symm))
    · intro x
      rw [act_gen]; rfl

/-! ### Nontrivial automorphisms -/

theorem action_trivial_of_coprime {N H : Type*} [Group N] [Group H]
    (hc : (Nat.card H).Coprime (Nat.card (MulAut N))) (f : H →* MulAut N) : f = 1 := by
  refine MonoidHom.ext fun h => ?_
  have h1 : orderOf (f h) ∣ Nat.card H := (orderOf_map_dvd f h).trans (orderOf_dvd_natCard h)
  have h2 : orderOf (f h) ∣ Nat.card (MulAut N) := orderOf_dvd_natCard _
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc h1 h2)

theorem card_aut_cyc (n : ℕ) [NeZero n] : Nat.card (MulAut (Cyc n)) = n.totient := by
  have hc : Nat.card (Cyc n) = n := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  rw [Nat.card_congr (IsCyclic.mulAutMulEquiv (Cyc n)).toEquiv, hc,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem exists_involution_aut {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 3 ∨ Nat.card N = 4) : ∃ σ : MulAut N, σ * σ = 1 ∧ σ ≠ 1 := by
  have hcomm : ∀ a c : N, a * c = c * a := comm_of_card_lt_six (by omega)
  by_cases h : ∀ x : N, x⁻¹ = x
  · have h4 : Nat.card N = 4 := by
      rcases hN with h3 | h4
      · exfalso
        haveI : Nontrivial N := Finite.one_lt_card_iff_nontrivial.1 (by omega)
        obtain ⟨x, hx⟩ := exists_ne (1 : N)
        have h2 : orderOf x ∣ 2 := by
          refine orderOf_dvd_of_pow_eq_one ?_
          rw [pow_two]
          conv_lhs => arg 1; rw [← h x]
          exact inv_mul_cancel x
        have h3' : orderOf x ∣ 3 := h3 ▸ orderOf_dvd_natCard x
        exact hx (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
          (show Nat.Coprime 2 3 by decide) h2 h3'))
      · exact h4
    haveI : IsKleinFour N := by
      refine ⟨h4, ?_⟩
      refine (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_)
        |>.resolve_left fun e => ?_
      · rw [pow_two]
        conv_lhs => arg 1; rw [← h x]
        exact inv_mul_cancel x
      · rw [Monoid.exp_eq_one_iff] at e
        have := Nat.card_of_subsingleton (1 : N)
        omega
    haveI : IsKleinFour V4 := ⟨by simp, by
      refine (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one
        (G := V4) (by decide)) |>.resolve_left fun e => ?_
      rw [Monoid.exp_eq_one_iff] at e
      exact absurd (Subsingleton.elim (v 1 0) 1) (by decide)⟩
    obtain ⟨e⟩ : Nonempty (V4 ≃* N) := IsKleinFour.nonempty_mulEquiv
    refine ⟨(e.symm.trans s1).trans e, MulEquiv.ext fun x => ?_, fun c => ?_⟩
    · have : ∀ y : V4, s1 (s1 y) = y := by decide
      change e (s1 (e.symm (e (s1 (e.symm x))))) = x
      rw [e.symm_apply_apply, this, e.apply_symm_apply]
    · have := DFunLike.congr_fun c (e (v 1 0))
      change e (s1 (e.symm (e (v 1 0)))) = e (v 1 0) at this
      rw [e.symm_apply_apply] at this
      exact absurd (e.injective this) (by decide)
  · refine ⟨{ Equiv.inv N with map_mul' := fun x y => ?_ }, MulEquiv.ext fun x => inv_inv x,
      fun c => h fun x => DFunLike.congr_fun c x⟩
    change (x * y)⁻¹ = x⁻¹ * y⁻¹
    rw [mul_inv_rev, hcomm]

/-- tech.build-a-semidirect-product.false-nontrivial-automorphisms-give-a-nonabelian-product.witness -/
theorem nontrivial_automorphisms_not_enough :
    (Nat.card (MulAut (Cyc 3)) = 2 ∧ (∀ f : Cyc 3 →* MulAut (Cyc 3), f = 1 ∧
        Nonempty (Cyc 3 ⋊[f] Cyc 3 ≃* Cyc 3 × Cyc 3) ∧
        ∀ x y : Cyc 3 ⋊[f] Cyc 3, x * y = y * x)) ∧
    (¬ ∀ (N H : Type) [Group N] [Group H] [Nontrivial N] [Nontrivial H] [Nontrivial (MulAut N)],
      ∃ f : H →* MulAut N, f ≠ 1) ∧
    (∀ (N H : Type*) [Group N] [Group H] [Finite N] [Finite H], 1 < Nat.card H →
      (∃ α : MulAut N, α ≠ 1) → Nat.card N * Nat.card H < 9 → ∃ f : H →* MulAut N, f ≠ 1) ∧
    ((Nat.card (MulAut (Cyc 5)) = 4) ∧ (∀ f : Cyc 3 →* MulAut (Cyc 5), f = 1) ∧
      (∀ f : Cyc 5 →* MulAut (Cyc 3), f = 1)) ∧
    (∀ (N H : Type*) [Group N] [Group H] (f : H →* MulAut N),
      (∀ h, orderOf (f h) ∣ orderOf h) ∧ Nonempty (H ⧸ f.ker ≃* f.range) ∧
      Nat.card f.range ∣ Nat.card H ∧ Nat.card f.range ∣ Nat.card (MulAut N) ∧
      (Finite H → f ≠ 1 → ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card H ∧ ∃ α ∈ f.range, orderOf α = p)) := by
  have h3 : Nat.card (MulAut (Cyc 3)) = 2 := by
    rw [card_aut_cyc]; decide
  have h5 : Nat.card (MulAut (Cyc 5)) = 4 := by
    rw [card_aut_cyc]; decide
  have c3 : Nat.card (Cyc 3) = 3 := by simp
  have c5 : Nat.card (Cyc 5) = 5 := by simp
  have t33 : ∀ f : Cyc 3 →* MulAut (Cyc 3), f = 1 :=
    action_trivial_of_coprime (by rw [c3, h3]; decide)
  refine ⟨⟨h3, fun f => ?_⟩, ?_, ?_, ⟨h5, action_trivial_of_coprime (by rw [c3, h5]; decide),
    action_trivial_of_coprime (by rw [c5, h3]; decide)⟩, ?_⟩
  · have hf := t33 f
    subst hf
    refine ⟨rfl, ⟨SemidirectProduct.mulEquivProd⟩, fun x y => ?_⟩
    apply (SemidirectProduct.mulEquivProd (N := Cyc 3) (G := Cyc 3)).injective
    rw [map_mul, map_mul, mul_comm]
  · intro h
    haveI : Nontrivial (MulAut (Cyc 3)) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    haveI : Nontrivial (Cyc 3) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨f, hf⟩ := h (Cyc 3) (Cyc 3)
    exact hf (t33 f)
  · intro N H _ _ _ _ hH ⟨α, hα⟩ hc
    have hN : ¬ Nat.card N ≤ 2 := fun h => hα (aut_trivial_of_card_le_two h α)
    have h2 : Nat.card H = 2 := by
      by_contra h
      have := Nat.mul_le_mul (show 3 ≤ Nat.card N by omega) (show 3 ≤ Nat.card H by omega)
      omega
    have hN34 : Nat.card N = 3 ∨ Nat.card N = 4 := by
      rw [h2] at hc; omega
    obtain ⟨σ, hσ, hσ1⟩ := exists_involution_aut hN34
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let e : H ≃* Cyc 2 := mulEquivOfPrimeCardEq (p := 2) h2 (by simp)
    refine ⟨(act σ hσ).comp e.toMonoidHom, fun c => hσ1 ?_⟩
    have := DFunLike.congr_fun c (e.symm (Multiplicative.ofAdd 1))
    rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      e.apply_symm_apply, act_gen] at this
    exact this
  · intro N H _ _ f
    have hr : Nat.card f.range ∣ Nat.card H := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
      exact Subgroup.card_quotient_dvd_card _
    refine ⟨fun h => orderOf_map_dvd f h, ⟨QuotientGroup.quotientKerEquivRange f⟩, hr,
      Subgroup.card_subgroup_dvd_card _, fun _ hf => ?_⟩
    haveI : Finite f.range := by
      exact Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    have h1 : Nat.card f.range ≠ 1 := by
      intro h
      rw [Subgroup.card_eq_one, MonoidHom.range_eq_bot_iff] at h
      exact hf h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := f.range) p hpd
    exact ⟨p, hp, hpd.trans hr, x.1, x.2, by rw [Subgroup.orderOf_coe, hx]⟩

/-! ### A property of each generator -/

/-- tech.check-on-generators.false-a-property-of-each-generator.witness -/
theorem property_of_generators :
    (let a : S3 := Equiv.swap 0 1
     let c : S3 := Equiv.swap 1 2
     Subgroup.closure {a, c} = ⊤ ∧ orderOf a = 2 ∧ orderOf c = 2 ∧ orderOf (a * c) = 3) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G), Subgroup.closure S = ⊤ → (∀ s ∈ S, s ^ 2 = 1) →
      ∀ g : G, g ^ 2 = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ S : Set G, Subgroup.closure S = ⊤ →
      (∀ s ∈ S, s ^ 2 = 1) → (∀ g : G, g ^ 2 = 1) ∧
        (Nat.card G = 1 ∨ Nat.card G = 2 ∨ IsKleinFour G)) ∧
    (let x : Equiv.Perm ℤ := Equiv.neg ℤ
     let y : Equiv.Perm ℤ := Equiv.subLeft 1
     (∀ n, x n = -n) ∧ (∀ n, y n = 1 - n) ∧ orderOf x = 2 ∧ orderOf y = 2 ∧
     (∀ n, (x * y) n = n - 1) ∧ orderOf (x * y) = 0 ∧ x * y ∈ Subgroup.closure {x, y}) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G), Subgroup.closure S = ⊤ → (∀ s ∈ S, IsOfFinOrder s) →
      ∀ g : G, IsOfFinOrder g) ∧
    (∀ (G : Type*) [Group G] (g h : G), g ^ 2 = 1 → h ^ 2 = 1 →
      ((g * h) ^ 2 = 1 ↔ g * h = h⁻¹ * g⁻¹) ∧ (h⁻¹ * g⁻¹ = h * g)) := by
  have hgen : Subgroup.closure ({Equiv.swap 0 1, Equiv.swap 1 2} : Set S3) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have key : ∀ g : S3, g = 1 ∨ g = Equiv.swap 0 1 ∨ g = Equiv.swap 1 2 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ g = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        g = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    have ha : (Equiv.swap 0 1 : S3) ∈ Subgroup.closure
        ({Equiv.swap 0 1, Equiv.swap 1 2} : Set S3) := Subgroup.subset_closure (Or.inl rfl)
    have hc : (Equiv.swap 1 2 : S3) ∈ Subgroup.closure
        ({Equiv.swap 0 1, Equiv.swap 1 2} : Set S3) := Subgroup.subset_closure (Or.inr rfl)
    rcases key g with h | h | h | h | h | h <;> rw [h]
    · exact one_mem _
    · exact ha
    · exact hc
    · exact mul_mem ha hc
    · exact mul_mem hc ha
    · exact mul_mem (mul_mem ha hc) ha
  have ha : orderOf (Equiv.swap 0 1 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hc : orderOf (Equiv.swap 1 2 : S3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hac : orderOf (Equiv.swap 0 1 * Equiv.swap 1 2 : S3) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have hx : orderOf (Equiv.neg ℤ : Equiv.Perm ℤ) = 2 := by
    refine orderOf_eq_prime (Equiv.ext fun n => ?_) fun h => ?_
    · change - -n = n; omega
    · have : (Equiv.neg ℤ) 1 = (1 : ℤ) := DFunLike.congr_fun h 1
      change -(1 : ℤ) = 1 at this
      omega
  have hy : orderOf (Equiv.subLeft 1 : Equiv.Perm ℤ) = 2 := by
    refine orderOf_eq_prime (Equiv.ext fun n => ?_) fun h => ?_
    · change 1 - (1 - n) = n; omega
    · have : (Equiv.subLeft (1 : ℤ)) 0 = (0 : ℤ) := DFunLike.congr_fun h 0
      change (1 : ℤ) - 0 = 0 at this
      omega
  have hxy : ∀ n : ℤ, (Equiv.neg ℤ * Equiv.subLeft 1 : Equiv.Perm ℤ) n = n - 1 := by
    intro n; change -(1 - n) = n - 1; omega
  have hinf : orderOf (Equiv.neg ℤ * Equiv.subLeft 1 : Equiv.Perm ℤ) = 0 := by
    rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    have hp : ∀ (k : ℕ) (m : ℤ),
        ((Equiv.neg ℤ * Equiv.subLeft 1 : Equiv.Perm ℤ) ^ k) m = m - k := by
      intro k
      induction k with
      | zero => intro m; simp
      | succ k ih =>
        intro m
        rw [pow_succ, Equiv.Perm.mul_apply, hxy, ih]; push_cast; ring
    have := hp n 0
    rw [h, Equiv.Perm.one_apply] at this
    omega
  have hmem : (Equiv.neg ℤ * Equiv.subLeft 1 : Equiv.Perm ℤ) ∈
      Subgroup.closure {Equiv.neg ℤ, Equiv.subLeft 1} :=
    mul_mem (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))
  refine ⟨⟨hgen, ha, hc, hac⟩, ?_, ?_, ⟨fun _ => rfl, fun _ => rfl, hx, hy, hxy, hinf, hmem⟩,
    ?_, ?_⟩
  · intro h
    have := h S3 {Equiv.swap 0 1, Equiv.swap 1 2} hgen (by
      rintro s (rfl | rfl) <;> decide) (Equiv.swap 0 1 * Equiv.swap 1 2)
    exact absurd this (by decide)
  · intro G _ _ hG S hS h2
    have hcomm : ∀ a c : G, a * c = c * a := comm_of_card_lt_six hG
    have hall : ∀ g : G, g ^ 2 = 1 := by
      intro g
      have : g ∈ Subgroup.closure S := by rw [hS]; trivial
      induction this using Subgroup.closure_induction with
      | mem x hx => exact h2 x hx
      | one => exact one_pow 2
      | mul x y _ _ hx hy => rw [(show Commute x y from hcomm x y).mul_pow, hx, hy, one_mul]
      | inv x _ hx => rw [inv_pow, hx, inv_one]
    refine ⟨hall, ?_⟩
    have hp : IsPGroup 2 G := fun g => ⟨1, by rw [pow_one]; exact hall g⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := hp.exists_card_eq
    have hn3 : n < 3 := by
      by_contra h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 3 ≤ n by omega)
      omega
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)
    · refine Or.inr (Or.inr ⟨hn, ?_⟩)
      refine (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one hall)
        |>.resolve_left fun e => ?_
      rw [Monoid.exp_eq_one_iff] at e
      have := Nat.card_of_subsingleton (1 : G)
      rw [hn] at this
      norm_num at this
  · intro h
    let x : Equiv.Perm ℤ := Equiv.neg ℤ
    let y : Equiv.Perm ℤ := Equiv.subLeft 1
    let K := Subgroup.closure ({x, y} : Set (Equiv.Perm ℤ))
    have := h K (Subtype.val ⁻¹' {x, y}) Subgroup.closure_closure_coe_preimage (by
      intro s hs
      rw [← Submonoid.isOfFinOrder_coe]
      rcases hs with hs | hs
      · rw [hs]; exact orderOf_pos_iff.1 (by change 0 < orderOf (Equiv.neg ℤ); omega)
      · rw [hs]; exact orderOf_pos_iff.1 (by change 0 < orderOf (Equiv.subLeft (1:ℤ)); omega))
      ⟨x * y, hmem⟩
    rw [← Submonoid.isOfFinOrder_coe] at this
    exact orderOf_eq_zero_iff.1 hinf this
  · intro G _ g h hg hh
    have gi : g⁻¹ = g := inv_eq_of_mul_eq_one_left (by rwa [← pow_two])
    have hi : h⁻¹ = h := inv_eq_of_mul_eq_one_left (by rwa [← pow_two])
    refine ⟨?_, by rw [gi, hi]⟩
    rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev]

/-! ### Closed under products -/

theorem closed_of_inverses {G X : Type*} [Group G] [MulAction G X] (S : Set G) (A : Set X)
    (hS : Subgroup.closure S = ⊤) (h1 : ∀ s ∈ S, ∀ a ∈ A, s • a ∈ A)
    (h2 : ∀ s ∈ S, ∀ a ∈ A, s⁻¹ • a ∈ A) : ∀ g : G, ∀ a ∈ A, g • a ∈ A := by
  intro g
  have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => intro a ha; rwa [one_smul]
  | mul_left x hx y _ ih => intro a ha; rw [mul_smul]; exact h1 x hx _ (ih a ha)
  | inv_mul_cancel x hx y _ ih => intro a ha; rw [mul_smul]; exact h2 x hx _ (ih a ha)

/-- tech.check-on-generators.false-closed-under-products-is-enough.witness -/
theorem closed_under_products :
    (let t : Multiplicative ℤ := Multiplicative.ofAdd 1
     let A : Set ℤ := {n | 0 ≤ n}
     Subgroup.closure {t} = ⊤ ∧ (∀ n : ℤ, t • n = 1 + n) ∧ (∀ a ∈ A, t • a ∈ A) ∧
       (-1 : ℤ) ∈ (fun a => t⁻¹ • a) '' A ∧ (-1 : ℤ) ∉ A ∧ orderOf t = 0 ∧
       ¬ ∀ g : Multiplicative ℤ, ∀ a ∈ A, g • a ∈ A) ∧
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] (S : Set G) (A : Set X),
      Subgroup.closure S = ⊤ → (∀ s ∈ S, ∀ a ∈ A, s • a ∈ A) → ∀ g : G, ∀ a ∈ A, g • a ∈ A) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (S : Set G) (A : Set X),
      Subgroup.closure S = ⊤ → (∀ s ∈ S, IsOfFinOrder s) → (∀ s ∈ S, ∀ a ∈ A, s • a ∈ A) →
      ∀ g : G, ∀ a ∈ A, g • a ∈ A) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (S : Set G) (A : Set X),
      Subgroup.closure S = ⊤ → (∀ s ∈ S, ∀ a ∈ A, s • a ∈ A) → (∀ s ∈ S, ∀ a ∈ A, s⁻¹ • a ∈ A) →
      ∀ g : G, ∀ a ∈ A, g • a ∈ A) ∧
    (∀ (G X : Type*) [Group G] [MulAction G X] (S : Set G) (A : Set X),
      Subgroup.closure S = ⊤ → (∀ s ∈ S, (fun a => s • a) '' A = A) →
      ∀ g : G, (fun a => g • a) '' A = A) ∧
    (let x : Equiv.Perm ℚ := Equiv.addRight 1
     let y : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
     let G := Subgroup.closure ({x, y} : Set (Equiv.Perm ℚ))
     let H := Subgroup.zpowers x
     (∀ q, x q = q + 1) ∧ (∀ q, y q = 2 * q) ∧ H ≤ G ∧
     (∀ h ∈ H, x * h * x⁻¹ ∈ H) ∧ (∀ h ∈ H, y * h * y⁻¹ ∈ H) ∧
     (∀ q, (y⁻¹ * x * y) q = q + 1 / 2) ∧ y⁻¹ * x * y ∉ H ∧ ¬ (H.subgroupOf G).Normal) := by
  have hstep : ∀ a ∈ ({n | 0 ≤ n} : Set ℤ), (Multiplicative.ofAdd (1:ℤ)) • a ∈
      ({n | 0 ≤ n} : Set ℤ) := by
    intro a ha
    change 0 ≤ 1 + a
    change 0 ≤ a at ha
    omega
  have hgen : Subgroup.closure ({Multiplicative.ofAdd (1:ℤ)} : Set (Multiplicative ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [← Subgroup.zpowers_eq_closure]
    refine ⟨g.toAdd, ?_⟩
    change Multiplicative.ofAdd (1:ℤ) ^ g.toAdd = g
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hfail : ¬ ∀ g : Multiplicative ℤ, ∀ a ∈ ({n | 0 ≤ n} : Set ℤ), g • a ∈
      ({n | 0 ≤ n} : Set ℤ) := by
    intro h
    have := h (Multiplicative.ofAdd (-1)) 0 (le_refl (0:ℤ))
    change (0:ℤ) ≤ -1 + 0 at this
    omega
  refine ⟨?_, ?_, ?_, fun G X _ _ S A => closed_of_inverses S A, ?_, ?_⟩
  · dsimp only
    refine ⟨hgen, fun _ => rfl, hstep, ⟨0, le_refl (0:ℤ), ?_⟩, by simp, ?_, hfail⟩
    · change (-1 : ℤ) + 0 = -1; rfl
    · rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
      rintro ⟨n, hn, h⟩
      simp at h; omega
  · intro h
    exact hfail (h (Multiplicative ℤ) ℤ {Multiplicative.ofAdd 1} {n | 0 ≤ n} hgen (by
      rintro s rfl; exact hstep))
  · intro G X _ _ S A hS hfin h1 g
    have hg : g ∈ (Subgroup.closure S).toSubmonoid := by rw [hS]; trivial
    rw [Subgroup.closure_toSubmonoid_of_isOfFinOrder hfin] at hg
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact h1 x hx
    | one => intro a ha; rwa [one_smul]
    | mul x y _ _ hx hy => intro a ha; rw [mul_smul]; exact hx _ (hy a ha)
  · intro G X _ _ S A hS h g
    have h1 : ∀ s ∈ S, ∀ a ∈ A, s • a ∈ A := fun s hs a ha =>
      (h s hs).subset ⟨a, ha, rfl⟩
    have h2 : ∀ s ∈ S, ∀ a ∈ A, s⁻¹ • a ∈ A := by
      intro s hs a ha
      rw [← h s hs] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      simpa using hc
    have hall := closed_of_inverses S A hS h1 h2
    refine Set.Subset.antisymm ?_ fun a ha => ⟨g⁻¹ • a, hall _ a ha, smul_inv_smul g a⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hall g a ha
  · dsimp only
    have hx : ∀ q : ℚ, (Equiv.addRight 1 : Equiv.Perm ℚ) q = q + 1 := fun _ => rfl
    have hy : ∀ q : ℚ, (Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ) q = 2 * q := fun _ => rfl
    have hyi : ∀ q : ℚ, (Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ)⁻¹ q = q / 2 := by
      intro q
      rw [Equiv.Perm.inv_eq_iff_eq, hy]; ring
    have hconj : (Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ) * Equiv.addRight 1 *
        (Equiv.mulLeft₀ 2 two_ne_zero)⁻¹ = Equiv.addRight 1 ^ 2 := by
      refine Equiv.ext fun q => ?_
      rw [pow_two]
      simp only [Equiv.Perm.mul_apply, hx, hy, hyi]
      ring
    have hhalf : ∀ q : ℚ, ((Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ)⁻¹ *
        (Equiv.addRight 1 : Equiv.Perm ℚ) *
        (Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ)) q = q + 1 / 2 := by
      intro q
      simp only [Equiv.Perm.mul_apply, hx, hy, hyi]
      ring
    have hz : ∀ (n : ℤ) (q : ℚ), ((Equiv.addRight 1 : Equiv.Perm ℚ) ^ n) q = q + n := by
      intro n q
      have step : ∀ m : ℤ, ∀ r : ℚ, ((Equiv.addRight 1 : Equiv.Perm ℚ) ^ (m + 1)) r =
          ((Equiv.addRight 1 : Equiv.Perm ℚ) ^ m) (r + 1) := by
        intro m r
        rw [zpow_add_one, Equiv.Perm.mul_apply, hx]
      induction n using Int.induction_on generalizing q with
      | zero => simp
      | succ i ih => rw [step, ih]; push_cast; ring
      | pred i ih =>
        have e := step (-(i:ℤ) - 1) (q - 1)
        rw [sub_add_cancel, sub_add_cancel, ih] at e
        rw [← e]; push_cast; ring
    have hnot : (Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ)⁻¹ * Equiv.addRight 1 *
        Equiv.mulLeft₀ 2 two_ne_zero ∉ Subgroup.zpowers (Equiv.addRight 1 : Equiv.Perm ℚ) := by
      rintro ⟨n, hn⟩
      have := DFunLike.congr_fun hn 0
      simp only at this
      rw [hz, hhalf] at this
      have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
      have := Int.cast_injective h2
      omega
    have hxG : (Equiv.addRight 1 : Equiv.Perm ℚ) ∈ Subgroup.closure
        ({Equiv.addRight 1, Equiv.mulLeft₀ 2 two_ne_zero} : Set (Equiv.Perm ℚ)) :=
      Subgroup.subset_closure (Or.inl rfl)
    have hyG : (Equiv.mulLeft₀ 2 two_ne_zero : Equiv.Perm ℚ) ∈ Subgroup.closure
        ({Equiv.addRight 1, Equiv.mulLeft₀ 2 two_ne_zero} : Set (Equiv.Perm ℚ)) :=
      Subgroup.subset_closure (Or.inr rfl)
    refine ⟨hx, hy, Subgroup.zpowers_le.2 hxG, ?_, ?_, hhalf, hnot, ?_⟩
    · intro h hh
      exact mul_mem (mul_mem (Subgroup.mem_zpowers _) hh) (inv_mem (Subgroup.mem_zpowers _))
    · rintro h ⟨n, rfl⟩
      simp only
      rw [← conj_zpow, hconj]
      exact zpow_mem (pow_mem (Subgroup.mem_zpowers _) _) _
    · intro hN
      have := hN.conj_mem ⟨_, hxG⟩ (Subgroup.mem_zpowers _) ⟨_, inv_mem hyG⟩
      rw [Subgroup.mem_subgroupOf] at this
      apply hnot
      simpa using this

/-! ### Commutators of generators -/

theorem commutator_le_of_normal {G : Type*} [Group G] (S : Set G) (hS : Subgroup.closure S = ⊤)
    (K : Subgroup G) [K.Normal] (h : ∀ s ∈ S, ∀ t ∈ S, ⁅s, t⁆ ∈ K) : commutator G ≤ K := by
  let π := QuotientGroup.mk' K
  have htop : Subgroup.closure (π '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, hS, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective K)
  have hc : IsMulCommutative (Subgroup.closure (π '' S)) := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ _
    change π s * π t = π t * π s
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (h s hs t ht)
  rw [htop] at hc
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change π ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact congrArg Subtype.val
    (hc.is_comm.comm ⟨π a, Subgroup.mem_top _⟩ ⟨π b, Subgroup.mem_top _⟩)

/-- A nonabelian group of order less than 12 has a derived subgroup of prime order. -/
theorem card_commutator_prime {G : Type*} [Group G] [Finite G] (h : Nat.card G < 12)
    (hne : commutator G ≠ ⊥) : (Nat.card (commutator G)).Prime := by
  have hG : ¬ ∀ a c : G, a * c = c * a := by
    intro hc
    apply hne
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    exact fun y _ => hc y x
  have h6 : ¬ Nat.card G < 6 := fun h => hG (comm_of_card_lt_six h)
  have key : ∀ (K : Subgroup G), commutator G ≤ K → (Nat.card K).Prime →
      (Nat.card (commutator G)).Prime := by
    intro K hK hp
    have hd := Subgroup.card_dvd_of_le hK
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · exact absurd (Subgroup.card_eq_one.1 h1) hne
    · rw [h1]; exact hp
  have semi : ∀ p : ℕ, p.Prime → Nat.card G = 2 * p → (Nat.card (commutator G)).Prime := by
    intro p hp hc
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hc]; exact dvd_mul_left _ _)
    have hP : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hx]
    have hi : (Subgroup.zpowers x).index = 2 := by
      have h := Subgroup.card_mul_index (Subgroup.zpowers x)
      rw [hP, hc, mul_comm 2] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    haveI := Subgroup.normal_of_index_eq_two hi
    have hq : Nat.card (G ⧸ Subgroup.zpowers x) = 2 := hi
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : IsCyclic (G ⧸ Subgroup.zpowers x) := isCyclic_of_prime_card hq
    letI := IsCyclic.commGroup (α := G ⧸ Subgroup.zpowers x)
    refine key (Subgroup.zpowers x) ?_ (by rw [hP]; exact hp)
    have := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (Subgroup.zpowers x))
    rwa [QuotientGroup.ker_mk'] at this
  have hpr : ∀ p : ℕ, p.Prime → Nat.card G = p → False := by
    intro p hp hc
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : IsCyclic G := isCyclic_of_prime_card hc
    letI := IsCyclic.commGroup (α := G)
    exact hG fun a c => mul_comm a c
  rcases (show Nat.card G = 6 ∨ Nat.card G = 7 ∨ Nat.card G = 8 ∨ Nat.card G = 9 ∨
      Nat.card G = 10 ∨ Nat.card G = 11 by omega) with h | h | h | h | h | h
  · exact semi 3 Nat.prime_three h
  · exact (hpr 7 (by norm_num) h).elim
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [h]; norm_num)
    haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    haveI := hp.center_nontrivial
    have hz1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    have hzd : Nat.card (Subgroup.center G) ∣ 8 := h ▸ Subgroup.card_subgroup_dvd_card _
    have hnc : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
      intro _
      letI := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
        (by rw [QuotientGroup.ker_mk'])
      exact hG fun a c => mul_comm a c
    have hq1 : Nat.card (G ⧸ Subgroup.center G) ≠ 1 := by
      intro e
      haveI : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.1 e).1
      exact hnc inferInstance
    have hq2 : Nat.card (G ⧸ Subgroup.center G) ≠ 2 := fun e => hnc (isCyclic_of_prime_card e)
    have hz2 : Nat.card (Subgroup.center G) = 2 := by
      have hle := Nat.le_of_dvd (by norm_num) hzd
      rw [h] at hm
      rcases (show Nat.card (Subgroup.center G) = 2 ∨ Nat.card (Subgroup.center G) = 3 ∨
          Nat.card (Subgroup.center G) = 4 ∨ Nat.card (Subgroup.center G) = 5 ∨
          Nat.card (Subgroup.center G) = 6 ∨ Nat.card (Subgroup.center G) = 7 ∨
          Nat.card (Subgroup.center G) = 8 by omega) with e | e | e | e | e | e | e <;>
        rw [e] at hm hzd ⊢ <;> omega
    have hq4 : Nat.card (G ⧸ Subgroup.center G) = 2 ^ 2 := by
      rw [h, hz2] at hm; omega
    letI := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) hq4
    refine key (Subgroup.center G) ?_ (by rw [hz2]; exact Nat.prime_two)
    have := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (Subgroup.center G))
    rwa [QuotientGroup.ker_mk'] at this
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI := IsPGroup.commGroupOfCardEqPrimeSq (p := 3) (G := G) (by rw [h]; norm_num)
    exact (hG fun a c => mul_comm a c).elim
  · exact semi 5 Nat.prime_five h
  · exact (hpr 11 (by norm_num) h).elim

abbrev A4 := alternatingGroup (Fin 4)

def aA : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def bA : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def cA : A4 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

theorem gen_A4 : Subgroup.closure ({aA, bA} : Set A4) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have ha : aA ∈ Subgroup.closure ({aA, bA} : Set A4) := Subgroup.subset_closure (Or.inl rfl)
  have hb : bA ∈ Subgroup.closure ({aA, bA} : Set A4) := Subgroup.subset_closure (Or.inr rfl)
  have key : ∀ g : A4, ∃ i j k : Fin 3, g = bA ^ i.val * aA ^ j.val * bA ^ k.val ∨
      g = aA * bA ^ i.val * aA * bA ^ j.val := by decide
  obtain ⟨i, j, k, h | h⟩ := key g <;> rw [h]
  · exact mul_mem (mul_mem (pow_mem hb _) (pow_mem ha _)) (pow_mem hb _)
  · exact mul_mem (mul_mem (mul_mem ha (pow_mem hb _)) ha) (pow_mem hb _)

/-- The non-abelian groups of order below 12. -/
theorem small_nonabelian {G : Type*} [Group G] [Finite G] (h : Nat.card G < 12)
    (hn : ¬ ∀ x y : G, x * y = y * x) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) ∨ Nonempty (G ≃* DihedralGroup 4) ∨
      Nonempty (G ≃* QuaternionGroup 2) ∨ Nonempty (G ≃* DihedralGroup 5) := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G → False := fun hc => by
    let := hc.commGroup
    exact hn fun x y => mul_comm x y
  have prime : (Nat.card G).Prime → False := fun hp => by
    have : Fact (Nat.card G).Prime := ⟨hp⟩
    exact cyc (isCyclic_of_prime_card rfl)
  have sq : ∀ p : ℕ, p.Prime → Nat.card G = p ^ 2 → False := fun p hp e => by
    have : Fact p.Prime := ⟨hp⟩
    let := IsPGroup.commGroupOfCardEqPrimeSq (p := p) (G := G) e
    exact hn fun x y => mul_comm x y
  have twice : ∀ q : ℕ, q.Prime → q ≠ 2 → Nat.card G = 2 * q →
      Nonempty (G ≃* DihedralGroup q) := fun q hq odd e => by
    rcases ((Arche.Lessons.Catalogue.Sylow.OrderTwicePrime.certificate hq odd).1 G e).1 with
      ⟨⟨f⟩⟩ | f
    · exact (cyc (isCyclic_of_surjective f.symm f.symm.surjective)).elim
    · exact f
  obtain h1 | h6 | h8 | h10 | hp | h4 | h9 : Nat.card G = 1 ∨ Nat.card G = 6 ∨ Nat.card G = 8 ∨
      Nat.card G = 10 ∨ (Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 5 ∨ Nat.card G = 7 ∨
        Nat.card G = 11) ∨ Nat.card G = 4 ∨ Nat.card G = 9 := by omega
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    exact (hn fun x y => Subsingleton.elim _ _).elim
  · obtain ⟨f⟩ := twice 3 Nat.prime_three (by decide) h6
    obtain ⟨t⟩ := Arche.Lessons.Astra.ClassificationListUpTo1.Cover.triangle
    exact Or.inl ⟨f.trans t.symm⟩
  · have nc : Arche.Lessons.Astra.PgroupsOrderPCubed1.Shared.NC G := hn
    rcases Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight.pair_case h8 nc with f | f
    · exact Or.inr (Or.inl f)
    · exact Or.inr (Or.inr (Or.inl f))
  · exact Or.inr (Or.inr (Or.inr (twice 5 Nat.prime_five (by decide) h10)))
  · refine (prime ?_).elim
    rcases hp with e | e | e | e | e <;> rw [e] <;> norm_num
  · exact (sq 2 Nat.prime_two h4).elim
  · exact (sq 3 Nat.prime_three h9).elim

/-- tech.check-on-generators.false-commutators-of-generators.witness -/
theorem commutators_of_generators :
    (let K : Subgroup A4 := Subgroup.zpowers cA
     Subgroup.closure {aA, bA} = ⊤ ∧ (∀ g : A4, g ∈ K ↔ g = 1 ∨ g = cA) ∧
     ⁅aA, aA⁆ = 1 ∧ ⁅bA, bA⁆ = 1 ∧ ⁅aA, bA⁆ = cA ∧ ⁅bA, aA⁆ = cA ∧
     (∀ s ∈ ({aA, bA} : Set A4), ∀ t ∈ ({aA, bA} : Set A4), ⁅s, t⁆ ∈ K) ∧
     Nat.card (commutator A4) = 4 ∧ ¬ commutator A4 ≤ K ∧ ∃ g : A4, ⁅g, bA⁆ ∉ K) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G) (K : Subgroup G), Subgroup.closure S = ⊤ →
      (∀ s ∈ S, ∀ t ∈ S, ⁅s, t⁆ ∈ K) → commutator G ≤ K) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ (S : Set G) (K : Subgroup G),
      Subgroup.closure S = ⊤ → (∀ s ∈ S, ∀ t ∈ S, ⁅s, t⁆ ∈ K) → commutator G ≤ K) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → (¬ ∀ x y : G, x * y = y * x) →
      (Nonempty (G ≃* Equiv.Perm (Fin 3)) ∨ Nonempty (G ≃* DihedralGroup 4) ∨
        Nonempty (G ≃* QuaternionGroup 2) ∨ Nonempty (G ≃* DihedralGroup 5)) ∧
      (Nat.card (commutator G)).Prime) ∧
    (∀ (G : Type*) [Group G] (S : Set G) (K : Subgroup G) [K.Normal], Subgroup.closure S = ⊤ →
      (∀ s ∈ S, ∀ t ∈ S, ⁅s, t⁆ ∈ K) → commutator G ≤ K) ∧
    (∀ (G : Type*) [Group G] (g h t : G), ⁅g * h, t⁆ = g * ⁅h, t⁆ * g⁻¹ * ⁅g, t⁆) := by
  have haa : ⁅aA, aA⁆ = 1 := commutatorElement_self _
  have hbb : ⁅bA, bA⁆ = 1 := commutatorElement_self _
  have hab : ⁅aA, bA⁆ = cA := by decide
  have hba : ⁅bA, aA⁆ = cA := by decide
  have hmem : ∀ g : A4, g ∈ Subgroup.zpowers cA ↔ g = 1 ∨ g = cA := by
    intro g
    have h2 : cA ^ (2 : ℤ) = 1 := by decide
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; simp only; rw [zpow_mul, h2, one_zpow]
      · right; simp only; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have hK : ∀ s ∈ ({aA, bA} : Set A4), ∀ t ∈ ({aA, bA} : Set A4), ⁅s, t⁆ ∈ Subgroup.zpowers cA := by
    rintro s (rfl | rfl) t (rfl | rfl)
    · rw [haa]; exact one_mem _
    · rw [hab]; exact Subgroup.mem_zpowers _
    · rw [hba]; exact Subgroup.mem_zpowers _
    · rw [hbb]; exact one_mem _
  have h4 : Nat.card (commutator A4) = 4 := by
    let V : Subgroup A4 :=
      { carrier := {g | g * g = 1}
        one_mem' := mul_one 1
        mul_mem' := fun {x y} hx hy => by
          have key : ∀ x y : A4, x * x = 1 → y * y = 1 → (x * y) * (x * y) = 1 := by decide
          exact key x y hx hy
        inv_mem' := fun {x} hx => by
          have key : ∀ x : A4, x * x = 1 → x⁻¹ * x⁻¹ = 1 := by decide
          exact key x hx }
    have hV : commutator A4 = V := by
      refine le_antisymm ?_ fun g hg => ?_
      · rw [commutator_def, Subgroup.commutator_le]
        intro x _ y _
        have key : ∀ x y : A4, ⁅x, y⁆ * ⁅x, y⁆ = 1 := by
          set_option maxRecDepth 4000 in decide
        exact key x y
      · have key : ∀ g : A4, g * g = 1 → ∃ x y : A4, ⁅x, y⁆ = g := by decide
        obtain ⟨x, y, rfl⟩ := key g hg
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [hV]
    change Nat.card {g : A4 // g * g = 1} = 4
    rw [Nat.card_eq_fintype_card]
    decide
  have hnle : ¬ commutator A4 ≤ Subgroup.zpowers cA := by
    intro h
    have h1 := Subgroup.card_dvd_of_le h
    have h2 : Nat.card (Subgroup.zpowers cA) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    rw [h4, h2] at h1
    omega
  refine ⟨?_, ?_, ?_, fun G _ _ hG hn => ⟨small_nonabelian hG hn, card_commutator_prime hG fun h =>
    hn fun x y => ?_⟩, fun G _ S K _ hS h => commutator_le_of_normal S hS K h, ?_⟩
  · have hg : ∃ g : A4, ¬ (⁅g, bA⁆ = 1 ∨ ⁅g, bA⁆ = cA) := by decide
    obtain ⟨g, hg⟩ := hg
    exact ⟨gen_A4, hmem, haa, hbb, hab, hba, hK, h4, hnle, g, fun c => hg ((hmem _).1 c)⟩
  · intro h
    exact hnle (h A4 {aA, bA} _ gen_A4 hK)
  · intro G _ _ hG S K hS h
    by_cases hbot : commutator G = ⊥
    · rw [hbot]; exact bot_le
    have hex : ∃ s ∈ S, ∃ t ∈ S, ⁅s, t⁆ ≠ 1 := by
      by_contra hc
      push Not at hc
      apply hbot
      rw [eq_bot_iff]
      exact commutator_le_of_normal S hS ⊥ fun s hs t ht => Subgroup.mem_bot.2 (hc s hs t ht)
    obtain ⟨s, hs, t, ht, hne⟩ := hex
    have hp := card_commutator_prime hG hbot
    have hmemc : ⁅s, t⁆ ∈ commutator G := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hle : Subgroup.zpowers ⁅s, t⁆ ≤ commutator G := Subgroup.zpowers_le.2 hmemc
    have heq : Subgroup.zpowers ⁅s, t⁆ = commutator G := by
      refine Subgroup.eq_of_le_of_card_ge hle ?_
      rcases (Nat.dvd_prime hp).1 (Subgroup.card_dvd_of_le hle) with h1 | h1
      · exact absurd (Subgroup.zpowers_eq_bot.1 (Subgroup.card_eq_one.1 h1)) hne
      · exact h1.ge
    rw [← heq]
    exact Subgroup.zpowers_le.2 (h s hs t ht)
  · have m : ⁅x, y⁆ ∈ commutator G := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot] at m
    exact commutatorElement_eq_one_iff_mul_comm.1 m
  · intro G _ g h t
    simp only [commutatorElement_def]; group

end Arche.Lessons.Sol.L8.B36
