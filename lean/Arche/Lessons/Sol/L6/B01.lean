import Mathlib
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Table
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Models
import Arche.Lessons.PGroups.AutActsOnASquare
import Arche.Lessons.PGroups.ElementaryAbelianAutomorphisms

/-!
# Worked solutions of the exercises on groups of order `p ^ 3` (exercises 11 to 18)
-/

namespace Arche.Lessons.Sol.L6.B01

open Subgroup
open Arche.Lessons.PGroups Arche.Lessons.PGroups.AbelianOrderPCubed
open Arche.Lessons.PGroups.HeisenbergRecognition
open Arche.Lessons.PGroups.CyclicIndexNormalForm Arche.Lessons.PGroups.CyclicIndexModels
open Arche.Lessons.Astra.PgroupsOrderPCubed1
open Arche.Lessons.Astra.PgroupsOrderPSquared1
open scoped commutatorElement

/-! ## Exercise 18 -/

/-- `x.grp.pgroups.order-p-cubed.18.solution`. -/
theorem fill_step {G : Type*} [Group G] (a b : G) (ha : orderOf a = 4) (k : ℤ)
    (conj : ∀ i : ℤ, b * a ^ i * b⁻¹ = a ^ (-i)) (hk : b ^ 2 = a ^ k) :
    b * b ^ 2 * b⁻¹ = a ^ (-k) ∧ a ^ k = a ^ (-k) ∧ 2 * k ≡ 0 [ZMOD 4] ∧
    (k ≡ 0 [ZMOD 4] ∨ k ≡ 2 [ZMOD 4]) ∧ (b ^ 2 = 1 ∨ b ^ 2 = a ^ 2) := by
  have h1 : b * b ^ 2 * b⁻¹ = a ^ (-k) := by rw [hk, conj]
  have h2 : b * b ^ 2 * b⁻¹ = b ^ 2 := by group
  have h3 : a ^ k = a ^ (-k) := by rw [← hk, ← h2, h1]
  have h4 : a ^ (2 * k) = 1 := by
    rw [two_mul, zpow_add]
    conv_lhs => arg 2; rw [h3]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have h5 : (4 : ℤ) ∣ 2 * k := by
    have := orderOf_dvd_iff_zpow_eq_one.mpr h4
    rwa [ha] at this
  have h6 : k % 4 = 0 ∨ k % 4 = 2 := by omega
  refine ⟨h1, h3, Int.modEq_zero_iff_dvd.mpr h5, h6, ?_⟩
  have key : a ^ k = a ^ (k % 4) := by
    have := zpow_mod_orderOf a k
    rw [ha] at this
    exact_mod_cast this.symm
  rcases h6 with h | h
  · exact .inl (by rw [hk, key, h, zpow_zero])
  · refine .inr (by rw [hk, key, h]; exact zpow_natCast a 2)

/-! ## Exercise 12 -/

/-- Two groups of order `27` with the given table rows have the same number of elements of
each order. -/
lemma same_counts {H K : Type} [Group H] [Group K] [Finite H] [Finite K]
    (hH : Nat.card H = 3 ^ 3) (hK : Nat.card K = 3 ^ 3)
    (h1 : Nat.card {x : H // orderOf x = 3} = Nat.card {x : K // orderOf x = 3})
    (h2 : Nat.card {x : H // orderOf x = 3 ^ 2} = Nat.card {x : K // orderOf x = 3 ^ 2})
    (h3 : Nat.card {x : H // orderOf x = 3 ^ 3} = Nat.card {x : K // orderOf x = 3 ^ 3})
    (n : ℕ) : Nat.card {x : H // orderOf x = n} = Nat.card {x : K // orderOf x = n} := by
  have one (L : Type) [Group L] : Nat.card {x : L // orderOf x = 1} = 1 := by
    have : Unique {x : L // orderOf x = 1} :=
      { default := ⟨1, orderOf_one⟩
        uniq := fun x => Subtype.ext (orderOf_eq_one_iff.mp x.2) }
    exact Nat.card_unique
  have none (L : Type) [Group L] (hL : Nat.card L = 3 ^ 3) (hn : ¬ n ∣ 3 ^ 3) :
      Nat.card {x : L // orderOf x = n} = 0 := by
    have : IsEmpty {x : L // orderOf x = n} :=
      ⟨fun x => hn (by
        have h := orderOf_dvd_natCard x.1
        rwa [x.2, hL] at h)⟩
    exact Nat.card_of_isEmpty
  by_cases hn : n ∣ 3 ^ 3
  · obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hn
    interval_cases k
    · rw [pow_zero, one H, one K]
    · simpa using h1
    · exact h2
    · exact h3
  · rw [none H hH hn, none K hK hn]

/-- `x.grp.pgroups.order-p-cubed.12.solution`. -/
theorem same_order_statistics :
    (Nat.card (Heis 3) = 27 ∧ Nat.card (Fin 3 → C 3) = 27 ∧
      Nat.card {x : Heis 3 // orderOf x = 3} = 26 ∧
      Nat.card {x : Fin 3 → C 3 // orderOf x = 3} = 26 ∧
      (∀ n, Nat.card {x : Heis 3 // orderOf x = n} =
        Nat.card {x : Fin 3 → C 3 // orderOf x = n}) ∧
      ¬ Nonempty (Heis 3 ≃* (Fin 3 → C 3))) ∧
    (Nat.card (PSquaredByPRecognition.Model 3) = 27 ∧ Nat.card (C 9 × C 3) = 27 ∧
      Nat.card {x : PSquaredByPRecognition.Model 3 // orderOf x = 3} = 8 ∧
      Nat.card {x : PSquaredByPRecognition.Model 3 // orderOf x = 9} = 18 ∧
      Nat.card {x : C 9 × C 3 // orderOf x = 3} = 8 ∧
      Nat.card {x : C 9 × C 3 // orderOf x = 9} = 18 ∧
      (∀ n, Nat.card {x : PSquaredByPRecognition.Model 3 // orderOf x = n} =
        Nat.card {x : C 9 × C 3 // orderOf x = n}) ∧
      ¬ Nonempty (PSquaredByPRecognition.Model 3 ≃* (C 9 × C 3))) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      IsPGroup p G → IsPGroup p H →
      (∀ n, Nat.card {x : G // orderOf x = n} = Nat.card {x : H // orderOf x = n}) →
      Nat.card G < 27 → Nonempty (G ≃* H)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have rows := Counts.rows Nat.prime_three
  have hH := Table.heisenberg (p := 3) (by decide)
  have hM := Table.semidirect (p := 3) (by decide)
  have cH : Nat.card (Heis 3) = 3 ^ 3 := Heis.card_heis 3
  have cM : Nat.card (PSquaredByPRecognition.Model 3) = 3 ^ 3 :=
    (PSquaredByPRecognition.model_hyp 3).card
  have cE : Nat.card (Fin 3 → C 3) = 3 ^ 3 := by
    rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_fin]
  have cP : Nat.card (C (3 ^ 2) × C 3) = 3 ^ 3 := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have : Finite (Heis 3) := Nat.finite_of_card_ne_zero (by rw [cH]; decide)
  have : Finite (PSquaredByPRecognition.Model 3) :=
    Nat.finite_of_card_ne_zero (by rw [cM]; decide)
  have : Finite (Fin 3 → C 3) := Nat.finite_of_card_ne_zero (by rw [cE]; decide)
  have : Finite (C (3 ^ 2) × C 3) := Nat.finite_of_card_ne_zero (by rw [cP]; decide)
  obtain ⟨-, rP, rE⟩ := rows
  refine ⟨⟨cH, cE, hH.elements₁, rE.elements₁, ?_, ?_⟩,
    ⟨cM, cP, hM.elements₁, hM.elements₂, rP.elements₁, rP.elements₂, ?_, ?_⟩, ?_⟩
  · exact same_counts cH cE (hH.elements₁.trans rE.elements₁.symm)
      (hH.elements₂.trans rE.elements₂.symm) (hH.elements₃.trans rE.elements₃.symm)
  · rintro ⟨e⟩
    apply Shared.heisNC 3
    intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  · exact same_counts cM cP (hM.elements₁.trans rP.elements₁.symm)
      (hM.elements₂.trans rP.elements₂.symm) (hM.elements₃.trans rP.elements₃.symm)
  · rintro ⟨e⟩
    apply Shared.modelNC 3
    intro a b
    apply e.injective
    rw [map_mul, map_mul]
    exact mul_comm (G := C 9 × C 3) _ _
  · intro p _ odd G H _ _ _ _ hG hH' counts small
    have hp : p.Prime := Fact.out
    have eq : Nat.card G = Nat.card H := by
      have fib (n : ℕ) : Nonempty ({x : G // orderOf x = n} ≃ {x : H // orderOf x = n}) :=
        ⟨(Finite.equivFin _).trans ((finCongr (counts n)).trans (Finite.equivFin _).symm)⟩
      exact Nat.card_congr (Equiv.ofFiberEquiv (f := fun x : G => orderOf x)
        (g := fun x : H => orderOf x) fun n => (fib n).some)
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    have p3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have k3 : k < 3 := by
      by_contra h
      have h1 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left p3 3
      omega
    have hk' : Nat.card H = p ^ k := eq ▸ hk
    interval_cases k
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hk)).1
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by simpa using hk')).1
      have : Nonempty G := ⟨1⟩
      exact ⟨{ toFun := fun _ => 1
               invFun := fun _ => 1
               left_inv := fun _ => Subsingleton.elim _ _
               right_inv := fun _ => Subsingleton.elim _ _
               map_mul' := fun _ _ => (one_mul 1).symm }⟩
    · rw [pow_one] at hk hk'
      exact ⟨mulEquivOfPrimeCardEq hk hk'⟩
    · have mG := Models.largest (p := p) hk
      have mH := Models.largest (p := p) hk'
      obtain ⟨-, -, orG, -, -, aG, bG, -⟩ := mG
      obtain ⟨-, -, -, -, -, aH, bH, -⟩ := mH
      have c : Models.count G p = Models.count H p := counts p
      rcases orG with h | h
      · have h' := aH.mpr (c ▸ aG.mp h)
        exact ⟨h.some.trans h'.some.symm⟩
      · have h' := bH.mpr (c ▸ bG.mp h)
        exact ⟨h.some.trans h'.some.symm⟩

/-! ## Exercise 11 -/

lemma cyclic_one_subgroup {G : Type*} [Group G] [Finite G] [IsCyclic G] {p : ℕ} (hp : p.Prime)
    (dvd : p ∣ Nat.card G) : Nat.card (Subgroups.Subs G p) = 1 := by
  classical
  let := Fintype.ofFinite G
  have count : Nat.card (Subgroups.Elements G p) = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      IsCyclic.card_orderOf_eq_totient (by rwa [← Nat.card_eq_fintype_card]),
      Nat.totient_prime hp]
  rw [Subgroups.blocks G hp] at count
  have : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_of_mul_eq_mul_right this (count.trans (one_mul _).symm)

/-- The elements with `g ^ p = 1`, in the situation of exercise 11. -/
lemma kernel_of_order_p_squared {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2)
    (card : Nat.card G = p ^ 3) (big : ∃ g : G, orderOf g = p ^ 2)
    (many : 1 < Nat.card (Subgroups.Subs G p)) :
    ∃ K : Subgroup G, (∀ g, g ∈ K ↔ g ^ p = 1) ∧ Nat.card K = p ^ 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.out.ne_zero))
  have pp : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.out.one_lt (show 1 < 2 by decide)
  have ncyc : ¬ IsCyclic G := by
    intro h
    rw [cyclic_one_subgroup hp.out (card ▸ dvd_pow_self p (by decide))] at many
    exact lt_irrefl _ many
  obtain ⟨g, hg⟩ := big
  by_cases comm : ∀ a b : G, a * b = b * a
  · let : CommGroup G := { ‹Group G› with mul_comm := comm }
    refine ⟨(powMonoidHom p : G →* G).ker, fun x => Iff.rfl, ?_⟩
    change solutions p G = p ^ 2
    rcases (partitions_of_three hp.out card).one_of_three with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact absurd (e.symm.isCyclic.mp inferInstance) ncyc
    · rw [solutions_congr p e]
      have r := (Counts.rows hp.out).2.1
      have : Finite (C (p ^ 2) × C p) := Finite.of_equiv G e.toEquiv
      rw [solutions, ElementsOfOrderP.card_solutions hp.out, r.elements₁]
      have := hp.out.one_le
      have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
      omega
    · have h1 : g ^ p = 1 := by
        apply e.injective
        rw [map_pow, map_one]
        have := Monoid.pow_exponent_eq_one (e g)
        rwa [exponent_three] at this
      have h2 := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one h1)
      omega
  · obtain ⟨-, hk, -, -, h⟩ := Omega.certificate odd card comm
    refine ⟨_, hk, ?_⟩
    rcases h with h | h
    · have := Monoid.order_dvd_exponent g
      rw [h.2, hg] at this
      have := Nat.le_of_dvd hp.out.pos this
      omega
    · exact h.1

/-- `x.grp.pgroups.order-p-cubed.11.solution`. -/
theorem subgroups_of_order_p :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (∃ g : G, orderOf g = p ^ 2) → 1 < Nat.card {H : Subgroup G // Nat.card H = p} →
      (∃ K : Subgroup G, (∀ g, g ∈ K ↔ g ^ p = 1) ∧ Nonempty (K ≃* C p × C p)) ∧
      Nat.card {H : Subgroup G // Nat.card H = p} = p + 1) ∧
    ((∃ g : DihedralGroup 4, orderOf g = 4) ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} = 5 ∧
      (∃ g : C 4 × C 2, orderOf g = 4) ∧
      Nat.card {H : Subgroup (C 4 × C 2) // Nat.card H = 2} = 3 ∧
      Nat.card {g : DihedralGroup 4 // g ^ 2 = 1} = 6 ∧
      (¬ ∃ K : Subgroup (DihedralGroup 4), ∀ g, g ∈ K ↔ g ^ 2 = 1)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 → (∃ g : G, orderOf g = 4) →
      1 < Nat.card {H : Subgroup G // Nat.card H = 2} →
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* (C 4 × C 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ odd G _ card big many
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.ne_zero))
    obtain ⟨K, hK, size⟩ := kernel_of_order_p_squared odd card big many
    have killed (a : K) : a ^ p = 1 := Subtype.ext ((hK a).mp a.property)
    refine ⟨⟨K, hK, ?_⟩, ?_⟩
    · let _ : CommGroup K := { (inferInstance : Group K) with
        mul_comm := (IsPGroup.isMulCommutative_of_card_eq_prime_sq size).is_comm.comm }
      exact CentralQuotientPSquared.plane size killed
    · have count : Nat.card (Subgroups.Elements G p) = p ^ 2 - 1 := by
        rw [← size, ← Subgroups.others (1 : K)]
        refine Nat.card_congr
          { toFun := fun x => ⟨⟨x.1, (hK x.1).mpr (by
                have h := pow_orderOf_eq_one x.1
                rwa [x.2] at h)⟩, fun h => by
              have h' : x.1 = 1 := congrArg Subtype.val h
              exact hp.ne_one (x.2.symm.trans (by rw [h', orderOf_one]))⟩
            invFun := fun y => ⟨y.1.1, orderOf_eq_prime ((hK _).mp y.1.2)
              (fun h => y.2 (Subtype.ext h))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [Subgroups.blocks G hp] at count
      have h1 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
        simpa using Nat.sq_sub_sq p 1
      exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) (count.trans h1)
  · have d5 : Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 :=
      involutions_dihedral (n := 3) (by decide)
    have d : Nat.card (Subgroups.Subs (DihedralGroup 4) 2) = 5 := by
      have := Subgroups.blocks (DihedralGroup 4) Nat.prime_two
      rw [show Nat.card (Subgroups.Elements (DihedralGroup 4) 2) = 5 from d5] at this
      omega
    have r := Counts.certificate.2.2.1
    have o4 : orderOf (DihedralGroup.r 1 : DihedralGroup 4) = 4 := DihedralGroup.orderOf_r_one
    have c4 : ∃ g : C 4 × C 2, orderOf g = 4 := by
      have h := Monoid.exists_orderOf_eq_exponent
        (Monoid.ExponentExists.of_finite (G := C 4 × C 2))
      rwa [r.exponent] at h
    refine ⟨⟨_, o4⟩, d, c4, r.subgroups₁, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · rintro ⟨K, hK⟩
      have h0 : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ K := (hK _).mpr (by decide)
      have h1 : (DihedralGroup.sr 1 : DihedralGroup 4) ∈ K := (hK _).mpr (by decide)
      have h := (hK _).mp (mul_mem h0 h1)
      revert h
      decide
  · intro G _ card ⟨g, hg⟩ many
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
    have five := (Eight.certificate card).1
    have noncyc : ¬ IsCyclic G := by
      intro h
      rw [cyclic_one_subgroup Nat.prime_two (by rw [card]; decide)] at many
      exact lt_irrefl _ many
    rcases five.complete with ⟨⟨e⟩⟩ | h | ⟨⟨e⟩⟩ | h | ⟨⟨e⟩⟩
    · exact absurd (e.symm.isCyclic.mp inferInstance) noncyc
    · exact .inr h
    · have h1 : g ^ 2 = 1 := by
        apply e.injective
        rw [map_pow, map_one]
        have := Monoid.pow_exponent_eq_one (e g)
        rwa [exponent_three] at this
      have h2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h1)
      omega
    · exact .inl h
    · exfalso
      have q : Nat.card {x : G // orderOf x = 2} = 1 :=
        (involutions_congr e).trans (involutions_quaternion (n := 3) (by decide))
      have := Subgroups.blocks G Nat.prime_two
      rw [show Nat.card (Subgroups.Elements G 2) = 1 from q] at this
      change 1 < Nat.card (Subgroups.Subs G 2) at many
      omega

/-! ## Exercise 13 -/

section Mixed

variable {p : ℕ} [hp : Fact p.Prime]

/-- The homomorphism from `C n` which sends the generator to `a`. -/
def fromC {G : Type*} [Group G] (n : ℕ) [NeZero n] (a : G) (h : a ^ n = 1) : C n →* G where
  toFun x := a ^ (Multiplicative.toAdd x).val
  map_one' := by
    show a ^ (0 : ZMod n).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' x y := by
    change a ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]

lemma fromC_gen {G : Type*} [Group G] (n : ℕ) [NeZero n] [Fact (1 < n)] (a : G) (h : a ^ n = 1) :
    fromC n a h (Multiplicative.ofAdd 1) = a := by
  change a ^ (1 : ZMod n).val = a
  rw [ZMod.val_one, pow_one]

lemma gen_pow {n : ℕ} [NeZero n] (x : C n) :
    x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma aut_mixed (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (MulAut (C (p ^ 2) × C p)) = p ^ 3 * (p - 1) ^ 2 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have : Fact (1 < p ^ 2) := ⟨one_lt_pow₀ hp.out.one_lt (by decide)⟩
  have pp : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.out.one_lt (show 1 < 2 by decide)
  let G := C (p ^ 2) × C p
  let a : G := (Multiplicative.ofAdd 1, 1)
  let b : G := (1, Multiplicative.ofAdd 1)
  have oa : orderOf a = p ^ 2 := by
    rw [Prod.orderOf_mk, orderOf_one, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact Nat.lcm_one_right _
  have ob : orderOf b = p := by
    rw [Prod.orderOf_mk, orderOf_one, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact Nat.lcm_one_left _
  have hbp : b ^ p = 1 := by
    have h := pow_orderOf_eq_one b
    rwa [ob] at h
  have nf (g : G) : g = a ^ (Multiplicative.toAdd g.1).val * b ^ (Multiplicative.toAdd g.2).val := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, Prod.pow_fst, Prod.pow_fst, one_pow, mul_one]
      exact gen_pow g.1
    · rw [Prod.snd_mul, Prod.pow_snd, Prod.pow_snd, one_pow, one_mul]
      exact gen_pow g.2
  let S := {t : G × G // orderOf t.1 = p ^ 2 ∧ t.2 ^ p = 1 ∧ t.2 ∉ zpowers t.1}
  have bout : b ∉ zpowers a := by
    rintro ⟨k, hk⟩
    have h := congrArg Prod.snd (show a ^ k = b from hk)
    rw [Prod.pow_snd] at h
    change (1 : C p) ^ k = Multiplicative.ofAdd (1 : ZMod p) at h
    rw [one_zpow] at h
    exact one_ne_zero (ofAdd_eq_one.mp h.symm)
  let F : MulAut G → S := fun α => ⟨(α a, α b), by
    refine ⟨(MulEquiv.orderOf_eq α a).trans oa, ?_, ?_⟩
    · show α b ^ p = 1
      rw [← map_pow, hbp, map_one]
    · rintro ⟨k, hk⟩
      have h : α (a ^ k) = α b := (map_zpow α a k).trans hk
      exact bout ⟨k, α.injective h⟩⟩
  have inj : Function.Injective F := by
    intro α β h
    have h1 : α a = β a := congrArg (fun t : S => t.1.1) h
    have h2 : α b = β b := congrArg (fun t : S => t.1.2) h
    refine MulEquiv.ext fun g => ?_
    rw [nf g, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2]
  have surj : Function.Surjective F := by
    rintro ⟨⟨a', b'⟩, ha, hb, out⟩
    dsimp only at ha hb out
    have ha' : a' ^ (p ^ 2) = 1 := by
      have h := pow_orderOf_eq_one a'
      rwa [ha] at h
    let φ : G →* G := (fromC (p ^ 2) a' ha').coprod (fromC p b' hb)
    have φa : φ a = a' := by
      change fromC (p ^ 2) a' ha' (Multiplicative.ofAdd 1) * fromC p b' hb 1 = a'
      rw [fromC_gen, map_one, mul_one]
    have φb : φ b = b' := by
      change fromC (p ^ 2) a' ha' 1 * fromC p b' hb (Multiplicative.ofAdd 1) = b'
      rw [fromC_gen, map_one, one_mul]
    have φinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro g hg
      set i := (Multiplicative.toAdd g.1).val with hi
      set j := (Multiplicative.toAdd g.2).val with hj
      have e : a' ^ i * b' ^ j = 1 := hg
      have j0 : j = 0 := by
        by_contra hj0
        have jlt : j < p := ZMod.val_lt _
        have ob' : orderOf b' = p := orderOf_eq_prime hb (fun h => out (h ▸ one_mem _))
        have cop : Nat.Coprime j (orderOf b') := by
          rw [ob']
          exact (Nat.coprime_of_lt_prime hj0 jlt hp.out).symm
        obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime cop
        have : b' ^ j ∈ zpowers a' := by
          rw [eq_inv_of_mul_eq_one_right e]
          exact inv_mem (pow_mem (mem_zpowers a') _)
        exact out (hm ▸ pow_mem this m)
      rw [j0, pow_zero, mul_one] at e
      have i0 : i = 0 := by
        have d := orderOf_dvd_of_pow_eq_one e
        rw [ha] at d
        exact Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt _)
      rw [nf g, ← hi, ← hj, i0, j0, pow_zero, pow_zero, mul_one]
    let α : MulAut G := MulEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φinj)
    exact ⟨α, Subtype.ext (Prod.ext φa φb)⟩
  rw [Nat.card_congr (Equiv.ofBijective F ⟨inj, surj⟩)]
  have r := (Counts.rows hp.out).2.1
  have tor : Nat.card {y : G // y ^ p = 1} = p ^ 2 := by
    change solutions p G = p ^ 2
    rw [solutions, ElementsOfOrderP.card_solutions hp.out, r.elements₁]
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
    omega
  have fibre (x : {x : G // orderOf x = p ^ 2}) :
      Nat.card {y : G // y ^ p = 1 ∧ y ∉ zpowers x.1} = p ^ 2 - p := by
    have inside : Nat.card {y : G // y ^ p = 1 ∧ y ∈ zpowers x.1} = p := by
      have h := IsCyclic.card_powMonoidHom_ker (G := zpowers x.1) p
      rw [Nat.card_zpowers, x.2, Nat.gcd_eq_right (dvd_pow_self p two_ne_zero)] at h
      refine Eq.trans (Nat.card_congr ?_) h
      exact
        { toFun := fun y => ⟨⟨y.1, y.2.2⟩, Subtype.ext y.2.1⟩
          invFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2, z.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have split : Nat.card {y : G // y ^ p = 1 ∧ y ∈ zpowers x.1} +
        Nat.card {y : G // y ^ p = 1 ∧ y ∉ zpowers x.1} = Nat.card {y : G // y ^ p = 1} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr
        (((Equiv.subtypeSubtypeEquivSubtypeInter (fun y : G => y ^ p = 1)
          (fun y => y ∈ zpowers x.1)).symm.sumCongr
          (Equiv.subtypeSubtypeEquivSubtypeInter (fun y : G => y ^ p = 1)
          (fun y => y ∉ zpowers x.1)).symm).trans (Equiv.sumCompl _))
    rw [inside, tor] at split
    omega
  have sig : S ≃ Σ x : {x : G // orderOf x = p ^ 2}, {y : G // y ^ p = 1 ∧ y ∉ zpowers x.1} :=
    { toFun := fun t => ⟨⟨t.1.1, t.2.1⟩, ⟨t.1.2, t.2.2⟩⟩
      invFun := fun s => ⟨(s.1.1, s.2.1), s.1.2, s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := Fintype.ofFinite {x : G // orderOf x = p ^ 2}
  rw [Nat.card_congr sig, Nat.card_sigma, Finset.sum_congr rfl (fun x _ => fibre x),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, r.elements₂, smul_eq_mul]
  have h1 := hp.out.one_le
  have h2 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right h1 (by decide)
  have h3 : p ≤ p ^ 2 := pp.le
  zify [h1, h2, h3]
  ring

end Mixed

/-- `x.grp.pgroups.order-p-cubed.13.solution`. -/
theorem aut_orders :
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (MulAut (C (p ^ 3))) = p ^ 2 * (p - 1) ∧
      Nat.card (MulAut (C (p ^ 2) × C p)) = p ^ 3 * (p - 1) ^ 2 ∧
      Nat.card (MulAut (Fin 3 → C p)) = (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2)) ∧
    Nat.card (MulAut (C 4 × C 2)) = 8 ∧
    Nonempty (MulAut (C 4 × C 2) ≃* DihedralGroup 4) := by
  refine ⟨fun p _ => ?_, ?_, ?_⟩
  · have hp : p.Prime := Fact.out
    have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
    refine ⟨?_, aut_mixed p, ?_⟩
    · have : Finite (C (p ^ 3)) := Finite.of_equiv (ZMod (p ^ 3)) Multiplicative.ofAdd
      have : IsCyclic (C (p ^ 3)) := inferInstance
      rw [IsCyclic.card_mulAut, show Nat.card (C (p ^ 3)) = p ^ 3 from Nat.card_zmod _,
        Nat.totient_prime_pow hp (by decide)]
    · have h := (ElementaryAbelianAutomorphisms.columns_form_a_basis p 3).2.1
      refine h.trans ?_
      simp [Finset.prod_range_succ]
  · exact aut_mixed 2
  · exact AutActsOnASquare.c4_times_c2_acts_on_a_square

lemma heis_commute {p : ℕ} (u v : Heis p) : u * v = v * u ↔ u.a * v.b = v.a * u.b := by
  rw [Heis.mul_def, Heis.mul_def, Heis.mk.injEq]
  constructor
  · intro h
    linear_combination h.2.2
  · intro h
    exact ⟨add_comm _ _, add_comm _ _, by linear_combination h⟩

/-! ## Exercise 14 -/

/-- `x.grp.pgroups.order-p-cubed.14.solution`. -/
theorem heisenberg_semidirect :
    (∀ (p : ℕ) [Fact p.Prime], ∃ N : Subgroup (Heis p),
      (∀ u, u ∈ N ↔ u.a = 0) ∧ N.Normal ∧ N.index = p ∧
      (∀ u : Heis p, u ∈ center (Heis p) ↔ u.a = 0 ∧ u.b = 0) ∧
      orderOf (Heis.X p) = p ∧ zpowers (Heis.X p) ⊓ N = ⊥ ∧
      N.IsComplement' (zpowers (Heis.X p)) ∧
      (∃ e : N ≃* Multiplicative (ZMod p × ZMod p),
        (∀ u : N, Multiplicative.toAdd (e u) = (u.1.b, u.1.c)) ∧
        (∀ u v : N, Heis.X p * u.1 * (Heis.X p)⁻¹ = v.1 →
          Multiplicative.toAdd (e v) =
            ((Multiplicative.toAdd (e u)).1,
              (Multiplicative.toAdd (e u)).1 + (Multiplicative.toAdd (e u)).2))) ∧
      Nonempty (N ≃* C p × C p)) ∧
    Nonempty (Heis 2 ≃* DihedralGroup 4) ∧
    (∀ e : Heis 2 ≃* DihedralGroup 4, ∃ i : ZMod 4, e (Heis.X 2) = DihedralGroup.sr i) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ox (p : ℕ) [Fact p.Prime] : orderOf (Heis.X p) = p := by
    have h := heis_hyp p
    exact orderOf_eq_prime h.x_pow (fun eq => h.ne (by rw [eq]; simp))
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    have hp : p.Prime := Fact.out
    have card : Nat.card (Heis p) = p ^ 3 := Heis.card_heis p
    have : Finite (Heis p) := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.ne_zero))
    let π : Heis p →* Multiplicative (ZMod p) :=
      { toFun := fun u => Multiplicative.ofAdd u.a
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let N := π.ker
    have mem (u) : u ∈ N ↔ u.a = 0 := Iff.rfl
    have index : N.index = p := by
      have surj : Function.Surjective π := fun x => ⟨⟨x.toAdd, 0, 0⟩, rfl⟩
      rw [index_ker, MonoidHom.range_eq_top.mpr surj, card_top]
      exact Nat.card_zmod p
    have sizeN : Nat.card N = p ^ 2 := by
      have h := N.card_mul_index
      rw [index, card, pow_succ p 2] at h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    have disj : zpowers (Heis.X p) ⊓ N = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu, hN⟩
      obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr hu)
      rw [mem_bot]
      change Heis.X p ^ k = 1
      have h : (Heis.X p ^ k).a = 0 := hN
      rw [Heis.X_pow] at h ⊢
      change (k : ZMod p) = 0 at h
      rw [h]
      rfl
    have compl : N.IsComplement' (zpowers (Heis.X p)) := by
      refine isComplement'_of_card_mul_and_disjoint ?_ ?_
      · rw [sizeN, Nat.card_zpowers, ox p, card, ← pow_succ]
      · rw [disjoint_iff, inf_comm]; exact disj
    let e : N ≃* Multiplicative (ZMod p × ZMod p) :=
      { toFun := fun u => Multiplicative.ofAdd (u.1.b, u.1.c)
        invFun := fun t => ⟨⟨0, t.toAdd.1, t.toAdd.2⟩, rfl⟩
        left_inv := fun u => Subtype.ext (Heis.ext ((mem _).mp u.2).symm rfl rfl)
        right_inv := fun _ => rfl
        map_mul' := fun u v => by
          apply Multiplicative.toAdd.injective
          have h : u.1.a = 0 := (mem _).mp u.2
          change ((u.1 * v.1).b, (u.1 * v.1).c) = (u.1.b, u.1.c) + (v.1.b, v.1.c)
          simp [Heis.mul_def, h] }
    have centre (u : Heis p) : u ∈ center (Heis p) ↔ u.a = 0 ∧ u.b = 0 := by
      rw [mem_center_iff]
      constructor
      · intro h
        have h1 := (heis_commute _ _).mp (h (Heis.X p))
        have h2 := (heis_commute _ _).mp (h (Heis.Y p))
        simp [Heis.X, Heis.Y] at h1 h2
        exact ⟨h2.symm, h1⟩
      · rintro ⟨h1, h2⟩ g
        rw [heis_commute, h1, h2, mul_zero, zero_mul]
    refine ⟨N, mem, inferInstance, index, centre, ox p, disj, compl, ⟨e, fun _ => rfl, ?_⟩, ?_⟩
    · intro u v h
      have ha : u.1.a = 0 := (mem _).mp u.2
      change (v.1.b, v.1.c) = (u.1.b, u.1.b + u.1.c)
      rw [← h]
      refine Prod.ext ?_ ?_
      · simp [Heis.mul_def, Heis.inv_def, Heis.X]
      · simp [Heis.mul_def, Heis.inv_def, Heis.X, ha]
        ring
    · exact ⟨e.trans (MulEquiv.prodMultiplicative (ZMod p) (ZMod p))⟩
  · have card : Nat.card (Heis 2) = 8 := Heis.card_heis 2
    rcases Eight.pair_case card (Shared.heisNC 2) with h | ⟨⟨e⟩⟩
    · exact h
    · exfalso
      have q : Nat.card {x : Heis 2 // orderOf x = 2} = 1 :=
        (involutions_congr e).trans (involutions_quaternion (n := 3) (by decide))
      obtain ⟨s, -⟩ := Nat.card_eq_one_iff_unique.mp q
      have oy : orderOf (Heis.Y 2) = 2 := by
        have h := heis_hyp 2
        exact orderOf_eq_prime h.y_pow (fun eq => h.ne (by rw [eq]; simp))
      have eq : Heis.X 2 = Heis.Y 2 :=
        congrArg Subtype.val (Subsingleton.elim (α := {x : Heis 2 // orderOf x = 2})
          ⟨_, ox 2⟩ ⟨_, oy⟩)
      exact one_ne_zero (congrArg Heis.a eq)
  · intro e
    have h1 : orderOf (e (Heis.X 2)) = 2 := (MulEquiv.orderOf_eq e _).trans (ox 2)
    have nc : e (Heis.X 2) * e (Heis.Y 2) ≠ e (Heis.Y 2) * e (Heis.X 2) := by
      intro h
      rw [← map_mul, ← map_mul] at h
      have h' := e.injective h
      exact (heis_hyp 2).ne (commutatorElement_eq_one_iff_mul_comm.mpr h')
    have key : ∀ g : DihedralGroup 4, g ^ 2 = 1 → (∃ h, g * h ≠ h * g) →
        ∃ i : ZMod 4, g = DihedralGroup.sr i := by
      intro g
      rcases g with i | i
      · revert i; decide
      · intro _ _; exact ⟨i, rfl⟩
    have sq1 : (e (Heis.X 2)) ^ 2 = 1 := by
      have h := pow_orderOf_eq_one (e (Heis.X 2))
      rwa [h1] at h
    exact key _ sq1 ⟨_, nc⟩

/-! ## Exercise 15 -/

lemma power_formula {G : Type*} [Group G] {x b : G} {r : ℕ} (h : b * x * b⁻¹ = x ^ r)
    (s : ℤ) (n : ℕ) :
    (x ^ s * b) ^ n = x ^ (s * ∑ i ∈ Finset.range n, (r : ℤ) ^ i) * b ^ n := by
  have it (n : ℕ) : b ^ n * x * (b ^ n)⁻¹ = x ^ (r ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * x * (b ^ (n + 1))⁻¹ = b * (b ^ n * x * (b ^ n)⁻¹) * b⁻¹ := by
            rw [pow_succ']; group
        _ = (b * x * b⁻¹) ^ (r ^ n) := by rw [ih, conj_pow]
        _ = x ^ (r ^ (n + 1)) := by rw [h, ← pow_mul, ← pow_succ']
  induction n with
  | zero => simp
  | succ n ih =>
    have mv : b ^ n * x ^ s = x ^ (s * (r : ℤ) ^ n) * b ^ n := by
      have e : b ^ n * x ^ s * (b ^ n)⁻¹ = x ^ (s * (r : ℤ) ^ n) := by
        rw [← conj_zpow, it n, ← zpow_natCast x, ← zpow_mul, mul_comm s]
        push_cast
        rfl
      rw [← e, inv_mul_cancel_right]
    rw [pow_succ, ih, Finset.sum_range_succ, mul_add, zpow_add, pow_succ b,
      mul_assoc, ← mul_assoc (b ^ n), mv]
    simp only [mul_assoc]

lemma eight_squares {G : Type*} [Group G] (x b : G) (ox : orderOf x = 4)
    (h : b * x * b⁻¹ = x ^ (1 + 2)) (s : ℤ) :
    (x ^ s * b) ^ 2 = x ^ (4 * s) * b ^ 2 ∧ (x ^ s * b) ^ 2 = b ^ 2 := by
  have e := power_formula h s 2
  have c : s * ∑ i ∈ Finset.range 2, (((1 + 2 : ℕ)) : ℤ) ^ i = 4 * s := by
    simp [Finset.sum_range_succ]; ring
  rw [c] at e
  refine ⟨e, ?_⟩
  have x4 : x ^ (4 : ℤ) = 1 := by
    have := pow_orderOf_eq_one x
    rw [ox] at this
    exact_mod_cast this
  rw [e, zpow_mul, x4, one_zpow, one_mul]

/-- `x.grp.pgroups.order-p-cubed.15.solution`. -/
theorem order_eight_outside :
    (∀ (G : Type*) [Group G], Nat.card G = 8 → (¬ ∀ u v : G, u * v = v * u) →
      ∀ x : G, orderOf x = 4 →
      (∀ b : G, b ∉ zpowers x → b * x * b⁻¹ = x⁻¹ ∧ x⁻¹ = x ^ (1 + 2) ∧
        (∀ s : ℤ, (x ^ s * b) ^ 2 = b ^ 2) ∧ (b ^ 2 = 1 ∨ b ^ 2 = x ^ 2)) ∧
      (((∀ b : G, b ∉ zpowers x → orderOf b = 2) ∧ Nonempty (G ≃* DihedralGroup 4)) ∨
       ((∀ b : G, b ∉ zpowers x → orderOf b = 4) ∧ Nonempty (G ≃* QuaternionGroup 2)))) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ u v : G, u * v = v * u) → ∀ x b : G, orderOf x = p ^ 2 → b ∉ zpowers x →
      b * x * b⁻¹ = x ^ (1 + p) →
      (∀ s : ℤ, (x ^ s * b) ^ p =
        x ^ (s * ∑ i ∈ Finset.range p, ((1 + p : ℕ) : ℤ) ^ i) * b ^ p) ∧
      (∑ i ∈ Finset.range p, (1 + (p : ℤ)) ^ i ≡ p [ZMOD (p : ℤ) ^ 2]) ∧
      (∃ s : ℤ, orderOf (x ^ s * b) = p)) ∧
    ((1 + (1 + 2) = 4) ∧ 4 % 4 = 0 ∧
      ∀ (G : Type*) [Group G] (x b : G), orderOf x = 4 → b * x * b⁻¹ = x ^ (1 + 2) →
        ∀ s : ℤ, (x ^ s * b) ^ 2 = x ^ (4 * s) * b ^ 2 ∧ (x ^ s * b) ^ 2 = b ^ 2) := by
  refine ⟨?_, ?_, rfl, rfl, fun G _ x b ox h s => eight_squares x b ox h s⟩
  · intro G _ card nab x ox
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
    have index : (zpowers x).index = 2 := by
      have h := (zpowers x).card_mul_index
      rw [Nat.card_zpowers, ox, card] at h
      omega
    have normal : (zpowers x).Normal := normal_of_index_eq_two index
    have x4 : x ^ 4 = 1 := ox ▸ pow_orderOf_eq_one x
    have inv3 : x⁻¹ = x ^ (1 + 2) := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact x4)
    have data (b : G) (hb : b ∉ zpowers x) : b * x * b⁻¹ = x⁻¹ ∧ x⁻¹ = x ^ (1 + 2) ∧
        (∀ s : ℤ, (x ^ s * b) ^ 2 = b ^ 2) ∧ (b ^ 2 = 1 ∨ b ^ 2 = x ^ 2) := by
      have gen : closure {x, b} = (⊤ : Subgroup G) := by
        have le : zpowers x ≤ closure {x, b} := zpowers_le.mpr (subset_closure (by simp))
        have lt : zpowers x ≠ closure {x, b} := fun h => hb (h ▸ subset_closure (by simp))
        have d := card_dvd_of_le le
        have d8 := (closure {x, b}).card_subgroup_dvd_card
        rw [Nat.card_zpowers, ox] at d
        rw [card] at d8
        have le8 := Nat.le_of_dvd (by decide) d8
        have ne4 : Nat.card (closure {x, b}) ≠ 4 := fun h =>
          lt (eq_of_le_of_card_ge le (by rw [h, Nat.card_zpowers, ox]))
        have pos : 0 < Nat.card (closure {x, b}) := Nat.card_pos
        exact eq_top_of_card_eq _ (by rw [card]; omega)
      have conj : b * x * b⁻¹ = x⁻¹ := by
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (normal.conj_mem x (mem_zpowers x) b)
        have hk : x ^ k = b * x * b⁻¹ := hk
        have o : orderOf (x ^ k) = 4 := by
          rw [hk]
          exact (MulEquiv.orderOf_eq (MulAut.conj b) x).trans ox
        rw [← pow_mod_orderOf, ox] at hk o
        have : k % 4 < 4 := Nat.mod_lt _ (by decide)
        have cases : k % 4 = 1 ∨ k % 4 = 3 := by
          rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h
          · rw [h, pow_zero, orderOf_one] at o; omega
          · exact .inl h
          · have : (x ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact x4
            have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one this)
            rw [h] at o; omega
          · exact .inr h
        rcases cases with h | h
        · rw [h, pow_one] at hk
          exfalso
          apply nab
          have c : Commute b x := by
            change b * x = x * b
            exact mul_inv_eq_iff_eq_mul.mp hk.symm
          have : IsMulCommutative (closure {x, b}) := by
            apply isMulCommutative_closure
            intro u hu v hv ne
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (ne rfl).elim
            · exact c.symm
            · exact c
            · exact (ne rfl).elim
          intro u v
          have hu : u ∈ closure {x, b} := gen ▸ mem_top u
          have hv : v ∈ closure {x, b} := gen ▸ mem_top v
          exact congrArg Subtype.val
            (this.is_comm.comm (⟨u, hu⟩ : closure {x, b}) ⟨v, hv⟩)
        · rw [h] at hk
          rw [← hk, inv3]
      have sq (s : ℤ) : (x ^ s * b) ^ 2 = b ^ 2 := (eight_squares x b ox (conj.trans inv3) s).2
      refine ⟨conj, inv3, sq, ?_⟩
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (sq_mem_of_index_two index b)
      have c (i : ℤ) : b * x ^ i * b⁻¹ = x ^ (-i) := by
        rw [← conj_zpow, conj, inv_zpow']
      exact (fill_step x b ox k c hk.symm).2.2.2.2
    refine ⟨data, ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, b ∉ zpowers x := by
      by_contra! h
      have e := Nat.card_zpowers x
      rw [(zpowers x).eq_top_iff'.mpr h, card_top, card, ox] at e
      contradiction
    have x21 : x ^ 2 ≠ 1 := fun h => by
      have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h)
      omega
    have same (c : G) (hc : c ∉ zpowers x) : c ^ 2 = b ^ 2 := by
      have mem : c * b⁻¹ ∈ zpowers x := by
        rw [mul_mem_iff_of_index_two index, inv_mem_iff]
        exact iff_of_false hc hb
      obtain ⟨s, hs⟩ := mem_zpowers_iff.mp mem
      have : c = x ^ s * b := by rw [hs, inv_mul_cancel_right]
      rw [this]
      exact (data b hb).2.2.1 s
    have ne1 (c : G) (hc : c ∉ zpowers x) : c ≠ 1 := fun h => hc (h ▸ one_mem _)
    have pc := Eight.pair_case card nab
    rcases (data b hb).2.2.2 with h | h
    · have o (c : G) (hc : c ∉ zpowers x) : orderOf c = 2 :=
        orderOf_eq_prime ((same c hc).trans h) (ne1 c hc)
      refine .inl ⟨o, pc.resolve_right ?_⟩
      rintro ⟨e⟩
      have q : Nat.card {g : G // orderOf g = 2} = 1 :=
        (involutions_congr e).trans (involutions_quaternion (n := 3) (by decide))
      obtain ⟨sub, -⟩ := Nat.card_eq_one_iff_unique.mp q
      have xb : x * b ∉ zpowers x := fun h => hb ((mul_mem_cancel_left (mem_zpowers x)).mp h)
      have eq : x * b = b := congrArg Subtype.val
        (Subsingleton.elim (α := {g : G // orderOf g = 2}) ⟨_, o _ xb⟩ ⟨_, o b hb⟩)
      have : x = 1 := mul_right_cancel (eq.trans (one_mul b).symm)
      exact x21 (by rw [this, one_pow])
    · have o (c : G) (hc : c ∉ zpowers x) : orderOf c = 4 := by
        have h2 : c ^ 2 = x ^ 2 := (same c hc).trans h
        have h4 : c ^ 2 ^ (1 + 1) = 1 := by
          change c ^ (2 * 2) = 1
          rw [pow_mul, h2, ← pow_mul]
          exact x4
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, h2]; exact x21) h4
      refine .inr ⟨o, pc.resolve_left ?_⟩
      rintro ⟨e⟩
      have inside (g : G) (hg : orderOf g = 2) : g = x ^ 2 := by
        have mem : g ∈ zpowers x := by
          by_contra hn
          rw [o g hn] at hg
          omega
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr mem
        dsimp only at hg ⊢
        rw [← pow_mod_orderOf, ox] at hg ⊢
        have : k % 4 < 4 := Nat.mod_lt _ (by decide)
        rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h
        · rw [h, pow_zero, orderOf_one] at hg; omega
        · rw [h, pow_one, ox] at hg; omega
        · rw [h]
        · rw [h] at hg
          have h3 : x ^ 3 = x⁻¹ := inv3.symm
          rw [h3, orderOf_inv, ox] at hg
          omega
      have o2 (i : ZMod 4) : orderOf (e.symm (DihedralGroup.sr i)) = 2 :=
        (MulEquiv.orderOf_eq e.symm _).trans (DihedralGroup.orderOf_sr i)
      have eq := e.symm.injective ((inside _ (o2 0)).trans (inside _ (o2 1)).symm)
      exact absurd eq (by decide)
  · intro p _ odd G _ card nab x b ox hb conj
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.ne_zero))
    have geo : ∑ i ∈ Finset.range p, (1 + (p : ℤ)) ^ i ≡ p [ZMOD (p : ℤ) ^ 2] := by
      have h := geom_odd (p := p) (n := 3) (hp.odd_of_ne_two odd) le_rfl
      simpa using h
    have formula (s : ℤ) := power_formula conj s p
    refine ⟨formula, geo, ?_⟩
    have index : (zpowers x).index = p := by
      have h := (zpowers x).card_mul_index
      rw [Nat.card_zpowers, ox, card, pow_succ p 2] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h
    have normal : (zpowers x).Normal := by
      refine normal_of_index_eq_minFac_card ?_
      rw [index, card, hp.pow_minFac (by decide)]
    have bp : b ^ p ∈ zpowers x := by
      rw [← index]
      exact pow_index_mem _ _
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp bp
    have pm : (p : ℤ) ∣ m := by
      have h : x ^ (m * p) = 1 := by
        rw [zpow_mul, hm, zpow_natCast, ← pow_mul, ← sq]
        exact Omega.pow_square card nab b
      have d := orderOf_dvd_iff_zpow_eq_one.mpr h
      rw [ox] at d
      push_cast at d
      rw [sq] at d
      exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hp.ne_zero) d
    obtain ⟨j, hj⟩ := pm
    refine ⟨-j, orderOf_eq_prime ?_ ?_⟩
    · rw [formula, ← hm, ← zpow_add]
      apply orderOf_dvd_iff_zpow_eq_one.mp
      rw [ox, hj]
      have h := geo.dvd
      push_cast at h ⊢
      have e : -j * ∑ i ∈ Finset.range p, (1 + (p : ℤ)) ^ i + p * j =
          j * (p - ∑ i ∈ Finset.range p, (1 + (p : ℤ)) ^ i) := by ring
      rw [e]
      exact Dvd.dvd.mul_left h j
    · intro h
      apply hb
      have : b = (x ^ (-j))⁻¹ := eq_inv_of_mul_eq_one_right h
      rw [this]
      exact inv_mem (zpow_mem (mem_zpowers x) _)

/-! ## Exercise 16 -/

/-- The subgroup generated by the elements of order `p`. -/
abbrev omega1 (p : ℕ) (G : Type*) [Group G] : Subgroup G := closure {x : G | orderOf x = p}

lemma card_omega_of_kernel {G : Type*} [Group G] [Finite G] {p e : ℕ} (hp : p.Prime)
    (K : Subgroup G) (hK : ∀ g, g ∈ K ↔ g ^ p = 1)
    (he : Nat.card {x : G // orderOf x = p} = e) : omega1 p G = K ∧ Nat.card (omega1 p G) = e + 1 := by
  have eq : omega1 p G = K := by
    apply le_antisymm
    · rw [closure_le]
      intro x hx
      exact (hK x).mpr ((show orderOf x = p from hx) ▸ pow_orderOf_eq_one x)
    · intro g hg
      by_cases h : g = 1
      · rw [h]; exact one_mem _
      · have : Fact p.Prime := ⟨hp⟩
        exact subset_closure (orderOf_eq_prime ((hK g).mp hg) h)
  refine ⟨eq, ?_⟩
  rw [eq, ← he]
  have : Nat.card K = Nat.card {g : G // g ^ p = 1} := Nat.card_congr (Equiv.subtypeEquivRight hK)
  rw [this, ElementsOfOrderP.card_solutions hp]

lemma card_omega_comm {G : Type*} [CommGroup G] [Finite G] {p e : ℕ} (hp : p.Prime)
    (he : Nat.card {x : G // orderOf x = p} = e) : Nat.card (omega1 p G) = e + 1 :=
  (card_omega_of_kernel hp (powMonoidHom p : G →* G).ker (fun _ => Iff.rfl) he).2

/-- A group of order `p ^ 3` generated by two elements of order dividing `p` is `H_p`. -/
lemma iso_heis {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (card : Nat.card G = p ^ 3)
    {u v : G} (nc : u * v ≠ v * u) (hu : u ^ p = 1) (hv : v ^ p = 1) :
    Hyp p u v := by
  have nab : ¬ ∀ a b : G, a * b = b * a := fun h => nc (h u v)
  have cen : ⁅u, v⁆ ∈ center G :=
    CentralQuotientPSquared.derived_le (Omega.center_index card nab)
      (commutator_mem_commutator (mem_top u) (mem_top v))
  refine ⟨card, mt commutatorElement_eq_one_iff_mul_comm.mp nc, ?_, ?_, hu, hv,
    Omega.center_pow card nab _ cen⟩
  · exact (mem_center_iff.mp cen u).symm
  · exact (mem_center_iff.mp cen v).symm

lemma abelian_of_small {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
    (card : Nat.card G = p ^ 3) (H : Subgroup G) (hH : H ≠ ⊤) : IsMulCommutative H := by
  have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.out.ne_zero))
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).mp (card ▸ H.card_subgroup_dvd_card)
  have k3 : k ≠ 3 := fun h => hH (eq_top_of_card_eq _ (by rw [e, h, card]))
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by simpa using e)).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · have : IsCyclic H := isCyclic_of_prime_card (p := p) (by simpa using e)
    exact ⟨⟨fun a b => IsCyclic.commGroup.mul_comm a b⟩⟩
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq e

/-- The modular group `M₁₆`, taken abstractly with its two generators. -/
lemma exists_modular_sixteen : ∃ (M : Type) (_ : Group M) (x y : M), Nat.card M = 2 ^ 4 ∧
    IsPair 2 4 x y (1 + 2 ^ (4 - 2)) 0 := by
  have h34 : 3 ≤ 4 := by decide
  have adm := modular_admissible (p := 2) (n := 4) h34
  exact ⟨_, _, _, _, card_model (by decide) adm, isPair_model adm⟩

set_option maxHeartbeats 1000000 in
/-- `x.grp.pgroups.order-p-cubed.16.solution`. -/
theorem generation_and_subgroups :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Nat.card (omega1 p (C (p ^ 3))) = p ∧
      Nat.card (omega1 p (C (p ^ 2) × C p)) = p ^ 2 ∧
      Nat.card (omega1 p (Fin 3 → C p)) = p ^ 3 ∧
      Nat.card (omega1 p (Heis p)) = p ^ 3 ∧ omega1 p (Heis p) = ⊤ ∧
      Nat.card (omega1 p (PSquaredByPRecognition.Model p)) = p ^ 2 ∧
      omega1 p (Fin 3 → C p) = ⊤ ∧
      omega1 p (C (p ^ 3)) ≠ ⊤ ∧ omega1 p (C (p ^ 2) × C p) ≠ ⊤ ∧
      omega1 p (PSquaredByPRecognition.Model p) ≠ ⊤) ∧
    (Nat.card (omega1 2 (C 8)) = 2 ∧ Nat.card (omega1 2 (C 4 × C 2)) = 4 ∧
      Nat.card (omega1 2 (Fin 3 → C 2)) = 8 ∧ Nat.card (omega1 2 (DihedralGroup 4)) = 8 ∧
      Nat.card (omega1 2 (QuaternionGroup 2)) = 2 ∧
      omega1 2 (Fin 3 → C 2) = ⊤ ∧ omega1 2 (DihedralGroup 4) = ⊤ ∧
      omega1 2 (C 8) ≠ ⊤ ∧ omega1 2 (C 4 × C 2) ≠ ⊤ ∧ omega1 2 (QuaternionGroup 2) ≠ ⊤ ∧
      Nonempty (Heis 2 ≃* DihedralGroup 4)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (∀ H : Subgroup G, H ≠ ⊤ → IsMulCommutative H) ∧
      ((∃ u v : G, orderOf u = p ∧ orderOf v = p ∧ closure {u, v} = ⊤) ↔
        Nonempty (G ≃* Heis p))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (¬ ∀ a b : Heis p, a * b = b * a) ∧
      (¬ ∀ a b : PSquaredByPRecognition.Model p, a * b = b * a)) ∧
    ((¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
      (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
      orderOf (DihedralGroup.sr 0 : DihedralGroup 4) = 2 ∧
      orderOf (DihedralGroup.sr 1 : DihedralGroup 4) = 2 ∧
      closure {(DihedralGroup.sr 0 : DihedralGroup 4), DihedralGroup.sr 1} = ⊤) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (C p × Heis p) = p ^ 4 ∧
      ∃ H : Subgroup (C p × Heis p), H ≠ ⊤ ∧ Nonempty (H ≃* Heis p) ∧ ¬ IsMulCommutative H) ∧
    (∃ (M : Type) (_ : Group M) (x y : M), Nat.card M = 16 ∧ orderOf x = 8 ∧ orderOf y = 2 ∧
      y * x * y⁻¹ = x ^ 5 ∧ (¬ ∀ a b : M, a * b = b * a) ∧
      (∀ H : Subgroup M, H ≠ ⊤ → IsMulCommutative H) ∧
      Nat.card {H : Subgroup M // Nat.card H = 8} = 3) ∧
    (∀ (G : Type*) [Group G], (¬ ∀ a b : G, a * b = b * a) →
      (∀ H : Subgroup G, H ≠ ⊤ → IsMulCommutative H) → ∃ a b : G, closure {a, b} = ⊤) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heisTwo : Nonempty (Heis 2 ≃* DihedralGroup 4) := heisenberg_semidirect.2.1
  have ne_top {L : Type} [Group L] (H : Subgroup L) (h : Nat.card H ≠ Nat.card L) : H ≠ ⊤ :=
    fun e => h (by rw [e, card_top])
  have dgen : closure {(DihedralGroup.sr 0 : DihedralGroup 4), DihedralGroup.sr 1} = ⊤ := by
    rw [eq_top_iff]
    intro g _
    set H := closure {(DihedralGroup.sr 0 : DihedralGroup 4), DihedralGroup.sr 1} with hH
    have s0 : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ H := subset_closure (by simp)
    have s1 : (DihedralGroup.sr 1 : DihedralGroup 4) ∈ H := subset_closure (by simp)
    have r1 : (DihedralGroup.r 1 : DihedralGroup 4) ∈ H := by
      have h := mul_mem s0 s1
      rwa [DihedralGroup.sr_mul_sr, sub_zero] at h
    have rot (i : ZMod 4) : (DihedralGroup.r i : DihedralGroup 4) ∈ H := by
      have h := pow_mem r1 i.val
      rwa [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at h
    rcases g with i | i
    · exact rot i
    · have h := mul_mem s0 (rot i)
      rwa [DihedralGroup.sr_mul_r, zero_add] at h
  refine ⟨?_, ?_, ?_, fun p _ => ⟨Shared.heisNC p, Shared.modelNC p⟩,
    ⟨Shared.dNC, Shared.qNC, DihedralGroup.orderOf_sr 0, DihedralGroup.orderOf_sr 1, dgen⟩,
    ?_, ?_, ?_⟩
  · intro p _ odd
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    have p1 := hp.one_le
    have q2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have q3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
    have l1 : p < p ^ 3 := by simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 3 by decide)
    have l2 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
    obtain ⟨r1, r2, r3⟩ := Counts.rows hp
    have c1 : Nat.card (C (p ^ 3)) = p ^ 3 := Nat.card_zmod _
    have c2 : Nat.card (C (p ^ 2) × C p) = p ^ 3 := by
      rw [Nat.card_prod, show Nat.card (C (p ^ 2)) = p ^ 2 from Nat.card_zmod _,
        show Nat.card (C p) = p from Nat.card_zmod _, ← pow_succ]
    have c3 : Nat.card (Fin 3 → C p) = p ^ 3 := by
      rw [Nat.card_fun, show Nat.card (C p) = p from Nat.card_zmod _, Nat.card_fin]
    have : Finite (C (p ^ 3)) := Nat.finite_of_card_ne_zero (by rw [c1]; positivity)
    have : Finite (C (p ^ 2) × C p) := Nat.finite_of_card_ne_zero (by rw [c2]; positivity)
    have : Finite (Fin 3 → C p) := Nat.finite_of_card_ne_zero (by rw [c3]; positivity)
    have a1 : Nat.card (omega1 p (C (p ^ 3))) = p := by
      rw [card_omega_comm hp r1.elements₁]; omega
    have a2 : Nat.card (omega1 p (C (p ^ 2) × C p)) = p ^ 2 := by
      rw [card_omega_comm hp r2.elements₁]; omega
    have a3 : Nat.card (omega1 p (Fin 3 → C p)) = p ^ 3 := by
      rw [card_omega_comm hp r3.elements₁]; omega
    have cH : Nat.card (Heis p) = p ^ 3 := Heis.card_heis p
    have : Finite (Heis p) := Nat.finite_of_card_ne_zero (by rw [cH]; positivity)
    have hH := Table.heisenberg (p := p) odd
    have a4 := card_omega_of_kernel hp (⊤ : Subgroup (Heis p))
      (fun g => iff_of_true (mem_top g) (Shared.heisPow odd g)) hH.elements₁
    have cM : Nat.card (PSquaredByPRecognition.Model p) = p ^ 3 :=
      (PSquaredByPRecognition.model_hyp p).card
    have : Finite (PSquaredByPRecognition.Model p) :=
      Nat.finite_of_card_ne_zero (by rw [cM]; positivity)
    have hM := Table.semidirect (p := p) odd
    have a5 : Nat.card (omega1 p (PSquaredByPRecognition.Model p)) = p ^ 2 := by
      rw [(card_omega_of_kernel hp _ (Omega.power_ker odd cM (Shared.modelNC p)) hM.elements₁).2]
      omega
    have top3 : omega1 p (Fin 3 → C p) = ⊤ := eq_top_of_card_eq _ (a3.trans c3.symm)
    refine ⟨a1, a2, a3, by rw [a4.2]; omega, a4.1, a5, top3, ?_, ?_, ?_⟩
    · exact ne_top _ (by rw [a1, c1]; exact l1.ne)
    · exact ne_top _ (by rw [a2, c2]; exact l2.ne)
    · exact ne_top _ (by rw [a5, cM]; exact l2.ne)
  · obtain ⟨-, r1, r2, r3⟩ := Counts.certificate
    have c1 : Nat.card (C 8) = 8 := Nat.card_zmod _
    have c2 : Nat.card (C 4 × C 2) = 8 := by
      rw [Nat.card_prod, show Nat.card (C 4) = 4 from Nat.card_zmod _,
        show Nat.card (C 2) = 2 from Nat.card_zmod _]
    have c3 : Nat.card (Fin 3 → C 2) = 8 := by
      rw [Nat.card_fun, show Nat.card (C 2) = 2 from Nat.card_zmod _, Nat.card_fin]
      rfl
    have a1 : Nat.card (omega1 2 (C 8)) = 2 := card_omega_comm Nat.prime_two r1.elements₁
    have a2 : Nat.card (omega1 2 (C 4 × C 2)) = 4 := card_omega_comm Nat.prime_two r2.elements₁
    have a3 : Nat.card (omega1 2 (Fin 3 → C 2)) = 8 := card_omega_comm Nat.prime_two r3.elements₁
    have cD : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
    have d5 : Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 :=
      involutions_dihedral (n := 3) (by decide)
    have a4 : Nat.card (omega1 2 (DihedralGroup 4)) = 8 := by
      have le : Nat.card {x : DihedralGroup 4 // orderOf x = 2} <
          Nat.card (omega1 2 (DihedralGroup 4)) := by
        let f : Option {x : DihedralGroup 4 // orderOf x = 2} → omega1 2 (DihedralGroup 4) :=
          fun o => o.elim 1 fun x => ⟨x.1, subset_closure x.2⟩
        have inj : Function.Injective f := by
          have ne (x : {x : DihedralGroup 4 // orderOf x = 2}) : x.1 ≠ 1 := fun h => by
            have := x.2
            rw [h, orderOf_one] at this
            omega
          intro s t h
          match s, t, h with
          | none, none, _ => rfl
          | none, some y, h => exact absurd (congrArg Subtype.val h).symm (ne y)
          | some x, none, h => exact absurd (congrArg Subtype.val h) (ne x)
          | some x, some y, h =>
            have h' := congrArg Subtype.val h
            change x.1 = y.1 at h'
            exact congrArg some (Subtype.ext h')
        have := Nat.card_le_card_of_injective f inj
        rw [Finite.card_option] at this
        omega
      have d := (omega1 2 (DihedralGroup 4)).card_subgroup_dvd_card
      rw [cD] at d
      rw [d5] at le
      have := Nat.le_of_dvd (by decide) d
      rcases (show Nat.card (omega1 2 (DihedralGroup 4)) = 6 ∨
        Nat.card (omega1 2 (DihedralGroup 4)) = 7 ∨
        Nat.card (omega1 2 (DihedralGroup 4)) = 8 by omega) with h | h | h
      · rw [h] at d; omega
      · rw [h] at d; omega
      · exact h
    have cQ : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have q1 : Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1 :=
      involutions_quaternion (n := 3) (by decide)
    have a5 : Nat.card (omega1 2 (QuaternionGroup 2)) = 2 := by
      obtain ⟨sub, ⟨z⟩⟩ := Nat.card_eq_one_iff_unique.mp q1
      have eq : omega1 2 (QuaternionGroup 2) = zpowers z.1 := by
        apply le_antisymm
        · rw [closure_le]
          intro w hw
          have h : w = z.1 := congrArg Subtype.val (Subsingleton.elim
            (α := {x : QuaternionGroup 2 // orderOf x = 2}) ⟨w, hw⟩ z)
          rw [h]
          exact mem_zpowers _
        · rw [zpowers_le]
          exact subset_closure z.2
      rw [eq, Nat.card_zpowers, z.2]
    refine ⟨a1, a2, a3, a4, a5, eq_top_of_card_eq _ (a3.trans c3.symm),
      eq_top_of_card_eq _ (a4.trans cD.symm), ?_, ?_, ?_, heisTwo⟩
    · exact ne_top _ (by rw [a1, c1]; decide)
    · exact ne_top _ (by rw [a2, c2]; decide)
    · exact ne_top _ (by rw [a5, cQ]; decide)
  · intro p _ G _ card
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.ne_zero))
    refine ⟨abelian_of_small card, ?_, ?_⟩
    · rintro ⟨u, v, ou, ov, gen⟩
      have hu : u ^ p = 1 := ou ▸ pow_orderOf_eq_one u
      have hv : v ^ p = 1 := ov ▸ pow_orderOf_eq_one v
      have nc : u * v ≠ v * u := by
        intro c
        have : IsMulCommutative (closure {u, v}) := by
          apply isMulCommutative_closure
          intro a ha b hb ne
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (ne rfl).elim
          · exact c
          · exact c.symm
          · exact (ne rfl).elim
        have comm (a b : G) : a * b = b * a :=
          congrArg Subtype.val (this.is_comm.comm (⟨a, gen ▸ mem_top a⟩ : closure {u, v})
            ⟨b, gen ▸ mem_top b⟩)
        let : CommGroup G := { ‹Group G› with mul_comm := comm }
        have top : zpowers u ⊔ zpowers v = ⊤ := by
          rw [eq_top_iff, ← gen, closure_le]
          rintro a (rfl | rfl)
          · exact Subgroup.mem_sup_left (mem_zpowers _)
          · exact Subgroup.mem_sup_right (mem_zpowers _)
        let f : zpowers u × zpowers v →* G := (zpowers u).subtype.coprod (zpowers v).subtype
        have surj : Function.Surjective f := by
          intro g
          obtain ⟨a, ha, b, hb, e⟩ := mem_sup.mp (top ▸ mem_top g : g ∈ zpowers u ⊔ zpowers v)
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), e⟩
        have le := Nat.card_le_card_of_surjective f surj
        rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, ou, ov, card, ← sq] at le
        exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (show 2 < 3 by decide))) le
      obtain ⟨e, -⟩ := (iso_heis card nc hu hv).exists_iso (heis_hyp p)
      exact ⟨e⟩
    · rintro ⟨e⟩
      have h := heis_hyp p
      have ox : orderOf (Heis.X p) = p := orderOf_eq_prime h.x_pow (fun eq => h.ne (by rw [eq]; simp))
      have oy : orderOf (Heis.Y p) = p := orderOf_eq_prime h.y_pow (fun eq => h.ne (by rw [eq]; simp))
      refine ⟨e.symm (Heis.X p), e.symm (Heis.Y p), (MulEquiv.orderOf_eq e.symm _).trans ox,
        (MulEquiv.orderOf_eq e.symm _).trans oy, ?_⟩
      have m := MonoidHom.map_closure e.symm.toMonoidHom {Heis.X p, Heis.Y p}
      rw [h.generate, Set.image_pair] at m
      exact m.symm.trans (map_top_of_surjective _ e.symm.surjective)
  · intro p _
    have hp : p.Prime := Fact.out
    have cH : Nat.card (Heis p) = p ^ 3 := Heis.card_heis p
    have cC : Nat.card (C p) = p := Nat.card_zmod p
    have card : Nat.card (C p × Heis p) = p ^ 4 := by
      rw [Nat.card_prod, cC, cH, ← pow_succ']
    refine ⟨card, (MonoidHom.inr (C p) (Heis p)).range, ?_,
      ⟨(MonoidHom.ofInjective (f := MonoidHom.inr (C p) (Heis p))
        (fun _ _ h => congrArg Prod.snd h)).symm⟩, ?_⟩
    · intro h
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      have mem : ((Multiplicative.ofAdd 1, 1) : C p × Heis p) ∈ (MonoidHom.inr (C p) (Heis p)).range :=
        h ▸ mem_top _
      obtain ⟨u, hu⟩ := mem
      have := congrArg Prod.fst hu
      exact one_ne_zero (ofAdd_eq_one.mp this.symm)
    · intro h
      have c := h.is_comm.comm ⟨MonoidHom.inr (C p) (Heis p) (Heis.X p), _, rfl⟩
        ⟨MonoidHom.inr (C p) (Heis p) (Heis.Y p), _, rfl⟩
      have c' := congrArg (fun t => t.1.2) c
      exact (heis_hyp p).ne (commutatorElement_eq_one_iff_mul_comm.mpr c')
  · obtain ⟨M, inst, x, y, cM, hy⟩ := exists_modular_sixteen
    have hp := hy
    have ox : orderOf x = 8 := hp.order.trans (by norm_num)
    have act : y * x * y⁻¹ = x ^ 5 := by
      have := hy.act
      exact this.trans (by exact_mod_cast rfl)
    have y2 : y ^ 2 = 1 := by
      have := hy.pow
      simpa using this
    have y1 : y ≠ 1 := fun h => hy.out (h ▸ one_mem _)
    have oy : orderOf y = 2 := orderOf_eq_prime y2 y1
    have nab : ¬ ∀ a b : M, a * b = b * a := by
      intro h
      rw [h y x, mul_inv_cancel_right] at act
      have : x ^ 4 = 1 := by
        rw [show (5 : ℕ) = 1 + 4 from rfl, pow_add, pow_one] at act
        exact mul_left_cancel (act.symm.trans (mul_one x).symm)
      have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one this)
      omega
    have : Finite M := Nat.finite_of_card_ne_zero (by rw [cM]; decide)
    have pg : IsPGroup 2 M := IsPGroup.of_card cM
    have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by rw [cM]; decide)
    have x2c : zpowers (x ^ 2) ≤ center M := by
      rw [zpowers_le, mem_center_iff]
      intro g
      have gen : closure {x, y} = (⊤ : Subgroup M) := by
        have le : zpowers x ≤ closure {x, y} := zpowers_le.mpr (subset_closure (by simp))
        have lt : zpowers x ≠ closure {x, y} := fun h => hy.out (h ▸ subset_closure (by simp))
        have d := card_dvd_of_le le
        have d16 := (closure {x, y}).card_subgroup_dvd_card
        rw [Nat.card_zpowers, ox] at d
        rw [cM] at d16
        have le16 := Nat.le_of_dvd (by decide) d16
        have ne8 : Nat.card (closure {x, y}) ≠ 8 := fun h =>
          lt (eq_of_le_of_card_ge le (by rw [h, Nat.card_zpowers, ox]))
        have pos : 0 < Nat.card (closure {x, y}) := Nat.card_pos
        have le16' : Nat.card (closure {x, y}) ≤ 16 := by simpa using le16
        exact eq_top_of_card_eq _ (by rw [cM]; change _ = 16; omega)
      have hg : g ∈ closure {x, y} := gen ▸ mem_top g
      have comm : closure {x, y} ≤ centralizer {x ^ 2} := by
        rw [closure_le]
        rintro a (rfl | rfl)
        · rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
          exact (Commute.self_pow _ 2).eq
        · rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
          have h : a * x ^ 2 * a⁻¹ = x ^ 2 := by
            rw [← conj_pow, act, ← pow_mul]
            have x8 : x ^ 8 = 1 := ox ▸ pow_orderOf_eq_one x
            rw [show 5 * 2 = 8 + 2 from rfl, pow_add, x8, one_mul]
          exact mul_inv_eq_iff_eq_mul.mp h
      exact mem_centralizer_singleton_iff.mp (comm hg)
    have frat : zpowers (x ^ 2) ≤ frattini M :=
      zpowers_le.mpr (FrattiniQuotient.pow_mem_frattini pg x)
    have ox2 : orderOf (x ^ 2) = 4 := by
      rw [orderOf_pow' x two_ne_zero, ox]
      rfl
    have max (H : Subgroup M) (hH : IsCoatom H) : IsMulCommutative H ∧ Nat.card H = 8 := by
      have size : Nat.card H = 8 := by
        have h := (MaximalSubgroupsHaveIndexP.normaliser_of_a_maximal_subgroup pg).2.1 H
        have i := h.mp hH
        have c := H.card_mul_index
        rw [i, cM] at c
        change _ = 16 at c
        omega
      refine ⟨?_, size⟩
      have le : zpowers (x ^ 2) ≤ H := frat.trans (frattini_le_coatom hH)
      let Z : Subgroup H := (zpowers (x ^ 2)).subgroupOf H
      have cZ : Nat.card Z = 4 := by
        rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, Nat.card_zpowers, ox2]
      have zc : Z ≤ center H := by
        intro z hz
        rw [mem_center_iff]
        intro g
        exact Subtype.ext (mem_center_iff.mp (x2c hz) g.1)
      have dv : 4 ∣ Nat.card (center H) := cZ ▸ card_dvd_of_le zc
      have cyc : IsCyclic (H ⧸ center H) := by
        have h := (center H).card_eq_card_quotient_mul_card_subgroup
        rw [size] at h
        have d2 : Nat.card (H ⧸ center H) ∣ 2 := by
          obtain ⟨m, hm⟩ := dv
          rw [hm] at h
          have : 2 = Nat.card (H ⧸ center H) * m := by
            have : 8 = 4 * (Nat.card (H ⧸ center H) * m) := by
              conv_lhs => rw [h]
              ring
            omega
          exact ⟨m, this⟩
        exact isCyclic_of_card_dvd_prime d2
      exact isMulCommutative_of_isCyclic_quotient_center_self H
    have prop (H : Subgroup M) (hH : H ≠ ⊤) : IsMulCommutative H := by
      obtain ⟨K, hK, le⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
      have := (max K hK).1
      refine ⟨⟨fun a b => ?_⟩⟩
      have h := congrArg Subtype.val (this.is_comm.comm (⟨a.1, le a.2⟩ : K) ⟨b.1, le b.2⟩)
      exact Subtype.ext h
    refine ⟨M, inst, x, y, cM, ox, oy, act, nab, prop, ?_⟩
    have iff' (H : Subgroup M) : Nat.card H = 8 ↔ IsCoatom H := by
      rw [(MaximalSubgroupsHaveIndexP.normaliser_of_a_maximal_subgroup pg).2.1 H]
      have c := H.card_mul_index
      rw [cM] at c
      change _ = 16 at c
      constructor
      · intro h; rw [h] at c; omega
      · intro h; rw [h] at c; omega
    have nc : ¬ IsCyclic M := fun h => nab (fun a b => IsCyclic.commGroup.mul_comm a b)
    have nf : (frattini M).index = 4 := by
      have le : Nat.card (zpowers (x ^ 2)) ∣ Nat.card (frattini M) := card_dvd_of_le frat
      rw [Nat.card_zpowers, ox2] at le
      have c := (frattini M).card_mul_index
      rw [cM] at c
      change _ = 16 at c
      have i4 : (frattini M).index ∣ 4 := by
        obtain ⟨m, hm⟩ := le
        rw [hm] at c
        exact ⟨m, by
          have : 4 * (m * (frattini M).index) = 16 := by rw [← c]; ring
          rw [mul_comm]; omega⟩
      have small : ¬ (frattini M).index ∣ 2 := by
        intro d
        have : IsCyclic (M ⧸ frattini M) := isCyclic_of_card_dvd_prime (p := 2) (by
          rwa [← index_eq_card])
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := M ⧸ frattini M)
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
        have top : zpowers h ⊔ frattini M = ⊤ := by
          rw [eq_top_iff]
          intro a _
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hg (QuotientGroup.mk a))
          rw [← QuotientGroup.mk_zpow] at hk
          have := QuotientGroup.eq.mp hk
          have e : a = h ^ k * ((h ^ k)⁻¹ * a) := by group
          rw [e]
          exact mul_mem (Subgroup.mem_sup_left (zpow_mem (mem_zpowers h) k))
            (Subgroup.mem_sup_right this)
        have := frattini_nongenerating top
        exact nc ⟨h, fun a => show a ∈ zpowers h by rw [this]; exact mem_top a⟩
      have le4 := Nat.le_of_dvd (by decide) i4
      have : (frattini M).index ≠ 0 := by
        intro h; rw [h, mul_zero] at c; omega
      rcases (show (frattini M).index = 1 ∨ (frattini M).index = 2 ∨ (frattini M).index = 3 ∨
        (frattini M).index = 4 by omega) with h | h | h | h
      · exact absurd (by rw [h]; decide) small
      · exact absurd (by rw [h]) small
      · rw [h] at i4; omega
      · exact h
    have rank : Group.rank M = 2 := by
      apply Nat.pow_right_injective (le_refl 2)
      change 2 ^ Group.rank M = 2 ^ 2
      rw [← MaximalSubgroupCount.card_quotient pg, ← index_eq_card, nf]
    rw [Nat.card_congr (Equiv.subtypeEquivRight iff')]
    have h := (MaximalSubgroupCount.hyperplanes_of_the_frattini_quotient pg).2.2.1.2
    rw [rank] at h
    simpa [Finset.sum_range_succ] using h
  · intro G _ nab prop
    push Not at nab
    obtain ⟨a, b, h⟩ := nab
    refine ⟨a, b, by_contra fun hn => h ?_⟩
    have := prop _ hn
    exact congrArg Subtype.val (this.is_comm.comm
      (⟨a, subset_closure (by simp)⟩ : closure {a, b}) ⟨b, subset_closure (by simp)⟩)

/-! ## Exercise 17 -/

/-- Automorphisms of `H_p` are the pairs of non-commuting elements of order dividing `p`. -/
lemma aut_pairs (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (MulAut (Heis p)) =
      Nat.card {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1 ∧ t.1 ^ p = 1 ∧ t.2 ^ p = 1} := by
  have h := heis_hyp p
  have nc : Heis.X p * Heis.Y p ≠ Heis.Y p * Heis.X p :=
    mt commutatorElement_eq_one_iff_mul_comm.mpr h.ne
  let F : MulAut (Heis p) →
      {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1 ∧ t.1 ^ p = 1 ∧ t.2 ^ p = 1} :=
    fun α => ⟨(α (Heis.X p), α (Heis.Y p)), by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rw [← map_mul, ← map_mul] at e
        exact nc (α.injective e)
      · show α _ ^ p = 1
        rw [← map_pow, h.x_pow, map_one]
      · show α _ ^ p = 1
        rw [← map_pow, h.y_pow, map_one]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro α β e
    have e1 : α (Heis.X p) = β (Heis.X p) := congrArg (fun t => t.1.1) e
    have e2 : α (Heis.Y p) = β (Heis.Y p) := congrArg (fun t => t.1.2) e
    have eq : Set.EqOn α.toMonoidHom β.toMonoidHom {Heis.X p, Heis.Y p} := by
      rintro g (rfl | rfl)
      · exact e1
      · exact e2
    have := MonoidHom.eq_of_eqOn_dense h.generate eq
    exact MulEquiv.ext fun g => DFunLike.congr_fun this g
  · rintro ⟨⟨u, v⟩, nc', hu, hv⟩
    have h' := iso_heis (Heis.card_heis p) nc' hu hv
    obtain ⟨e, he⟩ := h.exists_iso h'
    refine ⟨e, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simpa using he 1 0 0
    · simpa using he 0 1 0

/-- `x.grp.pgroups.order-p-cubed.17.solution`. -/
theorem aut_heisenberg :
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ u v : Heis p, closure {u, v} = ⊤ ↔ u * v ≠ v * u) ∧
      frattini (Heis p) = center (Heis p) ∧ Nat.card (center (Heis p)) = p ∧
      Nat.card {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} =
        p ^ 6 - p ^ 3 * (p ^ 2 + p - 1) ∧
      Nat.card (ConjClasses (Heis p)) = p ^ 2 + p - 1 ∧
      Nat.card {t : Heis p × Heis p // closure {t.1, t.2} = ⊤} =
        p ^ 2 * (p ^ 2 - 1) * (p ^ 2 - p)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Nat.card (MulAut (Heis p)) = Nat.card {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} ∧
      Nat.card (MulAut (Heis p)) = p ^ 2 * (p ^ 2 - 1) * (p ^ 2 - p)) ∧
    (Nat.card (MulAut (Heis 2)) = 8 ∧
      Nat.card {t : Heis 2 × Heis 2 // t.1 * t.2 ≠ t.2 * t.1} = 24 ∧
      Nat.card {t : Heis 2 × Heis 2 //
        orderOf t.1 = 2 ∧ orderOf t.2 = 2 ∧ orderOf (t.1 * t.2) = 4} = 8 ∧
      2 ^ 2 * (2 ^ 2 - 1) * (2 ^ 2 - 2) ≠ Nat.card (MulAut (Heis 2)) ∧
      Nonempty (Heis 2 ≃* DihedralGroup 4)) := by
  have main (p : ℕ) [Fact p.Prime] :
      (∀ u v : Heis p, closure {u, v} = ⊤ ↔ u * v ≠ v * u) ∧
      frattini (Heis p) = center (Heis p) ∧ Nat.card (center (Heis p)) = p ∧
      Nat.card {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} =
        p ^ 2 * (p ^ 2 - 1) * (p ^ 2 - p) := by
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    have card : Nat.card (Heis p) = p ^ 3 := Heis.card_heis p
    have : Finite (Heis p) := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.ne_zero))
    have nab : ¬ ∀ a b : Heis p, a * b = b * a := Shared.heisNC p
    have hi := Omega.center_index card nab
    have cz := Omega.center_card card nab
    have hf : frattini (Heis p) = center (Heis p) := by
      have h := CentralQuotientPSquared.by_centralisers hi
      have he : _root_.commutator (Heis p) = center (Heis p) := eq_of_le_of_card_ge h.1.2
        (by rw [h.2.1.1, cz])
      refine le_antisymm (FrattiniQuotient.frattini_le (p := p) _
        (CentralQuotientPSquared.pow_mem hi) h.1.2) ?_
      rw [← he]
      exact FrattiniQuotient.commutator_le_frattini (IsPGroup.of_card card)
    have gen (u v : Heis p) : closure {u, v} = ⊤ ↔ u * v ≠ v * u := by
      constructor
      · intro top c
        apply nab
        have : IsMulCommutative (closure {u, v}) := by
          apply isMulCommutative_closure
          intro a ha b hb ne
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (ne rfl).elim
          · exact c
          · exact c.symm
          · exact (ne rfl).elim
        intro a b
        exact congrArg Subtype.val (this.is_comm.comm (⟨a, top ▸ mem_top a⟩ : closure {u, v})
          ⟨b, top ▸ mem_top b⟩)
      · intro nc
        by_contra ne
        apply nc
        obtain ⟨K, hK, le⟩ := (eq_top_or_exists_le_coatom (closure {u, v})).resolve_left ne
        have ab := abelian_of_small card K hK.1
        exact congrArg Subtype.val (ab.is_comm.comm
          (⟨u, le (subset_closure (by simp))⟩ : K) ⟨v, le (subset_closure (by simp))⟩)
    refine ⟨gen, hf, cz, ?_⟩
    -- count non-commuting pairs through the images in the plane
    let V := Multiplicative (ZMod p) × Multiplicative (ZMod p)
    have bij : {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} ≃
        {m : Matrix (Fin 2) (Fin 2) (ZMod p) // m.det ≠ 0} × (ZMod p × ZMod p) :=
      { toFun := fun t => (⟨!![t.1.1.a, t.1.2.a; t.1.1.b, t.1.2.b], by
            rw [Matrix.det_fin_two_of, sub_ne_zero]
            exact mt (heis_commute _ _).mpr t.2⟩, (t.1.1.c, t.1.2.c))
        invFun := fun s => ⟨(⟨s.1.1 0 0, s.1.1 1 0, s.2.1⟩, ⟨s.1.1 0 1, s.1.1 1 1, s.2.2⟩), by
            intro c
            apply s.1.2
            rw [Matrix.det_fin_two, sub_eq_zero]
            exact (heis_commute _ _).mp c⟩
        left_inv := fun _ => rfl
        right_inv := fun s => by
          refine Prod.ext (Subtype.ext ?_) rfl
          exact (Matrix.eta_fin_two s.1.1).symm }
    have gl : Nat.card {m : Matrix (Fin 2) (Fin 2) (ZMod p) // m.det ≠ 0} =
        (p ^ 2 - 1) * (p ^ 2 - p) := by
      have e : {m : Matrix (Fin 2) (Fin 2) (ZMod p) // m.det ≠ 0} ≃ GL (Fin 2) (ZMod p) :=
        { toFun := fun m => Matrix.GeneralLinearGroup.mkOfDetNeZero m.1 m.2
          invFun := fun g => ⟨g.1, (Matrix.GeneralLinearGroup.det g).ne_zero⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Units.ext rfl }
      rw [Nat.card_congr e, Matrix.card_GL_field, ZMod.card]
      simp [Fin.prod_univ_two]
    rw [Nat.card_congr bij, Nat.card_prod, Nat.card_prod, gl, Nat.card_zmod]
    ring
  have poly (p : ℕ) (hp : 2 ≤ p) :
      p ^ 2 * (p ^ 2 - 1) * (p ^ 2 - p) = p ^ 6 - p ^ 3 * (p ^ 2 + p - 1) := by
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
    have h3 : 1 ≤ p ^ 2 + p := by omega
    have h4 : p ^ 3 * (p ^ 2 + p - 1) ≤ p ^ 6 := by
      have : p ^ 2 + p - 1 ≤ p ^ 3 := by
        have : 2 * p ^ 2 ≤ p ^ 3 := by
          rw [pow_succ p 2, mul_comm (p ^ 2)]
          exact Nat.mul_le_mul_right _ hp
        omega
      calc p ^ 3 * (p ^ 2 + p - 1) ≤ p ^ 3 * p ^ 3 := Nat.mul_le_mul_left _ this
        _ = p ^ 6 := by ring
    zify [h1, h2, h3, h4]
    ring
  have odd_aut (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) :
      Nat.card (MulAut (Heis p)) = Nat.card {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} := by
    rw [aut_pairs]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun t =>
      ⟨fun h => h.1, fun h => ⟨h, Shared.heisPow odd _, Shared.heisPow odd _⟩⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    have hp : p.Prime := Fact.out
    obtain ⟨gen, hf, cz, count⟩ := main p
    have card : Nat.card (Heis p) = p ^ 3 := Heis.card_heis p
    have : Finite (Heis p) := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero 3 hp.ne_zero))
    have nc := count.trans (poly p hp.two_le)
    refine ⟨gen, hf, cz, nc, ?_, ?_⟩
    · have total : Nat.card {t : Heis p × Heis p // Commute t.1 t.2} +
          Nat.card {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} = p ^ 6 := by
        classical
        rw [← Nat.card_sum]
        have : {t : Heis p × Heis p // Commute t.1 t.2} ⊕
            {t : Heis p × Heis p // t.1 * t.2 ≠ t.2 * t.1} ≃ Heis p × Heis p :=
          Equiv.sumCompl (fun t : Heis p × Heis p => t.1 * t.2 = t.2 * t.1)
        rw [Nat.card_congr this, Nat.card_prod, card, ← pow_add]
      rw [card_comm_eq_card_conjClasses_mul_card, card, nc] at total
      have le : p ^ 3 * (p ^ 2 + p - 1) ≤ p ^ 6 := by
        have : p ^ 2 + p - 1 ≤ p ^ 3 := by
          have h2 : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
          have : 2 * p ^ 2 ≤ p ^ 3 := by
            rw [pow_succ p 2, mul_comm (p ^ 2)]
            exact Nat.mul_le_mul_right _ hp.two_le
          omega
        calc p ^ 3 * (p ^ 2 + p - 1) ≤ p ^ 3 * p ^ 3 := Nat.mul_le_mul_left _ this
          _ = p ^ 6 := by ring
      refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) ?_
      rw [mul_comm (p ^ 2 + p - 1)]
      omega
    · rw [← count]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun t => gen t.1 t.2)
  · intro p _ odd
    exact ⟨odd_aut p odd, (odd_aut p odd).trans (main p).2.2.2⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let e : Heis 2 ≃ ZMod 2 × ZMod 2 × ZMod 2 :=
      ⟨fun u => (u.a, u.b, u.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    let : Fintype (Heis 2) := Fintype.ofEquiv _ e.symm
    let : DecidableEq (Heis 2) := e.decidableEq
    have a8 : Nat.card (MulAut (Heis 2)) = 8 := by
      rw [aut_pairs, Nat.card_eq_fintype_card]
      decide
    have o2 (u : Heis 2) : orderOf u = 2 ↔ u ^ 2 = 1 ∧ u ≠ 1 := by
      constructor
      · intro h
        refine ⟨by
          have h' := pow_orderOf_eq_one u
          rwa [h] at h', fun e => ?_⟩
        rw [e, orderOf_one] at h
        omega
      · intro h; exact orderOf_eq_prime h.1 h.2
    have o4 (u : Heis 2) : orderOf u = 4 ↔ u ^ 2 ≠ 1 ∧ u ^ 4 = 1 := by
      constructor
      · intro h
        refine ⟨fun e => ?_, by
          have h' := pow_orderOf_eq_one u
          rwa [h] at h'⟩
        have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one e)
        omega
      · intro h
        exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h.1) h.2
    refine ⟨a8, (main 2).2.2.2, ?_, by rw [a8]; decide, heisenberg_semidirect.2.1⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun t : Heis 2 × Heis 2 =>
      and_congr (o2 t.1) (and_congr (o2 t.2) (o4 (t.1 * t.2)))), Nat.card_eq_fintype_card]
    decide

end Arche.Lessons.Sol.L6.B01
