import Mathlib
import Arche.Lessons.CertFour.PermCycles.TwiceOdd

/-!
Certificates for the worked solutions of the exercises on Cayley's theorem.
The regular representation `λ(g)` is `Equiv.mulLeft g`.
-/

namespace Arche.Lessons.Sol.L3.B31

open Equiv Equiv.Perm
open Arche.Lessons.CertFour.PermCycles

section General

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem lam_eq (g : G) : Regular.lam G g = Equiv.mulLeft g := rfl

/-- Sign of a translation in terms of the order. -/
theorem sign_formula (g : G) :
    sign (Equiv.mulLeft g) = -1 ↔ Even (orderOf g) ∧ Odd (Nat.card G / orderOf g) := by
  constructor
  · intro h
    by_cases h1 : orderOf g = 1
    · rw [orderOf_eq_one_iff] at h1
      subst h1
      have : Equiv.mulLeft (1 : G) = 1 := by ext; simp
      rw [this, map_one] at h
      exact absurd h (by decide)
    obtain ⟨L, p, _, len, hL⟩ := TwiceOdd.cycles_of_translation g h1
    have each : ∀ s ∈ L.map sign, s = -(-1 : ℤˣ) ^ orderOf g := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      rw [(hL c hc).1.sign, (hL c hc).2]
    have key : sign (Equiv.mulLeft g) = (-(-1 : ℤˣ) ^ orderOf g) ^ (Nat.card G / orderOf g) := by
      rw [← lam_eq, ← p, map_list_prod, List.eq_replicate_of_mem each, List.prod_replicate,
        List.length_map, len]
    rw [key] at h
    rcases Nat.even_or_odd (orderOf g) with he | ho
    · refine ⟨he, ?_⟩
      rcases Nat.even_or_odd (Nat.card G / orderOf g) with hq | hq
      · rw [hq.neg_pow, he.neg_one_pow, one_pow] at h
        exact absurd h (by decide)
      · exact hq
    · rw [ho.neg_one_pow, neg_neg, one_pow] at h
      exact absurd h (by decide)
  · rintro ⟨he, ho⟩
    exact TwiceOdd.sign_translation g he ho

/-- In a group of order twice an odd number, `λ(g)` is even iff `g` has odd order. -/
theorem sign_twice_odd (m : ℕ) (hm : Odd m) (hG : Nat.card G = 2 * m) (g : G) :
    sign (Equiv.mulLeft g) = 1 ↔ Odd (orderOf g) := by
  have key : sign (Equiv.mulLeft g) = -1 ↔ Even (orderOf g) := by
    rw [sign_formula]
    refine ⟨fun h => h.1, fun he => ⟨he, ?_⟩⟩
    obtain ⟨t, ht⟩ := he
    have hd : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
    have h2 : orderOf g * (Nat.card G / orderOf g) = 2 * m := by
      rw [Nat.mul_div_cancel' hd, hG]
    rcases Nat.even_or_odd (Nat.card G / orderOf g) with hq | hq
    · exfalso
      obtain ⟨u, hu⟩ := hq
      rw [hu, ht] at h2
      have : m = 2 * (t * u) := by
        have h3 : (t + t) * (u + u) = 2 * (2 * (t * u)) := by ring
        omega
      exact (Nat.not_even_iff_odd.mpr hm) (this ▸ even_two_mul _)
    · exact hq
  rw [← Nat.not_even_iff_odd, ← key]
  rcases Int.units_eq_one_or (sign (Equiv.mulLeft g)) with h | h <;> rw [h] <;> decide

/-- A labelling turning `σ` into left multiplication by `g`. -/
theorem of_label {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ G) (σ : Perm α) (g : G)
    (h : ∀ j, e (σ j) = g * e j) :
    Equiv.mulLeft g = e.permCongr σ ∧ sign (Equiv.mulLeft g) = sign σ := by
  have h1 : Equiv.mulLeft g = e.permCongr σ := by
    ext x
    simp [Equiv.permCongr_apply, h]
  exact ⟨h1, by rw [h1, sign_permCongr]⟩

end General

/-! ### Exercise 1 -/

/-- x.grp.permutations.cayley.01.solution -/
theorem cayley01 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a : G)
    (ha : orderOf a = 6) (hG : Nat.card G = 6) :
    ∃ e : Fin 6 ≃ G, (∀ j : Fin 6, e j = a ^ (j : ℕ)) ∧
      (Equiv.mulLeft (1 : G) = 1 ∧
       Equiv.mulLeft a = e.permCongr c[0, 1, 2, 3, 4, 5] ∧
       Equiv.mulLeft (a ^ 2) = e.permCongr (c[0, 2, 4] * c[1, 3, 5]) ∧
       Equiv.mulLeft (a ^ 3) = e.permCongr (c[0, 3] * c[1, 4] * c[2, 5]) ∧
       Equiv.mulLeft (a ^ 4) = e.permCongr (c[0, 4, 2] * c[1, 5, 3]) ∧
       Equiv.mulLeft (a ^ 5) = e.permCongr c[0, 5, 4, 3, 2, 1]) ∧
      (sign (Equiv.mulLeft (1 : G)) = 1 ∧ sign (Equiv.mulLeft a) = -1 ∧
       sign (Equiv.mulLeft (a ^ 2)) = 1 ∧ sign (Equiv.mulLeft (a ^ 3)) = -1 ∧
       sign (Equiv.mulLeft (a ^ 4)) = 1 ∧ sign (Equiv.mulLeft (a ^ 5)) = -1) ∧
      {g : G | sign (Equiv.mulLeft g) = 1} = {1, a ^ 2, a ^ 4} ∧
      (∀ k : Fin 6, k ≠ 0 →
        (Equiv.mulLeft (a ^ (k : ℕ))).cycleType =
          Multiset.replicate (6 / orderOf (a ^ (k : ℕ))) (orderOf (a ^ (k : ℕ)))) := by
  have inj : Function.Injective (fun j : Fin 6 => a ^ (j : ℕ)) := by
    intro i j h
    exact Fin.ext (pow_injOn_Iio_orderOf (by simp [ha]) (by simp [ha]) h)
  have bij : Function.Bijective (fun j : Fin 6 => a ^ (j : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hG]⟩
  let e := Equiv.ofBijective _ bij
  have he : ∀ j, e j = a ^ (j : ℕ) := fun _ => rfl
  have tr : ∀ k : Fin 6, Equiv.mulLeft (a ^ (k : ℕ)) = e.permCongr (Equiv.addRight k) ∧
      sign (Equiv.mulLeft (a ^ (k : ℕ))) = sign (Equiv.addRight k) := by
    intro k
    apply of_label
    intro j
    have red := pow_mod_orderOf a ((j : ℕ) + (k : ℕ))
    rw [ha] at red
    rw [he, he, ← pow_add, Equiv.coe_addRight, Fin.val_add, red, add_comm]
  have f1 : (Equiv.addRight (1 : Fin 6)) = c[0, 1, 2, 3, 4, 5] := by decide
  have f2 : (Equiv.addRight (2 : Fin 6)) = c[0, 2, 4] * c[1, 3, 5] := by decide
  have f3 : (Equiv.addRight (3 : Fin 6)) = c[0, 3] * c[1, 4] * c[2, 5] := by decide
  have f4 : (Equiv.addRight (4 : Fin 6)) = c[0, 4, 2] * c[1, 5, 3] := by decide
  have f5 : (Equiv.addRight (5 : Fin 6)) = c[0, 5, 4, 3, 2, 1] := by decide
  have t1 := tr 1
  have t2 := tr 2
  have t3 := tr 3
  have t4 := tr 4
  have t5 := tr 5
  rw [f1] at t1
  rw [f2] at t2
  rw [f3] at t3
  rw [f4] at t4
  rw [f5] at t5
  replace t1 : Equiv.mulLeft a = e.permCongr c[0, 1, 2, 3, 4, 5] ∧
      sign (Equiv.mulLeft a) = sign (c[0, 1, 2, 3, 4, 5] : Perm (Fin 6)) := by
    simpa using t1
  have one : Equiv.mulLeft (1 : G) = 1 := by ext; simp
  have s0 : sign (Equiv.mulLeft (1 : G)) = 1 := by rw [one, map_one]
  have s1 : sign (Equiv.mulLeft a) = -1 := by rw [t1.2]; decide
  have s2 : sign (Equiv.mulLeft (a ^ 2)) = 1 := by
    rw [show a ^ 2 = a ^ ((2 : Fin 6) : ℕ) from rfl, t2.2]; decide
  have s3 : sign (Equiv.mulLeft (a ^ 3)) = -1 := by
    rw [show a ^ 3 = a ^ ((3 : Fin 6) : ℕ) from rfl, t3.2]; decide
  have s4 : sign (Equiv.mulLeft (a ^ 4)) = 1 := by
    rw [show a ^ 4 = a ^ ((4 : Fin 6) : ℕ) from rfl, t4.2]; decide
  have s5 : sign (Equiv.mulLeft (a ^ 5)) = -1 := by
    rw [show a ^ 5 = a ^ ((5 : Fin 6) : ℕ) from rfl, t5.2]; decide
  refine ⟨e, he, ⟨one, t1.1, t2.1, t3.1, t4.1, t5.1⟩, ⟨s0, s1, s2, s3, s4, s5⟩, ?_, ?_⟩
  · ext g
    obtain ⟨j, rfl⟩ := e.surjective g
    rw [he]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have p0 : a ^ (j : ℕ) = 1 ↔ j = 0 := by
      rw [show (1 : G) = a ^ ((0 : Fin 6) : ℕ) from by simp]; exact inj.eq_iff
    have p2 : a ^ (j : ℕ) = a ^ 2 ↔ j = 2 := inj.eq_iff (b := 2)
    have p4 : a ^ (j : ℕ) = a ^ 4 ↔ j = 4 := inj.eq_iff (b := 4)
    rw [p0, p2, p4]
    fin_cases j <;> simp [s1, s2, s3, s4, s5]
  · intro k hk
    have o : orderOf (a ^ (k : ℕ)) = 6 / Nat.gcd 6 k := by rw [orderOf_pow, ha]
    rw [o, (tr k).1]
    have ct : (e.permCongr (Equiv.addRight k)).cycleType = (Equiv.addRight k).cycleType := by
      rw [show e.permCongr (Equiv.addRight k)
        = (Equiv.addRight k).extendDomain (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : G => True)
            (fun _ => trivial)).symm) from ?_, cycleType_extendDomain]
      ext x
      rw [extendDomain_apply_subtype _ _ (show (fun _ : G => True) x from trivial)]
      simp [Equiv.permCongr_apply]
    rw [ct]
    clear ct o
    revert hk
    revert k
    decide

/-! ### Exercise 2 -/

open DihedralGroup in
/-- The labels `e, r, r², r³, s, rs, r²s, r³s`. -/
def d4 : Fin 8 ≃ DihedralGroup 4 where
  toFun := ![r 0, r 1, r 2, r 3, sr 0, sr 3, sr 2, sr 1]
  invFun x := match x with
    | r i => ![0, 1, 2, 3] i
    | sr i => ![4, 7, 6, 5] i
  left_inv := by decide
  right_inv := by decide

open DihedralGroup in
/-- x.grp.permutations.cayley.02.solution -/
theorem cayley02 :
    ((∀ k : Fin 4, d4 ⟨k, by omega⟩ = (r 1 : DihedralGroup 4) ^ (k : ℕ)) ∧
     (∀ k : Fin 4, d4 ⟨k + 4, by omega⟩ = (r 1 : DihedralGroup 4) ^ (k : ℕ) * sr 0)) ∧
    Equiv.mulLeft (r 1 : DihedralGroup 4) = d4.permCongr (c[0, 1, 2, 3] * c[4, 5, 6, 7]) ∧
    Equiv.mulLeft (sr 0 : DihedralGroup 4) = d4.permCongr (c[0, 4] * c[1, 7] * c[2, 6] * c[3, 5]) ∧
    sign (Equiv.mulLeft (r 1 : DihedralGroup 4)) = 1 ∧
    sign (Equiv.mulLeft (sr 0 : DihedralGroup 4)) = 1 ∧
    (∀ k : ℤ, sr 0 * (r 1 : DihedralGroup 4) ^ k = (r 1) ^ (-k) * sr 0) ∧
    (∀ g : DihedralGroup 4, sign (Equiv.mulLeft g) = 1) ∧
    (∀ g : DihedralGroup 4, orderOf g ∣ 4 ∧ Even (8 / orderOf g)) := by
  have hr := of_label d4 (c[0, 1, 2, 3] * c[4, 5, 6, 7]) (r 1 : DihedralGroup 4) (by decide)
  have hs := of_label d4 (c[0, 4] * c[1, 7] * c[2, 6] * c[3, 5]) (sr 0 : DihedralGroup 4) (by decide)
  refine ⟨⟨by decide, by decide⟩, hr.1, hs.1, ?_, ?_, ?_, by decide, ?_⟩
  · rw [hr.2]; decide
  · rw [hs.2]; decide
  · intro k
    simp [sr_mul_r, r_mul_sr]
  · intro g
    have h4 : ∀ g : DihedralGroup 4, g ^ 4 = 1 := by decide
    have hd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one (h4 g)
    refine ⟨hd, ?_⟩
    have hmem : orderOf g ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
    rw [show Nat.divisors 4 = {1, 2, 4} by decide] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> decide

/-! ### Exercise 3 -/

theorem odd_order_even {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (h : Odd (Nat.card G)) (g : G) : sign (Equiv.mulLeft g) = 1 := by
  rcases Int.units_eq_one_or (sign (Equiv.mulLeft g)) with h1 | h1
  · exact h1
  · obtain ⟨he, _⟩ := (sign_formula g).mp h1
    exact absurd (h.of_dvd_nat (orderOf_dvd_natCard g)) (Nat.not_odd_iff_even.mpr he)

/-- x.grp.permutations.cayley.03.solution -/
theorem cayley03 :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Odd (Nat.card G) →
      ∀ g : G, sign (Equiv.mulLeft g) = 1) ∧
    (¬ ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Nat.card G = 8 →
      ∀ g : G, sign (Equiv.mulLeft g) = 1) ∧
    (Nat.card (Multiplicative (ZMod 8)) = 8 ∧
      (Equiv.mulLeft (Multiplicative.ofAdd (1 : ZMod 8))).IsCycle ∧
      (Equiv.mulLeft (Multiplicative.ofAdd (1 : ZMod 8))).supportFinset.card = 8 ∧
      sign (Equiv.mulLeft (Multiplicative.ofAdd (1 : ZMod 8))) = -1) ∧
    (∀ g : DihedralGroup 4, sign (Equiv.mulLeft g) = 1) ∧
    (∀ g : QuaternionGroup 2, sign (Equiv.mulLeft g) = 1) := by
  have card8 : Nat.card (Multiplicative (ZMod 8)) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have odd : sign (Equiv.mulLeft (Multiplicative.ofAdd (1 : ZMod 8))) = -1 := by decide
  have cyc : (Equiv.mulLeft (Multiplicative.ofAdd (1 : ZMod 8))).cycleType = {8} := by decide
  refine ⟨fun G _ _ _ h g => odd_order_even h g, ?_, ⟨card8, ?_, ?_, odd⟩, by decide, by decide⟩
  · intro h
    have := h (Multiplicative (ZMod 8)) card8 (Multiplicative.ofAdd (1 : ZMod 8))
    rw [odd] at this
    exact absurd this (by decide)
  · exact card_cycleType_eq_one.mp (by rw [cyc]; rfl)
  · rw [← sum_cycleType, cyc]; rfl

/-! ### Exercise 4 -/

section Four

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem criterion (a m : ℕ) (hm : Odd m) (hG : Nat.card G = 2 ^ a * m) :
    (∃ g : G, sign (Equiv.mulLeft g) = -1) ↔ 1 ≤ a ∧ ∃ h : G, orderOf h = 2 ^ a := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨he, ho⟩ := (sign_formula g).mp hg
    have hd : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
    have hn : orderOf g * (Nat.card G / orderOf g) = 2 ^ a * m := by
      rw [Nat.mul_div_cancel' hd, hG]
    have h2a : 2 ^ a ∣ orderOf g := by
      have : 2 ^ a ∣ orderOf g * (Nat.card G / orderOf g) := hn ▸ dvd_mul_right _ _
      exact (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr ho)).dvd_of_dvd_mul_right this
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · exfalso
        have : orderOf g ∣ m := by
          have := hd; rw [hG, h0, pow_zero, one_mul] at this; exact this
        exact (Nat.not_odd_iff_even.mpr he) (hm.of_dvd_nat this)
      · exact h0
    obtain ⟨t, ht⟩ := h2a
    have htpos : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact (orderOf_pos g).ne' ht
    refine ⟨ha, g ^ t, ?_⟩
    rw [orderOf_pow_of_dvd htpos (ht ▸ dvd_mul_left _ _), ht,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero htpos)]
  · rintro ⟨ha, h, hh⟩
    refine ⟨h, (sign_formula h).mpr ⟨?_, ?_⟩⟩
    · rw [hh]; exact Nat.even_pow.mpr ⟨even_two, by omega⟩
    · rwa [hh, hG, Nat.mul_div_cancel_left _ (by positivity)]

omit [Fintype G] [DecidableEq G] in
theorem cyclic_form (a : ℕ) :
    (∃ h : G, orderOf h = 2 ^ a) ↔ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = 2 ^ a := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨Subgroup.zpowers h, inferInstance, by rw [Nat.card_zpowers, hh]⟩
  · rintro ⟨H, hc, hcard⟩
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    exact ⟨x, by rw [Subgroup.orderOf_coe, hx, hcard]⟩

theorem all_even (a m k : ℕ) (hm : Odd m) (hG : Nat.card G = 2 ^ a * m)
    (hk : ∀ g : G, g ^ k = 1) (hdk : ¬ 2 ^ a ∣ k) :
    ∀ g : G, sign (Equiv.mulLeft g) = 1 := by
  intro g
  rcases Int.units_eq_one_or (sign (Equiv.mulLeft g)) with h | h
  · exact h
  · obtain ⟨_, x, hx⟩ := (criterion a m hm hG).mp ⟨g, h⟩
    exact absurd (hx ▸ orderOf_dvd_of_pow_eq_one (hk x)) hdk

theorem some_odd (a m : ℕ) (ha : 1 ≤ a) (hm : Odd m) (hG : Nat.card G = 2 ^ a * m)
    (x : G) (h1 : x ^ 2 ^ a = 1) (h2 : x ^ 2 ^ (a - 1) ≠ 1) :
    (∃ g : G, sign (Equiv.mulLeft g) = -1) ∧ ∃ g : G, orderOf g = 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have o : orderOf x = 2 ^ (b + 1) := orderOf_eq_prime_pow (by simpa using h2) h1
  exact ⟨(criterion (b + 1) m hm hG).mpr ⟨ha, x, o⟩, x, o⟩

end Four

set_option maxRecDepth 20000 in
/-- x.grp.permutations.cayley.04.solution -/
theorem cayley04 :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (a m : ℕ), Odd m → Nat.card G = 2 ^ a * m →
      ((∃ g : G, sign (Equiv.mulLeft g) = -1) ↔ 1 ≤ a ∧ ∃ h : G, orderOf h = 2 ^ a) ∧
      ((∃ g : G, sign (Equiv.mulLeft g) = -1) ↔
        1 ≤ a ∧ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = 2 ^ a) ∧
      (1 ≤ a → (∃ h : G, orderOf h = 2 ^ a) → ∃ K : Subgroup G,
        (K : Set G) = {g | sign (Equiv.mulLeft g) = 1} ∧ K.Normal ∧ K.index = 2)) ∧
    ((∃ g : Multiplicative (ZMod 2), sign (Equiv.mulLeft g) = -1) ∧
     (∃ g : Multiplicative (ZMod 4), sign (Equiv.mulLeft g) = -1) ∧
     (∃ g : Perm (Fin 3), sign (Equiv.mulLeft g) = -1) ∧
     (∃ g : Multiplicative (ZMod 8), sign (Equiv.mulLeft g) = -1)) ∧
    ((∀ g : Multiplicative (ZMod 2 × ZMod 2), sign (Equiv.mulLeft g) = 1) ∧
     (∀ g : DihedralGroup 4, sign (Equiv.mulLeft g) = 1) ∧
     (∀ g : QuaternionGroup 2, sign (Equiv.mulLeft g) = 1) ∧
     (∀ g : alternatingGroup (Fin 4), sign (Equiv.mulLeft g) = 1) ∧
     (∀ g : Perm (Fin 4), sign (Equiv.mulLeft g) = 1)) ∧
    ((∃ g : Multiplicative (ZMod 2), orderOf g = 2) ∧
     (∃ g : Multiplicative (ZMod 4), orderOf g = 4) ∧
     (∃ g : Perm (Fin 3), orderOf g = 2) ∧
     (∃ g : Multiplicative (ZMod 8), orderOf g = 8) ∧
     (∀ g : Multiplicative (ZMod 2 × ZMod 2), orderOf g ≠ 4) ∧
     (∀ g : DihedralGroup 4, orderOf g ≠ 8) ∧
     (∀ g : QuaternionGroup 2, orderOf g ≠ 8) ∧
     (∀ g : alternatingGroup (Fin 4), orderOf g ≠ 4) ∧
     (∀ g : Perm (Fin 4), orderOf g ≠ 8)) ∧
    (∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
    (∀ g : Perm (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4) ∧
    (∃ g : Perm (Fin 4), sign g = -1) := by
  have c2 := some_odd (G := Multiplicative (ZMod 2)) 1 1 le_rfl odd_one
    (by rw [Nat.card_eq_fintype_card]; rfl) (Multiplicative.ofAdd 1) (by decide) (by decide)
  have c4 := some_odd (G := Multiplicative (ZMod 4)) 2 1 (by norm_num) odd_one
    (by rw [Nat.card_eq_fintype_card]; rfl) (Multiplicative.ofAdd 1) (by decide) (by decide)
  have s3 := some_odd (G := Perm (Fin 3)) 1 3 le_rfl (by decide)
    (by rw [Nat.card_eq_fintype_card]; rfl) (swap 0 1) (by decide) (by decide)
  have c8 := some_odd (G := Multiplicative (ZMod 8)) 3 1 (by norm_num) odd_one
    (by rw [Nat.card_eq_fintype_card]; rfl) (Multiplicative.ofAdd 1) (by decide) (by decide)
  have no : ∀ {H : Type} [Group H] (k n : ℕ), (∀ g : H, g ^ k = 1) → ¬ n ∣ k →
      ∀ g : H, orderOf g ≠ n := by
    intro H _ k n hk hn g h
    exact hn (h ▸ orderOf_dvd_of_pow_eq_one (hk g))
  have v4k : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1 := by decide
  have d4k : ∀ g : DihedralGroup 4, g ^ 4 = 1 := by decide
  have q8k : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by decide
  have a4k : ∀ g : alternatingGroup (Fin 4), g ^ 6 = 1 := by decide
  have s4k : ∀ g : Perm (Fin 4), g ^ 12 = 1 := by decide
  have a4o : ∀ g : alternatingGroup (Fin 4), g ^ 1 = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
  have s4o : ∀ g : Perm (Fin 4), g ^ 1 = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 := by decide
  refine ⟨?_, ⟨c2.1, c4.1, s3.1, c8.1⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨c2.2, c4.2, s3.2, c8.2, no 2 4 v4k (by norm_num), no 4 8 d4k (by norm_num),
      no 4 8 q8k (by norm_num), no 6 4 a4k (by norm_num), no 12 8 s4k (by norm_num)⟩,
    ?_, ?_, ⟨swap 0 1, by decide⟩⟩
  · intro G _ _ _ a m hm hG
    refine ⟨criterion a m hm hG, (criterion a m hm hG).trans (and_congr_right' (cyclic_form a)), ?_⟩
    intro ha hh
    exact (TwiceOdd.signOfTheRegularRepresentation (G := G)).1 a m ha hm hG hh
  · exact all_even 2 1 2 odd_one (by rw [Nat.card_eq_fintype_card]; rfl) v4k (by norm_num)
  · exact all_even 3 1 4 odd_one (by rw [Nat.card_eq_fintype_card]; rfl) d4k (by norm_num)
  · exact all_even 3 1 4 odd_one (by rw [Nat.card_eq_fintype_card]; rfl) q8k (by norm_num)
  · exact all_even 2 3 6 (by decide) (by rw [Nat.card_eq_fintype_card]; rfl) a4k (by norm_num)
  · exact all_even 3 3 12 (by decide) (by rw [Nat.card_eq_fintype_card]; rfl) s4k (by norm_num)
  · intro g
    rcases a4o g with h | h | h
    · exact Or.inl (orderOf_eq_one_iff.mpr (by simpa using h))
    · have := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h); tauto
    · have := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h); tauto
  · intro g
    have key : ∃ k, 0 < k ∧ k ≤ 4 ∧ g ^ k = 1 := by
      rcases s4o g with h | h | h | h
      exacts [⟨1, by norm_num, by norm_num, h⟩, ⟨2, by norm_num, by norm_num, h⟩,
        ⟨3, by norm_num, by norm_num, h⟩, ⟨4, by norm_num, by norm_num, h⟩]
    obtain ⟨k, hk0, hk4, hk⟩ := key
    have le := (orderOf_le_of_pow_eq_one hk0 hk).trans hk4
    have pos := orderOf_pos g
    omega

/-! ### Exercise 5 -/

open DihedralGroup in
theorem dihedral_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    {g : DihedralGroup n | sign (Equiv.mulLeft g) = 1} = Set.range (r : ZMod n → DihedralGroup n) ∧
    Nat.card (Set.range (r : ZMod n → DihedralGroup n)) = n := by
  have hcard : Nat.card (DihedralGroup n) = 2 * n := nat_card
  constructor
  · ext g
    rw [Set.mem_ofPred_eq, sign_twice_odd n hn hcard]
    cases g with
    | r i =>
      refine iff_of_true (hn.of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)) ⟨i, rfl⟩
      rw [r_pow, ZMod.natCast_self, mul_zero, r_zero]
    | sr i =>
      refine iff_of_false (by rw [orderOf_sr]; decide) ?_
      rintro ⟨j, hj⟩
      cases hj
  · rw [Nat.card_range_of_injective (fun i j h => by cases h; rfl), Nat.card_zmod]

/-- x.grp.permutations.cayley.05.solution -/
theorem cayley05 :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (a : G), orderOf a = 6 → Nat.card G = 6 →
      {g : G | sign (Equiv.mulLeft g) = 1} = {1, a ^ 2, a ^ 4}) ∧
    ({g : Perm (Fin 3) | sign (Equiv.mulLeft g) = 1} = {1, c[0, 1, 2], c[0, 2, 1]} ∧
      {g : Perm (Fin 3) | sign (Equiv.mulLeft g) = 1} = (alternatingGroup (Fin 3) : Set _)) ∧
    ({g : DihedralGroup 5 | sign (Equiv.mulLeft g) = 1} = Set.range DihedralGroup.r ∧
      Nat.card (Set.range (DihedralGroup.r : ZMod 5 → DihedralGroup 5)) = 5) ∧
    ({g : DihedralGroup 7 | sign (Equiv.mulLeft g) = 1} = Set.range DihedralGroup.r ∧
      Nat.card (Set.range (DihedralGroup.r : ZMod 7 → DihedralGroup 7)) = 7) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ), Odd m → Nat.card G = 2 * m →
      ∃ K : Subgroup G, (K : Set G) = {g | sign (Equiv.mulLeft g) = 1} ∧ K.index = 2) := by
  have s3card : Nat.card (Perm (Fin 3)) = 2 * 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have s3 : ∀ g : Perm (Fin 3), sign (Equiv.mulLeft g) = 1 ↔ g ^ 3 = 1 := by
    intro g
    rw [sign_twice_odd 3 (by decide) s3card]
    constructor
    · intro h
      have : orderOf g ∣ 3 := by
        have h6 : orderOf g ∣ 3 * 2 := by
          have := orderOf_dvd_natCard g; rwa [s3card] at this
        exact (Nat.coprime_two_right.mpr h).dvd_of_dvd_mul_right h6
      exact orderOf_dvd_iff_pow_eq_one.mp this
    · intro h
      exact (show Odd 3 by decide).of_dvd_nat (orderOf_dvd_of_pow_eq_one h)
  refine ⟨?_, ⟨?_, ?_⟩, dihedral_odd 5 (by decide), dihedral_odd 7 (by decide), ?_⟩
  · intro G _ _ _ a ha hG
    obtain ⟨_, _, _, _, h, _⟩ := cayley01 a ha hG
    exact h
  · ext g
    rw [Set.mem_ofPred_eq, s3]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide
  · ext g
    rw [Set.mem_ofPred_eq, s3, SetLike.mem_coe, mem_alternatingGroup]
    revert g
    decide
  · intro G _ _ _ m hm hG
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 ⟨m, hG⟩
    obtain ⟨K, hK, _, hi⟩ := (TwiceOdd.signOfTheRegularRepresentation (G := G)).1 1 m le_rfl hm
      (by simpa using hG) ⟨t, by simpa using ht⟩
    exact ⟨K, hK, hi⟩

/-! ### Exercise 6 -/

/-- x.grp.permutations.cayley.06.solution -/
theorem cayley06.{u} :
    (∀ (G : Type u) [Group G] (m : ℕ), 1 < m → Odd m → Nat.card G = 2 * m → ¬ IsSimpleGroup G) ∧
    (∀ (G : Type u) [Group G] (k : ℕ), 1 ≤ k → Nat.card G = 4 * k + 2 → ¬ IsSimpleGroup G) ∧
    (Nat.card (Multiplicative (ZMod 2)) = 2 * 1 ∧ IsSimpleGroup (Multiplicative (ZMod 2))) := by
  have main : ∀ (G : Type u) [Group G] (m : ℕ), 1 < m → Odd m → Nat.card G = 2 * m →
      ¬ IsSimpleGroup G := by
    intro G _ m h1 hm hG simple
    classical
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype G := Fintype.ofFinite G
    obtain ⟨N, hN, hi⟩ := (TwiceOdd.signOfTheRegularRepresentation (G := G)).2.1 m hm hG
    rcases hN.eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.index_bot, hG] at hi; omega
    · rw [h, Subgroup.index_top] at hi; omega
  refine ⟨main, fun G _ k hk hG => main G (2 * k + 1) (by omega) ⟨k, rfl⟩ (by omega), ?_⟩
  have c : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨c, isSimpleGroup_of_prime_card c⟩

/-! ### Exercise 7 -/

/-- x.grp.permutations.cayley.07.solution -/
theorem cayley07 :
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) (a : G),
      Nat.card G = 4 * k + 2 → orderOf a = 2 →
      (∀ x : G, Equiv.mulLeft a x ≠ x) ∧
      (∃ L : List (Perm G), L.prod = Equiv.mulLeft a ∧ L.length = 2 * k + 1 ∧
        (∀ τ ∈ L, τ.IsSwap) ∧ L.Pairwise Equiv.Perm.Disjoint) ∧
      sign (Equiv.mulLeft a) = -1) ∧
    (∃ σ : Perm (Fin 6), σ ^ 2 = 1 ∧ σ.cycleType = {2} ∧ Multiset.card σ.cycleType ≠ 6 / 2) := by
  refine ⟨?_, swap 0 1, by decide, by decide, by decide⟩
  intro G _ _ _ k a hG ha
  refine ⟨?_, (TwiceOdd.signOfTheRegularRepresentation (G := G)).2.2 k a hG ha⟩
  intro x h
  have : a = 1 := by
    have h' : a * x = 1 * x := by rw [one_mul]; exact h
    exact mul_right_cancel h'
  rw [this, orderOf_one] at ha
  omega

/-! ### Exercise 8 -/

/-- x.grp.permutations.cayley.08.solution -/
theorem cayley08 :
    (∀ (G : Type) [Group G],
      (∀ g x : G, Equiv.mulRight g x = x * g) ∧
      (∀ g : G, (Equiv.mulRight g).symm = Equiv.mulRight g⁻¹) ∧
      (∀ g h x : G, Equiv.mulRight (g * h) x = x * g * h) ∧
      (∀ g h x : G, x * g * h = Equiv.mulRight h (Equiv.mulRight g x)) ∧
      (∀ g h x : G, Equiv.mulRight g (Equiv.mulRight h x) = x * h * g) ∧
      (∀ g h : G, Equiv.mulRight (g * h) = Equiv.mulRight h * Equiv.mulRight g) ∧
      (∀ g : G, Equiv.mulRight g 1 = g) ∧
      Function.Injective (fun g : G => Equiv.mulRight g) ∧
      (∀ g h : G, g * h ≠ h * g →
        Equiv.mulRight (g * h) ≠ Equiv.mulRight g * Equiv.mulRight h) ∧
      (∃ ρ : G →* Perm G, (∀ g, ρ g = Equiv.mulRight g⁻¹) ∧ Function.Injective ρ ∧
        Nonempty (G ≃* ρ.range))) ∧
    (swap (0 : Fin 3) 1 * swap 0 2 ≠ swap 0 2 * swap 0 1 ∧
      Equiv.mulRight (swap (0 : Fin 3) 1 * swap 0 2) ≠
        Equiv.mulRight (swap (0 : Fin 3) 1) * Equiv.mulRight (swap 0 2)) ∧
    ¬ ∀ (G : Type) [Group G] (g h : G),
      Equiv.mulRight (g * h) = Equiv.mulRight g * Equiv.mulRight h := by
  have inj : ∀ (G : Type) [Group G], Function.Injective (fun g : G => Equiv.mulRight g) := by
    intro G _ g h e
    have := congrArg (fun σ : Perm G => σ 1) e
    simpa using this
  have bad : ∀ (G : Type) [Group G] (g h : G), g * h ≠ h * g →
      Equiv.mulRight (g * h) ≠ Equiv.mulRight g * Equiv.mulRight h := by
    intro G _ g h ne e
    have := congrArg (fun σ : Perm G => σ 1) e
    simp at this
    exact ne this
  have nc : swap (0 : Fin 3) 1 * swap 0 2 ≠ swap 0 2 * swap 0 1 := by decide
  refine ⟨?_, ⟨nc, bad _ _ _ nc⟩, fun h => bad _ _ _ nc (h _ _ _)⟩
  intro G _
  refine ⟨fun _ _ => rfl, fun g => ?_, fun g h x => (mul_assoc x g h).symm, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun g h => ?_, fun g => one_mul g, inj G, bad G, ?_⟩
  · ext x; simp
  · ext x; simp [mul_assoc]
  · let ρ : G →* Perm G :=
      { toFun := fun g => Equiv.mulRight g⁻¹
        map_one' := by ext x; simp
        map_mul' := fun g h => by ext x; simp [mul_assoc] }
    have hρ : Function.Injective ρ := fun g h e => inv_injective (inj G e)
    exact ⟨ρ, fun _ => rfl, hρ, ⟨MonoidHom.ofInjective hρ⟩⟩

end Arche.Lessons.Sol.L3.B31
