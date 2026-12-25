import Mathlib
import Arche.Drills.Claims.AlternatingFour

/-! Certificates for the fixed drills of `grp.permutations.a4-no-subgroup-of-order-6`. -/

set_option autoImplicit false

open Arche.Drills.Claims.AlternatingFour (index_two_squares card_normal card_a4 no_six)

namespace Arche.Drills.Items.AlternatingFour

/-- `grp.permutations.a4-no-subgroup-of-order-6/all-squares`: a finite group in which every element
is a square has no subgroup with half as many elements. -/
theorem all_squares (G : Type*) [Group G] [Finite G] (sq : ∀ g : G, ∃ x : G, x ^ 2 = g) :
    ¬ ∃ H : Subgroup G, 2 * Nat.card H = Nat.card G := by
  rintro ⟨H, h⟩
  have pos : 0 < Nat.card H := Nat.card_pos
  have hi : H.index = 2 := by
    have := H.card_mul_index
    exact Nat.eq_of_mul_eq_mul_left pos (by rw [this, ← h, mul_comm])
  have top : H = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨x, rfl⟩ := sq g
    exact index_two_squares H hi x
  rw [top, Subgroup.index_top] at hi
  omega

/-- `grp.permutations.a4-no-subgroup-of-order-6/odd-order`: an element of order 9 is the square of
its fifth power and lies in every subgroup of index 2; so does every element of odd order. The
group may be infinite. -/
theorem odd_order {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) (g : G) :
    (orderOf g = 9 → g = g ^ 10 ∧ g ^ 10 = (g ^ 5) ^ 2 ∧ g ∈ H) ∧ (Odd (orderOf g) → g ∈ H) := by
  have odd : Odd (orderOf g) → g ∈ H := by
    rintro ⟨n, hn⟩
    have e : g = (g ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, show (n + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
        one_mul]
    rw [e]
    exact index_two_squares H hi _
  refine ⟨fun h => ⟨?_, by rw [← pow_mul], odd (h ▸ by decide)⟩, odd⟩
  rw [show 10 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]

/-! ### `A₅` -/

/-- The even permutations of five points. -/
abbrev A5 := alternatingGroup (Fin 5)

theorem card_a5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `(1 2 3 4 5)`. -/
def five : A5 := ⟨[0, 1, 2, 3, 4].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- `(1 2)(3 4)`. -/
def twoTwo : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- `(1 2 3)`. -/
def three : A5 := ⟨[0, 1, 2].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- One element of each conjugacy class of `A₅`. -/
def rep : Fin 5 → A5 := ![1, five, five ^ 2, twoTwo, three]

theorem rep_one : ∀ g : A5, ∃! i, IsConj (rep i) g := by
  have some : ∀ g : A5, ∃ i, IsConj (rep i) g := by
    simp only [isConj_iff]
    decide +kernel
  have apart : ∀ i j, IsConj (rep i) (rep j) → i = j := by
    simp only [isConj_iff]
    decide +kernel
  intro g
  obtain ⟨i, hi⟩ := some g
  exact ⟨i, hi, fun j hj => apart j i (hj.trans hi.symm)⟩

theorem rep_size : ∀ i, Nat.card {g : A5 // IsConj (rep i) g} = ![1, 12, 12, 15, 20] i := by
  intro i
  simp only [isConj_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert i
  decide +kernel

/-- The numbers that are 1 plus some of 12, 12, 15, 20. -/
def sums : Finset ℕ := (({12, 12, 15, 20} : Multiset ℕ).powerset.map fun s => 1 + s.sum).toFinset

theorem normal_size (N : Subgroup A5) (hN : N.Normal) : Nat.card N ∈ sums := by
  obtain ⟨S, hS, e⟩ := card_normal _ _ rep_one rep_size N hN
  have h0 : (0 : Fin 5) ∈ S := (hS 0).mpr N.one_mem
  rw [e]
  have : ∀ S : Finset (Fin 5), 0 ∈ S → ∑ i ∈ S, (![1, 12, 12, 15, 20] : Fin 5 → ℕ) i ∈ sums := by
    decide +kernel
  exact this S h0

theorem cycles_squares (g : A5)
    (h : (g : Equiv.Perm (Fin 5)).cycleType = {3} ∨ (g : Equiv.Perm (Fin 5)).cycleType = {5}) :
    ∃ x : A5, x ^ 2 = g := by
  have o : orderOf g = (g : Equiv.Perm (Fin 5)).cycleType.lcm := by
    rw [Equiv.Perm.lcm_cycleType, Subgroup.orderOf_coe]
  rcases h with h | h <;> rw [h, Multiset.lcm_singleton] at o
  · refine ⟨g ^ 2, ?_⟩
    rw [← pow_mul, show 2 * 2 = orderOf g + 1 by rw [o]; rfl, pow_succ, pow_orderOf_eq_one, one_mul]
  · refine ⟨g ^ 3, ?_⟩
    rw [← pow_mul, show 3 * 2 = orderOf g + 1 by rw [o]; rfl, pow_succ, pow_orderOf_eq_one, one_mul]

theorem count_cycles :
    Nat.card {g : A5 // (g : Equiv.Perm (Fin 5)).cycleType = {3} ∨
      (g : Equiv.Perm (Fin 5)).cycleType = {5}} = 44 := by
  have a := (AlternatingGroup.card_of_cycleType (Fin 5) {3}).trans (b := _) (c := 20)
    (by decide +kernel)
  have b := (AlternatingGroup.card_of_cycleType (Fin 5) {5}).trans (b := _) (c := 24)
    (by decide +kernel)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_or,
    Finset.card_union_of_disjoint, a, b]
  rw [Finset.disjoint_filter]
  intro g _ h3 h5
  rw [h3] at h5
  exact absurd h5 (by decide)

/-- `grp.permutations.a4-no-subgroup-of-order-6/a5-and-thirty`. The facts of the question: `A₅` has
60 elements, its classes have 1, 12, 12, 15 and 20, and the 44 cycles of length 3 and 5 are squares
in `A₅`. First argument: a subgroup of index 2 has at least 45 elements. Second: a subgroup of index
2 is normal, the size of a normal subgroup is one of the sums, and 30 is none of them. So there is no
subgroup with 30 elements. The third statement is false, as there is a subgroup with 12, and the
fourth is false too. -/
theorem a5_and_thirty :
    Nat.card A5 = 60 ∧
    ((∀ g : A5, ∃! i, IsConj (rep i) g) ∧
      ∀ i, Nat.card {g : A5 // IsConj (rep i) g} = ![1, 12, 12, 15, 20] i) ∧
    (Nat.card {g : A5 // (g : Equiv.Perm (Fin 5)).cycleType = {3} ∨
        (g : Equiv.Perm (Fin 5)).cycleType = {5}} = 44 ∧
      ∀ g : A5, (g : Equiv.Perm (Fin 5)).cycleType = {3} ∨
        (g : Equiv.Perm (Fin 5)).cycleType = {5} → ∃ x : A5, x ^ 2 = g) ∧
    (∀ H : Subgroup A5, Nat.card H = 30 → H.index = 2) ∧
    (∀ H : Subgroup A5, H.index = 2 → 45 ≤ Nat.card H) ∧
    (∀ H : Subgroup A5, H.index = 2 → H.Normal) ∧
    (∀ N : Subgroup A5, N.Normal → Nat.card N ∈ sums) ∧
    sums = {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} ∧ 30 ∉ sums ∧
    (¬ ∃ H : Subgroup A5, Nat.card H = 30) ∧
    (∃ H : Subgroup A5, Nat.card H = 12 ∧ Even (Nat.card H)) ∧
    30 ∣ 60 := by
  have two : ∀ H : Subgroup A5, Nat.card H = 30 → H.index = 2 := by
    intro H h
    have := H.card_mul_index
    rw [h, card_a5] at this; omega
  have many : ∀ H : Subgroup A5, H.index = 2 → 45 ≤ Nat.card H := by
    intro H hi
    let T := {g : A5 // (g : Equiv.Perm (Fin 5)).cycleType = {3} ∨
      (g : Equiv.Perm (Fin 5)).cycleType = {5}}
    let f : Option T → H := fun o => o.elim 1 fun g =>
      ⟨g.1, by obtain ⟨x, hx⟩ := cycles_squares g.1 g.2; exact hx ▸ index_two_squares H hi x⟩
    have ne : ∀ g : T, (g.1 : A5) ≠ 1 := by
      rintro ⟨g, hg⟩ rfl
      simp at hg
    have inj : Function.Injective f := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd (congrArg (fun x : H => (x : A5)) h).symm (ne b)
      · exact absurd (congrArg (fun x : H => (x : A5)) h) (ne a)
      · exact congrArg some (Subtype.ext (congrArg (fun x : H => (x : A5)) h))
    have le := Nat.card_le_card_of_injective f inj
    rw [Finite.card_option, count_cycles] at le
    exact le
  refine ⟨card_a5, ⟨rep_one, rep_size⟩, ⟨count_cycles, cycles_squares⟩, two, many,
    fun H hi => Subgroup.normal_of_index_eq_two hi, normal_size, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide⟩
  · rintro ⟨H, h⟩
    have := many H (two H h)
    omega
  · have c : Nat.card (MulAction.stabilizer A5 (4 : Fin 5)) = 12 := by
      change Nat.card {g : A5 // g • (4 : Fin 5) = 4} = 12
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
    exact ⟨_, c, c ▸ by decide⟩

/-! ### Which sizes are certain? -/

/-- `grp.permutations.a4-no-subgroup-of-order-6/twelve-elements`: every group with 12 elements has
subgroups with 2, 3 and 4 elements, and not every one has a subgroup with 6: `A₄` has none. -/
theorem twelve_elements :
    (∀ (G : Type*) [Group G], Nat.card G = 12 →
      (∃ H : Subgroup G, Nat.card H = 2) ∧ (∃ H : Subgroup G, Nat.card H = 3) ∧
      ∃ H : Subgroup G, Nat.card H = 4) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 12 → ∃ H : Subgroup G, Nat.card H = 6) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6) := by
  have no : ¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6 :=
    fun ⟨H, h⟩ => no_six H h
  refine ⟨fun G _ h => ?_, fun all => no (all _ card_a4), card_a4, no⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 1) (by rw [h]; decide),
    Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 1) (by rw [h]; decide),
    Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := 2) (by rw [h]; decide)⟩

/-- In a finite group that consists of the powers of `g`, each divisor `m` of the order is the order
of a subgroup. -/
theorem cyclic_converse {G : Type*} [Group G] [Finite G] (g : G) (gen : ∀ x : G, ∃ k : ℕ, x = g ^ k)
    (m : ℕ) (hm : m ∣ Nat.card G) :
    orderOf g = Nat.card G ∧ Nat.card (Subgroup.zpowers (g ^ (Nat.card G / m))) = m := by
  have top : Subgroup.zpowers g = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    obtain ⟨k, rfl⟩ := gen x
    exact Subgroup.npow_mem_zpowers g k
  have o : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, top, Subgroup.card_top]
  have pos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨n, hn⟩ := hm
  have mpos : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn; omega
  have npos : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hn; omega
  refine ⟨o, ?_⟩
  rw [Nat.card_zpowers, hn, Nat.mul_div_cancel_left _ mpos, orderOf_pow_of_dvd npos.ne'
    (by rw [o, hn]; exact dvd_mul_left _ _), o, hn, Nat.mul_div_cancel _ npos]

/-- `grp.permutations.a4-no-subgroup-of-order-6/one-generator`: the powers of `g²` are the six
elements named in the explanation, and they form a subgroup with 6 elements. In every finite group
that consists of the powers of one element, every divisor of the order is the order of a subgroup. -/
theorem one_generator :
    (∀ (G : Type*) [Group G] (g : G), Nat.card G = 12 → (∀ x : G, ∃ k : ℕ, x = g ^ k) →
      Nat.card (Subgroup.zpowers (g ^ 2)) = 6 ∧
      (Subgroup.zpowers (g ^ 2) : Set G) = {1, g ^ 2, g ^ 4, g ^ 6, g ^ 8, g ^ 10}) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G), (∀ x : G, ∃ k : ℕ, x = g ^ k) →
      ∀ m : ℕ, m ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = m) := by
  refine ⟨fun G _ g h gen => ?_, fun G _ _ g gen m hm => ⟨_, (cyclic_converse g gen m hm).2⟩⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have six : Nat.card (Subgroup.zpowers (g ^ 2)) = 6 := by
    have := (cyclic_converse g gen 6 (by rw [h]; decide)).2
    rwa [h] at this
  refine ⟨six, ?_⟩
  have o : orderOf (g ^ 2) = 6 := by rw [← Nat.card_zpowers, six]
  classical
  ext x
  rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers,
    (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, o]
  simp only [Finset.mem_image, Finset.mem_range, ← pow_mul, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩]


end Arche.Drills.Items.AlternatingFour
