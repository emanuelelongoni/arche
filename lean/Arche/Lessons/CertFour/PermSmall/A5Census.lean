import Mathlib
import Arche.Lessons.CertFour.PermSmall.Shared

/-! The census of `A₅`: elements by order, and the subgroups of orders `5`, `3` and `4`. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.A5Census

open Equiv Equiv.Perm Shared

/-! ### Part 1: the elements by cycle type and order -/

theorem types (g : A 5) : typeA g = 0 ∨ typeA g = {2, 2} ∨ typeA g = {3} ∨ typeA g = {5} := by
  have h := type_even g
  have := le_parts7 (typeA g) (h.1.1.trans (by omega)) h.1.2
  have key : ∀ m ∈ parts7.powerset, m.sum ≤ 5 → Even (m.sum + Multiset.card m) →
    m = 0 ∨ m = {2, 2} ∨ m = {3} ∨ m = {5} := by decide +kernel
  exact key _ this h.1.1 h.2

/-- The order is the least common multiple of the cycle lengths. -/
theorem order_lcm (g : A 5) : orderOf g = (typeA g).lcm := by
  rw [← Subgroup.orderOf_coe, ← lcm_cycleType]

theorem order_type (g : A 5) :
    (orderOf g = 1 ↔ typeA g = 0) ∧ (orderOf g = 2 ↔ typeA g = {2, 2}) ∧
    (orderOf g = 3 ↔ typeA g = {3}) ∧ (orderOf g = 5 ↔ typeA g = {5}) := by
  rw [order_lcm]
  rcases types g with h | h | h | h <;> rw [h] <;> decide +kernel

theorem orders (g : A 5) : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
  obtain ⟨h1, h2, h3, h5⟩ := order_type g
  rw [h1, h2, h3, h5]; exact types g

theorem count (m : Multiset ℕ) : {g : A 5 | typeA g = m}.ncard =
    if (m.sum ≤ 5 ∧ ∀ a ∈ m, 2 ≤ a) ∧ Even (m.sum + Multiset.card m) then
      Nat.factorial 5 / ((5 - m.sum).factorial *
        (m.prod * ∏ a ∈ m.toFinset, (m.count a).factorial)) else 0 := by
  have := AlternatingGroup.card_of_cycleType (Fin 5) m
  rw [Fintype.card_fin] at this
  rw [← this, ← Set.ncard_coe_finset]
  congr 1
  ext g
  simp

theorem count1 : {g : A 5 | orderOf g = 1}.ncard = 1 := by
  simp only [fun g => (order_type g).1]; rw [count]; decide +kernel
theorem count2 : {g : A 5 | orderOf g = 2}.ncard = 15 := by
  simp only [fun g => (order_type g).2.1]; rw [count]; decide +kernel
theorem count3 : {g : A 5 | orderOf g = 3}.ncard = 20 := by
  simp only [fun g => (order_type g).2.2.1]; rw [count]; decide +kernel
theorem count5 : {g : A 5 | orderOf g = 5}.ncard = 24 := by
  simp only [fun g => (order_type g).2.2.2]; rw [count]; decide +kernel

/-! ### Parts 2 and 3: sharing out the elements of prime order -/

section Prime
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem zpowers_of_mem {P : Subgroup G} (hP : Nat.card P = p) {x : G}
    (hx : x ∈ P) (h : orderOf x = p) : P = Subgroup.zpowers x := by
  symm
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx) ?_
  rw [hP, Nat.card_zpowers, h]

omit [Finite G] in
theorem order_of_ne_one (hp : p.Prime) {P : Subgroup G} (hP : Nat.card P = p) {x : G}
    (hx : x ∈ P) (h : x ≠ 1) : orderOf x = p := by
  have d : orderOf x ∣ p := hP ▸ P.orderOf_dvd_natCard hx
  exact ((Nat.dvd_prime hp).mp d).resolve_left fun q => h (orderOf_eq_one_iff.mp q)

/-- An element of order `p` lies in exactly one subgroup of order `p`. -/
theorem unique_prime (_hp : p.Prime) {x : G} (h : orderOf x = p) :
    ∃! P : Subgroup G, Nat.card P = p ∧ x ∈ P :=
  ⟨Subgroup.zpowers x, ⟨by rw [Nat.card_zpowers, h], Subgroup.mem_zpowers x⟩,
    fun _ hP => zpowers_of_mem hP.1 hP.2 h⟩

omit [Finite G] in
/-- A subgroup of order `p` has `p - 1` elements of order `p`. -/
theorem in_each (hp : p.Prime) {P : Subgroup G} (hP : Nat.card P = p) :
    {x : G | x ∈ P ∧ orderOf x = p}.ncard = p - 1 := by
  have : {x : G | x ∈ P ∧ orderOf x = p} = (P : Set G) \ {1} := by
    ext x
    refine ⟨fun h => ⟨h.1, fun e => ?_⟩, fun h => ⟨h.1, order_of_ne_one hp hP h.1 h.2⟩⟩
    have := h.2
    rw [show x = 1 from e, orderOf_one] at this
    exact hp.one_lt.ne this
  rw [this, Set.ncard_sdiff_singleton_of_mem P.one_mem]
  exact congrArg (· - 1) hP

/-- The elements of order `p` are shared out among the subgroups of order `p`, `p - 1` to each. -/
theorem share_out (hp : p.Prime) :
    {x : G | orderOf x = p}.ncard = {P : Subgroup G | Nat.card P = p}.ncard * (p - 1) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Subgroup G)
  have e1 : {x : G | orderOf x = p}.ncard = (Finset.univ.filter fun x : G => orderOf x = p).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  have e2 : {P : Subgroup G | Nat.card P = p}.ncard =
      (Finset.univ.filter fun P : Subgroup G => Nat.card P = p).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [e1, e2, Finset.card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
    (t := Finset.univ.filter fun P : Subgroup G => Nat.card P = p), Finset.sum_const_nat]
  · intro P hP
    have hP : Nat.card P = p := by simpa using hP
    rw [← in_each hp hP, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h.2 ▸ Subgroup.mem_zpowers x, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    exact (zpowers_of_mem hP h.1 h.2).symm
  · intro x hx
    have hx : orderOf x = p := by simpa using hx
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [Nat.card_zpowers, hx]

end Prime

theorem number5 : {P : Subgroup (A 5) | Nat.card P = 5}.ncard = 6 := by
  have := share_out (G := A 5) Nat.prime_five
  rw [count5] at this; omega

theorem number3 : {P : Subgroup (A 5) | Nat.card P = 3}.ncard = 10 := by
  have := share_out (G := A 5) Nat.prime_three
  rw [count3] at this; omega

/-- For different `a`, `b`, `c` this is the `3`-cycle `(a b c)`: `a ↦ b ↦ c ↦ a`. -/
def cyc (a b c : Fin 5) : Perm (Fin 5) := swap a b * swap b c

theorem cyc_mem {a b c : Fin 5} (ab : a ≠ b) (bc : b ≠ c) : cyc a b c ∈ A 5 := by
  rw [mem_alternatingGroup, cyc, map_mul, sign_swap ab, sign_swap bc]; rfl

/-- The points moved by some element of `P`. -/
def moved (P : Subgroup (A 5)) : Set (Fin 5) := {i | ∃ g ∈ P, g.1 i ≠ i}

theorem cyc_facts : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
    (cyc a b c).cycleType = {3} ∧ cyc a b c ^ 2 = cyc a c b ∧
    ∀ i, cyc a b c i ≠ i ↔ i = a ∨ i = b ∨ i = c := by decide +kernel

theorem exists_cyc : ∀ g : A 5, g ^ 3 = 1 → g ≠ 1 →
    ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g.1 = cyc a b c := by decide +kernel

/-- `(a b c)` and `(a c b)` are the only `3`-cycles that move exactly the points `a, b, c`. -/
theorem same_points : ∀ g : A 5, g ^ 3 = 1 → g ≠ 1 → ∀ k : A 5, k ^ 3 = 1 → k ≠ 1 →
    (∀ i, g.1 i ≠ i ↔ k.1 i ≠ i) → k = g ∨ k = g ^ 2 := by decide +kernel

/-- The elements of the subgroup generated by an element of order `3`. -/
theorem mem_three {G : Type*} [Group G] [DecidableEq G] {g : G} (h : orderOf g = 3) (x : G) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 := by
  have fin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
  rw [fin.mem_zpowers_iff_mem_range_orderOf, h]
  simp [Finset.range_add_one, eq_comm, or_comm, or_assoc, or_left_comm]

theorem moved_three {P : Subgroup (A 5)} (hP : Nat.card P = 3) : ∃ g : A 5, orderOf g = 3 ∧
    P = Subgroup.zpowers g ∧ ∀ i, i ∈ moved P ↔ g.1 i ≠ i := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨g, hg⟩, ne⟩ := exists_ne (1 : P)
  have o := order_of_ne_one Nat.prime_three hP hg fun e => ne (Subtype.ext e)
  have eq := zpowers_of_mem hP hg o
  refine ⟨g, o, eq, fun i => ⟨?_, fun h => ⟨g, hg, h⟩⟩⟩
  rintro ⟨k, hk, hi⟩ fix
  rw [eq, mem_three o] at hk
  rcases hk with rfl | rfl | rfl
  · exact hi rfl
  · exact hi fix
  · refine hi ?_
    change g.1 (g.1 i) = i
    rw [fix, fix]

/-- The subgroups of order `3` correspond to the sets of three points. -/
theorem three_sets : Set.BijOn moved {P : Subgroup (A 5) | Nat.card P = 3}
    {s : Set (Fin 5) | s.ncard = 3} := by
  have form {P : Subgroup (A 5)} {g : A 5} (o : orderOf g = 3)
      (h : ∀ i, i ∈ moved P ↔ g.1 i ≠ i) : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      moved P = {a, b, c} := by
    obtain ⟨a, b, c, ab, ac, bc, e⟩ := exists_cyc g (o ▸ pow_orderOf_eq_one g)
      (fun e => by rw [e, orderOf_one] at o; omega)
    refine ⟨a, b, c, ab, ac, bc, Set.ext fun i => ?_⟩
    rw [h, e, (cyc_facts a b c ab ac bc).2.2 i]; rfl
  refine ⟨fun P hP => ?_, fun P hP Q hQ e => ?_, fun s hs => ?_⟩
  · obtain ⟨g, o, -, h⟩ := moved_three hP
    obtain ⟨a, b, c, ab, ac, bc, e⟩ := form o h
    exact Set.ncard_eq_three.mpr ⟨a, b, c, ab, ac, bc, e⟩
  · obtain ⟨g, o, rfl, h⟩ := moved_three hP
    obtain ⟨k, o', rfl, h'⟩ := moved_three hQ
    have ne {x : A 5} (o : orderOf x = 3) : x ≠ 1 := fun e => by
      rw [e, orderOf_one] at o; omega
    have := same_points g (o ▸ pow_orderOf_eq_one g) (ne o) k (o' ▸ pow_orderOf_eq_one k) (ne o')
      fun i => by rw [← h, e, h']
    have mem : k ∈ Subgroup.zpowers g := (mem_three o k).mpr (Or.inr this)
    exact zpowers_of_mem hP mem o'
  · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Set.ncard_eq_three.mp hs
    have o : orderOf (⟨cyc a b c, cyc_mem ab bc⟩ : A 5) = 3 :=
      (order_type _).2.2.1.mpr (cyc_facts a b c ab ac bc).1
    have hP : Nat.card (Subgroup.zpowers (⟨cyc a b c, cyc_mem ab bc⟩ : A 5)) = 3 := by
      rw [Nat.card_zpowers, o]
    refine ⟨_, hP, Set.ext fun i => ⟨?_, fun h => ⟨_, Subgroup.mem_zpowers _, ?_⟩⟩⟩
    · rintro ⟨k, hk, hi⟩
      by_contra no
      have fix : cyc a b c i = i :=
        not_not.mp (mt ((cyc_facts a b c ab ac bc).2.2 i).mp no)
      rw [mem_three o] at hk
      rcases hk with rfl | rfl | rfl
      · exact hi rfl
      · exact hi fix
      · refine hi ?_
        change cyc a b c (cyc a b c i) = i
        rw [fix, fix]
    · exact ((cyc_facts a b c ab ac bc).2.2 i).mpr h

/-- The subgroup of order `3` of a set of three points is `{e, (a b c), (a c b)}`. -/
theorem three_form {a b c : Fin 5} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ P : Subgroup (A 5), Nat.card P = 3 ∧ moved P = {a, b, c} ∧
      ∀ g : A 5, g ∈ P ↔ g.1 = 1 ∨ g.1 = cyc a b c ∨ g.1 = cyc a c b := by
  obtain ⟨-, sq, mv⟩ := cyc_facts a b c ab ac bc
  let g : A 5 := ⟨cyc a b c, cyc_mem ab bc⟩
  have o : orderOf g = 3 := (order_type _).2.2.1.mpr (cyc_facts a b c ab ac bc).1
  have mem (x : A 5) : x ∈ Subgroup.zpowers g ↔
      x.1 = 1 ∨ x.1 = cyc a b c ∨ x.1 = cyc a c b := by
    rw [mem_three o, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, ← sq]; rfl
  refine ⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, o], Set.ext fun i => ?_, mem⟩
  have pts (h : i = a ∨ i = b ∨ i = c) : i ∈ moved (Subgroup.zpowers g) :=
    ⟨g, Subgroup.mem_zpowers g, (mv i).mpr h⟩
  refine ⟨?_, pts⟩
  rintro ⟨k, hk, hi⟩
  rcases (mem k).mp hk with h | h | h
  · rw [h] at hi; exact absurd rfl hi
  · rw [h] at hi; exact (mv i).mp hi
  · rw [h] at hi
    rcases ((cyc_facts a c b ac ab bc.symm).2.2 i).mp hi with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]

/-! ### Part 4: the four-groups -/

theorem closed : ∀ i : Fin 5, ∀ g : A 5, g ^ 2 = 1 → g.1 i = i → ∀ k : A 5, k ^ 2 = 1 →
    k.1 i = i → (g * k) ^ 2 = 1 := by decide +kernel

/-- `Vᵢ`: the elements of square `e` that fix `i`, that is `e` and the double transpositions
fixing `i`. -/
def V5 (i : Fin 5) : Subgroup (A 5) where
  carrier := {g | g ^ 2 = 1 ∧ g.1 i = i}
  one_mem' := ⟨one_pow 2, rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨closed i a ha.1 ha.2 b hb.1 hb.2, by
    change a.1 (b.1 i) = i; rw [hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨by rw [inv_pow, ha.1, inv_one], by
    change a.1⁻¹ i = i; rw [inv_eq_iff_eq]; exact ha.2.symm⟩

theorem square_iff (g : A 5) : g ^ 2 = 1 ↔ g = 1 ∨ typeA g = {2, 2} := by
  rw [← (order_type g).2.1]
  refine ⟨fun h => or_iff_not_imp_left.mpr fun ne => orderOf_eq_prime h ne, ?_⟩
  rintro (rfl | h)
  · exact one_pow 2
  · exact h ▸ pow_orderOf_eq_one g

theorem mem_V5 (i : Fin 5) (g : A 5) :
    g ∈ V5 i ↔ g = 1 ∨ (typeA g = {2, 2} ∧ g.1 i = i) := by
  change g ^ 2 = 1 ∧ g.1 i = i ↔ _
  rw [square_iff]
  constructor
  · rintro ⟨h | h, f⟩
    exacts [Or.inl h, Or.inr ⟨h, f⟩]
  · rintro (rfl | h)
    exacts [⟨Or.inl rfl, rfl⟩, ⟨Or.inr h.1, h.2⟩]

instance (i : Fin 5) : DecidablePred (· ∈ V5 i) := fun g =>
  decidable_of_iff (g ^ 2 = 1 ∧ g.1 i = i) Iff.rfl

theorem card_V5 (i : Fin 5) : Nat.card (V5 i) = 4 := by
  rw [Nat.card_eq_fintype_card]; revert i; decide +kernel

/-- A double transposition fixes exactly one point. -/
theorem one_fixed : ∀ g : A 5, g ^ 2 = 1 → g ≠ 1 → ∃ i, g.1 i = i ∧ ∀ j, g.1 j = j → j = i := by
  decide +kernel

theorem no_order_four (g : A 5) : orderOf g ≠ 4 := by
  rcases orders g with h | h | h | h <;> omega

/-- Every element of a subgroup of order `4` has square `e`. -/
theorem square_of_four {Q : Subgroup (A 5)} (hQ : Nat.card Q = 4) {g : A 5} (hg : g ∈ Q) :
    g ^ 2 = 1 := by
  have d : orderOf g ∣ 4 := hQ ▸ Q.orderOf_dvd_natCard hg
  rcases orders g with h | h | h | h <;> rw [h] at d
  · rw [orderOf_eq_one_iff.mp h, one_pow]
  · exact h ▸ pow_orderOf_eq_one g
  · omega
  · omega

theorem four_is_V5 {Q : Subgroup (A 5)} (hQ : Nat.card Q = 4) : ∃ i, Q = V5 i := by
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨s, hs⟩, ne⟩ := exists_ne (1 : Q)
  obtain ⟨i, hi, only⟩ := one_fixed s (square_of_four hQ hs) fun e => ne (Subtype.ext e)
  refine ⟨i, Subgroup.eq_of_le_of_card_ge (fun u hu => ⟨square_of_four hQ hu, only _ ?_⟩)
    (by rw [hQ, card_V5])⟩
  -- `Q` is abelian, so `u s u⁻¹ = s`, which fixes the point `u(i)` only
  have inv {x : A 5} (hx : x ∈ Q) : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_left (by rw [← sq]; exact square_of_four hQ hx)
  have comm : s * u = u * s := by
    calc s * u = (s * u)⁻¹ := (inv (Q.mul_mem hs hu)).symm
      _ = u⁻¹ * s⁻¹ := mul_inv_rev s u
      _ = u * s := by rw [inv hs, inv hu]
  have := congrArg (fun g : A 5 => g.1 i) comm
  change s.1 (u.1 i) = u.1 (s.1 i) at this
  rw [this, hi]

theorem V5_unique {g : A 5} (h : g ≠ 1) {i j : Fin 5} (hi : g ∈ V5 i) (hj : g ∈ V5 j) : i = j := by
  obtain ⟨k, -, u⟩ := one_fixed g hi.1 h
  exact (u i hi.2).trans (u j hj.2).symm

theorem V5_injective : Function.Injective V5 := by
  intro i j h
  have : Nontrivial (V5 i) := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_V5]; omega)
  obtain ⟨⟨s, hs⟩, ne⟩ := exists_ne (1 : V5 i)
  exact V5_unique (fun e => ne (Subtype.ext e)) hs (h ▸ hs)

theorem number4 : {Q : Subgroup (A 5) | Nat.card Q = 4}.ncard = 5 := by
  have : {Q : Subgroup (A 5) | Nat.card Q = 4} = Set.range V5 := by
    ext Q
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := four_is_V5 h
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact card_V5 i
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ V5_injective, Set.ncard_univ,
    Nat.card_fin]

theorem not_cyclic {Q : Subgroup (A 5)} (hQ : Nat.card Q = 4) : ¬ IsCyclic Q := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
  rw [hQ, ← Subgroup.orderOf_coe] at hg
  exact no_order_four _ hg

theorem klein (i : Fin 5) : IsKleinFour (V5 i) := by
  refine ⟨card_V5 i, Nat.dvd_antisymm ?_ ?_⟩
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g => Subtype.ext g.2.1
  · have : Nontrivial (V5 i) := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_V5]; omega)
    obtain ⟨g, ne⟩ := exists_ne (1 : V5 i)
    have : orderOf g = 2 := orderOf_eq_prime (Subtype.ext g.2.1) ne
    exact this ▸ Monoid.order_dvd_exponent g

theorem three_fixing (i : Fin 5) : {g : A 5 | typeA g = {2, 2} ∧ g.1 i = i}.ncard = 3 := by
  have : {g : A 5 | typeA g = {2, 2} ∧ g.1 i = i} = (V5 i : Set (A 5)) \ {1} := by
    ext g
    refine ⟨fun h => ⟨(mem_V5 i g).mpr (Or.inr h), fun e => ?_⟩, fun h => ?_⟩
    · have := h.1
      rw [show g = 1 from e, typeA, OneMemClass.coe_one, cycleType_one] at this
      exact absurd this (by decide)
    · exact ((mem_V5 i g).mp h.1).resolve_left h.2
  rw [this, Set.ncard_sdiff_singleton_of_mem (V5 i).one_mem]
  exact congrArg (· - 1) (card_V5 i)

theorem unique_four {g : A 5} (h : typeA g = {2, 2}) :
    ∃! Q : Subgroup (A 5), Nat.card Q = 4 ∧ g ∈ Q := by
  have sq := (square_iff g).mpr (Or.inr h)
  have ne : g ≠ 1 := fun e => by
    rw [e, typeA, OneMemClass.coe_one, cycleType_one] at h
    exact absurd h (by decide)
  obtain ⟨i, hi, -⟩ := one_fixed g sq ne
  refine ⟨V5 i, ⟨card_V5 i, sq, hi⟩, ?_⟩
  rintro Q ⟨hQ, hg⟩
  obtain ⟨j, rfl⟩ := four_is_V5 hQ
  rw [V5_unique ne hg ⟨sq, hi⟩]

/-! ### Part 5 -/

/-- Two different subgroups among the twenty-one have only the identity in common. -/
theorem trivial_meet {P Q : Subgroup (A 5)} (hP : Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4)
    (hQ : Nat.card Q = 5 ∨ Nat.card Q = 3 ∨ Nat.card Q = 4) (ne : P ≠ Q) : P ⊓ Q = ⊥ := by
  -- coprime orders
  have cop (h : Nat.Coprime (Nat.card P) (Nat.card Q)) : P ⊓ Q = ⊥ := by
    refine Subgroup.card_eq_one.mp (Nat.dvd_one.mp (h ▸ Nat.dvd_gcd ?_ ?_))
    · exact Subgroup.card_dvd_of_le inf_le_left
    · exact Subgroup.card_dvd_of_le inf_le_right
  -- the same prime order
  have pr {p : ℕ} (hp : p.Prime) (h1 : Nat.card P = p) (h2 : Nat.card Q = p) : P ⊓ Q = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
    by_contra g1
    have o := order_of_ne_one hp h1 hg.1 g1
    exact ne ((zpowers_of_mem h1 hg.1 o).trans (zpowers_of_mem h2 hg.2 o).symm)
  rcases hP with h1 | h1 | h1 <;> rcases hQ with h2 | h2 | h2
  · exact pr Nat.prime_five h1 h2
  · exact cop (by rw [h1, h2]; decide)
  · exact cop (by rw [h1, h2]; decide)
  · exact cop (by rw [h1, h2]; decide)
  · exact pr Nat.prime_three h1 h2
  · exact cop (by rw [h1, h2]; decide)
  · exact cop (by rw [h1, h2]; decide)
  · exact cop (by rw [h1, h2]; decide)
  · obtain ⟨i, rfl⟩ := four_is_V5 h1
    obtain ⟨j, rfl⟩ := four_is_V5 h2
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
    by_contra g1
    exact ne (congrArg V5 (V5_unique g1 hg.1 hg.2))

theorem covered (g : A 5) : ∃ P : Subgroup (A 5),
    (Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4) ∧ g ∈ P := by
  rcases orders g with h | h | h | h
  · exact ⟨V5 0, Or.inr (Or.inr (card_V5 0)), orderOf_eq_one_iff.mp h ▸ (V5 0).one_mem⟩
  · obtain ⟨Q, hQ, -⟩ := unique_four ((order_type g).2.1.mp h)
    exact ⟨Q, Or.inr (Or.inr hQ.1), hQ.2⟩
  · obtain ⟨Q, hQ, -⟩ := unique_prime Nat.prime_three h
    exact ⟨Q, Or.inr (Or.inl hQ.1), hQ.2⟩
  · obtain ⟨Q, hQ, -⟩ := unique_prime Nat.prime_five h
    exact ⟨Q, Or.inl hQ.1, hQ.2⟩

theorem number_all : {P : Subgroup (A 5) |
    Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4}.ncard = 21 := by
  have split : {P : Subgroup (A 5) | Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4} =
      {P : Subgroup (A 5) | Nat.card P = 5} ∪ ({P : Subgroup (A 5) | Nat.card P = 3} ∪
        {P : Subgroup (A 5) | Nat.card P = 4}) := rfl
  rw [split, Set.ncard_union_eq, Set.ncard_union_eq, number5, number3, number4]
  · exact Set.disjoint_left.mpr fun P (h : Nat.card P = 3) (h' : Nat.card P = 4) => by omega
  · refine Set.disjoint_left.mpr fun P (h : Nat.card P = 5) h' => ?_
    rcases h' with h' | h' <;> (change Nat.card P = _ at h'; omega)

/-- Certifies `grp.permutations.a5-census.proof-count-by-cycle-type-and-share-out`: the five parts
of the census. -/
theorem census :
    -- 1
    ((∀ g : A 5, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5) ∧
      (∀ g : A 5, (orderOf g = 2 ↔ typeA g = {2, 2}) ∧ (orderOf g = 3 ↔ typeA g = {3}) ∧
        (orderOf g = 5 ↔ typeA g = {5})) ∧
      {g : A 5 | orderOf g = 1}.ncard = 1 ∧ {g : A 5 | orderOf g = 2}.ncard = 15 ∧
      {g : A 5 | orderOf g = 3}.ncard = 20 ∧ {g : A 5 | orderOf g = 5}.ncard = 24) ∧
    -- 2
    ({P : Subgroup (A 5) | Nat.card P = 5}.ncard = 6 ∧
      (∀ P : Subgroup (A 5), Nat.card P = 5 → {g : A 5 | g ∈ P ∧ typeA g = {5}}.ncard = 4) ∧
      ∀ g : A 5, typeA g = {5} → ∃! P : Subgroup (A 5), Nat.card P = 5 ∧ g ∈ P) ∧
    -- 3
    ({P : Subgroup (A 5) | Nat.card P = 3}.ncard = 10 ∧
      Set.BijOn moved {P : Subgroup (A 5) | Nat.card P = 3} {s : Set (Fin 5) | s.ncard = 3} ∧
      (∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → ∃ P : Subgroup (A 5), Nat.card P = 3 ∧
        moved P = {a, b, c} ∧ ∀ g : A 5, g ∈ P ↔ g.1 = 1 ∨ g.1 = cyc a b c ∨ g.1 = cyc a c b) ∧
      ∀ g : A 5, typeA g = {3} → ∃! P : Subgroup (A 5), Nat.card P = 3 ∧ g ∈ P) ∧
    -- 4
    ({Q : Subgroup (A 5) | Nat.card Q = 4}.ncard = 5 ∧ Function.Injective V5 ∧
      (∀ Q : Subgroup (A 5), Nat.card Q = 4 ↔ ∃ i, Q = V5 i) ∧
      (∀ i, (∀ g, g ∈ V5 i ↔ g = 1 ∨ (typeA g = {2, 2} ∧ g.1 i = i)) ∧
        {g : A 5 | typeA g = {2, 2} ∧ g.1 i = i}.ncard = 3 ∧ IsKleinFour (V5 i)) ∧
      (∀ g : A 5, typeA g = {2, 2} → ∃! Q : Subgroup (A 5), Nat.card Q = 4 ∧ g ∈ Q) ∧
      ∀ Q : Subgroup (A 5), Nat.card Q = 4 → ¬ IsCyclic Q) ∧
    -- 5
    ({P : Subgroup (A 5) | Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4}.ncard = 21 ∧
      (∀ P Q : Subgroup (A 5), (Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4) →
        (Nat.card Q = 5 ∨ Nat.card Q = 3 ∨ Nat.card Q = 4) → P ≠ Q → P ⊓ Q = ⊥) ∧
      (∀ g : A 5, ∃ P : Subgroup (A 5),
        (Nat.card P = 5 ∨ Nat.card P = 3 ∨ Nat.card P = 4) ∧ g ∈ P) ∧
      Nat.card (A 5) = 60 ∧ 1 + 6 * 4 + 10 * 2 + 5 * 3 = 60) := by
  refine ⟨⟨orders, fun g => (order_type g).2, count1, count2, count3, count5⟩,
    ⟨number5, fun P hP => ?_, fun g h => unique_prime Nat.prime_five ((order_type g).2.2.2.mpr h)⟩,
    ⟨number3, three_sets, fun a b c => three_form,
      fun g h => unique_prime Nat.prime_three ((order_type g).2.2.1.mpr h)⟩,
    ⟨number4, V5_injective, fun Q => ⟨four_is_V5, ?_⟩,
      fun i => ⟨mem_V5 i, three_fixing i, klein i⟩, fun g => unique_four, fun Q => not_cyclic⟩,
    number_all, fun P Q => trivial_meet, covered, card_A5, rfl⟩
  · simp only [← fun g => (order_type g).2.2.2]
    exact in_each Nat.prime_five hP
  · rintro ⟨i, rfl⟩
    exact card_V5 i

end Arche.Lessons.CertFour.PermSmall.A5Census
