import Arche.Drills.Items.BackInside
import Arche.Drills.Items.ProductSize
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.classification.simple-up-to-200.which-resist`.
`ofOrder G n` is the set of the subgroups of `G` with `n` elements, and `alternatingGroup (Fin n)` the group of
the even permutations of `n` things. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhichResist

open Subgroup Equiv MulAction
open scoped Pointwise
open Arche.Drills.Items.BackInside (ofOrder order_of_powers numbers_of_subgroups orders)

/-! ### Run the last test -/

/-- The numbers `k > 1` of Sylow `p`-subgroups that Sylow's theorem allows for the order `n`: `k` divides the
part of `n` that is left when all factors `p` are removed, and is `1` more than a multiple of `p`. -/
def Allowed (n p k : ℕ) : Prop := 1 < k ∧ k ∣ n / p ^ n.factorization p ∧ k ≡ 1 [MOD p]

/-- The order `n` is excluded by the prime `p`: it divides `k!/2` for no allowed `k > 1`. -/
def Excluded (n p : ℕ) : Prop := p.Prime ∧ p ∣ n ∧ ∀ k, Allowed n p k → ¬ n ∣ k.factorial / 2

/-- The order `n` of a finite simple group that is not abelian passes the test: for each prime `p` that divides `n`,
the number of Sylow `p`-subgroups is allowed, and `n` divides `k!/2` for it. -/
theorem test_holds (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (na : ¬ ∀ a b : G, a * b = b * a)
    (p : ℕ) [hp : Fact p.Prime] (d : p ∣ Nat.card G) :
    Allowed (Nat.card G) p (Nat.card (Sylow p G)) ∧ Nat.card G ∣ (Nat.card (Sylow p G)).factorial / 2 := by
  classical
  have : Fintype (Sylow p G) := Fintype.ofFinite _
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have dv : Nat.card (Sylow p G) ∣ Nat.card G / p ^ (Nat.card G).factorization p := by
    have h := P.card_dvd_index
    rwa [index_eq_card_div, P.card_eq_multiplicity] at h
  have big : 1 < Nat.card (Sylow p G) := by
    refine lt_of_le_of_ne Nat.card_pos fun h => na ?_
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h.symm).1
    have nor : P.toSubgroup.Normal := P.normal_of_subsingleton
    have top : P.toSubgroup = ⊤ := nor.eq_bot_or_eq_top.resolve_left (P.ne_bot_of_dvd_card d)
    have pg : IsPGroup p G := by
      have := P.isPGroup
      rw [top] at this
      exact this.of_equiv topEquiv
    have := pg.isNilpotent
    exact IsSimpleGroup.comm_iff_isSolvable.2 inferInstance
  refine ⟨⟨big, dv, card_sylow_modEq_one p G⟩, ?_⟩
  let f := toPermHom G (Sylow p G)
  have inj : f.ker = ⊥ := (inferInstance : f.ker.Normal).eq_bot_or_eq_top.resolve_right fun h => by
    obtain ⟨Q, R, ne⟩ := (Finite.one_lt_card_iff_nontrivial.1 big).exists_pair_ne
    obtain ⟨g, rfl⟩ := exists_smul_eq G Q R
    have : f g = 1 := f.mem_ker.1 (h ▸ mem_top g)
    exact ne (congrArg (fun s : Perm (Sylow p G) => s Q) this).symm
  have even : ∀ g, f g ∈ alternatingGroup (Sylow p G) := by
    let s := Perm.sign.comp f
    have t : s.ker = ⊤ := (inferInstance : s.ker.Normal).eq_bot_or_eq_top.resolve_left fun h => na fun a b =>
      (MonoidHom.ker_eq_bot_iff s).1 h (by rw [map_mul, map_mul, mul_comm])
    exact fun g => Perm.mem_alternatingGroup.2 (s.mem_ker.1 (t ▸ mem_top g))
  have : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.1 big
  rw [← nat_card_alternatingGroup]
  exact card_dvd_of_injective (f.codRestrict _ even) fun a b h =>
    (MonoidHom.ker_eq_bot_iff f).1 inj (congrArg Subtype.val h)

/-- The part of `n` that is left without the factors `p`. -/
theorem rest {n p : ℕ} (e m : ℕ) (hp : p.Prime) (h : n = p ^ e * m) (c : ¬ p ∣ m) :
    n / p ^ n.factorization p = m := by
  have m0 : m ≠ 0 := by rintro rfl; exact c (dvd_zero p)
  have : n.factorization p = e := by
    rw [h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0, hp.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd c]
  rw [this, h, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

/-- The allowed numbers, by a finite search. -/
theorem allowed_iff {n p : ℕ} (e m : ℕ) (hp : p.Prime) (h : n = p ^ e * m) (c : ¬ p ∣ m) (k : ℕ) :
    Allowed n p k ↔ k ∈ m.divisors.filter fun k => 1 < k ∧ k % p = 1 % p := by
  have m0 : m ≠ 0 := by rintro rfl; exact c (dvd_zero p)
  rw [Allowed, rest e m hp h c, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨b, m0⟩, a, c⟩, fun ⟨⟨b, _⟩, a, c⟩ => ⟨a, b, c⟩⟩

/-- Drill `dev.grp.classification.simple-up-to-200.which-resist/factorial-test`. The orders `72`, `96` and `160`
are excluded by some prime, and `56` and `60` by none. The numbers of the explanation: the allowed `k`, the
values of `k!/2`, and for `56` and `60` a `k` that passes for each prime. The test is a true statement about simple
groups that are not abelian. -/
theorem factorial_test :
    ((∃ p, Excluded 72 p) ∧ (¬ ∃ p, Excluded 56 p) ∧ (∃ p, Excluded 96 p) ∧ (¬ ∃ p, Excluded 60 p) ∧
      ∃ p, Excluded 160 p) ∧
    ((∀ k, Allowed 72 3 k ↔ k = 4) ∧ (∀ k, Allowed 96 2 k ↔ k = 3) ∧ (∀ k, Allowed 160 2 k ↔ k = 5) ∧
      (∀ k, Allowed 56 2 k ↔ k = 7) ∧ (∀ k, Allowed 56 7 k ↔ k = 8) ∧
      Allowed 60 2 5 ∧ Allowed 60 3 10 ∧ Allowed 60 5 6) ∧
    (Nat.factorial 4 / 2 = 12 ∧ Nat.factorial 3 / 2 = 3 ∧ Nat.factorial 5 / 2 = 60 ∧
      Nat.factorial 7 / 2 = 2520 ∧ Nat.factorial 8 / 2 = 20160 ∧ 56 ∣ 2520 ∧ 56 ∣ 20160 ∧
      60 ∣ Nat.factorial 5 / 2 ∧ 60 ∣ Nat.factorial 10 / 2 ∧ 60 ∣ Nat.factorial 6 / 2) ∧
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G], (¬ ∀ a b : G, a * b = b * a) →
      ¬ ∃ p, Excluded (Nat.card G) p := by
  have a72 : ∀ k, Allowed 72 3 k ↔ k = 4 := fun k => by
    rw [allowed_iff 2 8 (by norm_num) (by norm_num) (by norm_num),
      show (Nat.divisors 8).filter (fun k => 1 < k ∧ k % 3 = 1 % 3) = {4} by decide, Finset.mem_singleton]
  have a96 : ∀ k, Allowed 96 2 k ↔ k = 3 := fun k => by
    rw [allowed_iff 5 3 (by norm_num) (by norm_num) (by norm_num),
      show (Nat.divisors 3).filter (fun k => 1 < k ∧ k % 2 = 1 % 2) = {3} by decide, Finset.mem_singleton]
  have a160 : ∀ k, Allowed 160 2 k ↔ k = 5 := fun k => by
    rw [allowed_iff 5 5 (by norm_num) (by norm_num) (by norm_num),
      show (Nat.divisors 5).filter (fun k => 1 < k ∧ k % 2 = 1 % 2) = {5} by decide, Finset.mem_singleton]
  have a56 : ∀ k, Allowed 56 2 k ↔ k = 7 := fun k => by
    rw [allowed_iff 3 7 (by norm_num) (by norm_num) (by norm_num),
      show (Nat.divisors 7).filter (fun k => 1 < k ∧ k % 2 = 1 % 2) = {7} by decide, Finset.mem_singleton]
  have b56 : ∀ k, Allowed 56 7 k ↔ k = 8 := fun k => by
    rw [allowed_iff 1 8 (by norm_num) (by norm_num) (by norm_num),
      show (Nat.divisors 8).filter (fun k => 1 < k ∧ k % 7 = 1 % 7) = {8} by decide, Finset.mem_singleton]
  have a60 : Allowed 60 2 5 := (allowed_iff 2 15 (by norm_num) (by norm_num) (by norm_num) _).2 (by decide)
  have b60 : Allowed 60 3 10 := (allowed_iff 1 20 (by norm_num) (by norm_num) (by norm_num) _).2 (by decide)
  have c60 : Allowed 60 5 6 := (allowed_iff 1 12 (by norm_num) (by norm_num) (by norm_num) _).2 (by decide)
  refine ⟨⟨⟨3, by norm_num, by norm_num, fun k hk => ?_⟩, ?_, ⟨2, by norm_num, by norm_num, fun k hk => ?_⟩, ?_,
    ⟨2, by norm_num, by norm_num, fun k hk => ?_⟩⟩, ⟨a72, a96, a160, a56, b56, a60, b60, c60⟩, by decide +kernel,
    fun G _ _ _ na ⟨p, hp, d, h⟩ => ?_⟩
  · rw [(a72 k).1 hk]; decide
  · rintro ⟨p, hp, d, h⟩
    have : p ∈ Nat.primeFactors 56 := Nat.mem_primeFactors.2 ⟨hp, d, by norm_num⟩
    rw [show Nat.primeFactors 56 = {2, 7} by decide +kernel] at this
    rcases Finset.mem_insert.1 this with rfl | this
    · exact h 7 ((a56 7).2 rfl) (by decide)
    · rw [Finset.mem_singleton] at this
      subst this
      exact h 8 ((b56 8).2 rfl) (by decide)
  · rw [(a96 k).1 hk]; decide
  · rintro ⟨p, hp, d, h⟩
    have : p ∈ Nat.primeFactors 60 := Nat.mem_primeFactors.2 ⟨hp, d, by norm_num⟩
    rw [show Nat.primeFactors 60 = {2, 3, 5} by decide +kernel] at this
    rcases Finset.mem_insert.1 this with rfl | this
    · exact h 5 a60 (by decide)
    · rcases Finset.mem_insert.1 this with rfl | this
      · exact h 10 b60 (by decide +kernel)
      · rw [Finset.mem_singleton] at this
        subst this
        exact h 6 c60 (by decide)
  · rw [(a160 k).1 hk]; decide
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b⟩ := test_holds G na p d
    exact h _ a b

/-! ### Ask the larger group -/

/-- The even permutations of six things. -/
abbrev A6 : Type := alternatingGroup (Fin 6)

/-- In a finite simple group a subgroup of index `k > 1` gives an injective homomorphism to the permutations of
the `k` cosets, so the order divides `k!`. -/
theorem simple_index (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (H : Subgroup G) (h : 1 < H.index) :
    Function.Injective (toPermHom G (G ⧸ H)) ∧ Nat.card G ∣ H.index.factorial := by
  have inj : Function.Injective (toPermHom G (G ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine (inferInstance : (toPermHom G (G ⧸ H)).ker.Normal).eq_bot_or_eq_top.resolve_right fun t => ?_
    rw [← normalCore_eq_ker] at t
    rw [index_eq_one.2 (top_le_iff.1 (t ▸ H.normalCore_le))] at h
    exact lt_irrefl _ h
  refine ⟨inj, ?_⟩
  have := card_dvd_of_injective _ inj
  rwa [Nat.card_perm] at this

/-- Drill `dev.grp.classification.simple-up-to-200.which-resist/subgroups-of-a6`. The group `A₆` is simple and has
`360` elements. It has a subgroup with `60` elements, and none with `72`, `90`, `120` or `180`. For each of the six
things the even permutations that keep it form a subgroup with `60` elements. The indices are `6, 5, 4, 3, 2`; each
subgroup of index `k > 1` gives an injective homomorphism to the permutations of the `k` cosets, `360` divides
`k!`, and `k` is at least `6`. -/
theorem subgroups_of_a6 :
    ((∃ H : Subgroup A6, Nat.card H = 60) ∧ (¬ ∃ H : Subgroup A6, Nat.card H = 72) ∧
      (¬ ∃ H : Subgroup A6, Nat.card H = 90) ∧ (¬ ∃ H : Subgroup A6, Nat.card H = 120) ∧
      ¬ ∃ H : Subgroup A6, Nat.card H = 180) ∧
    (IsSimpleGroup A6 ∧ Nat.card A6 = 360) ∧ (∀ i : Fin 6, Nat.card (stabilizer A6 i) = 60) ∧
    (360 = 6 * 60 ∧ 360 = 5 * 72 ∧ 360 = 4 * 90 ∧ 360 = 3 * 120 ∧ 360 = 2 * 180) ∧
    ∀ H : Subgroup A6, 1 < H.index → Function.Injective (toPermHom A6 (A6 ⧸ H)) ∧
      360 ∣ H.index.factorial ∧ 6 ≤ H.index := by
  have c : Nat.card A6 = 360 := by rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
  have s : IsSimpleGroup A6 := alternatingGroup.isSimpleGroup (by simp)
  have key : ∀ H : Subgroup A6, 1 < H.index → Function.Injective (toPermHom A6 (A6 ⧸ H)) ∧
      360 ∣ H.index.factorial ∧ 6 ≤ H.index := fun H h => by
    obtain ⟨a, b⟩ := simple_index A6 H h
    rw [c] at b
    refine ⟨a, b, ?_⟩
    by_contra! l
    have := b.trans (Nat.factorial_dvd_factorial (show H.index ≤ 5 by omega))
    revert this; decide
  have no : ∀ H : Subgroup A6, 60 < Nat.card H → Nat.card H = 360 := fun H h => by
    have m := H.index_mul_card
    rw [c] at m
    by_contra ne
    have : 1 < H.index := by
      by_contra! l
      interval_cases H.index <;> omega
    have := (key H this).2.2
    nlinarith
  have st : ∀ i : Fin 6, Nat.card (stabilizer A6 i) = 60 := fun i => by
    rw [Nat.card_eq_fintype_card]; revert i; decide +kernel
  refine ⟨⟨⟨_, st 0⟩, ?_, ?_, ?_, ?_⟩, ⟨s, c⟩, st, by norm_num, key⟩ <;>
  · rintro ⟨H, h⟩
    have := no H (by omega)
    omega

/-! ### What normalises the overlap? -/

/-- Drill `dev.grp.classification.simple-up-to-200.which-resist/products-of-two`. For subgroups `P` and `Q` of a
finite group with the three given triples of orders there are `27`, `8` and `125` different products. In general the
number of products times `|P ∩ Q|` is `|P| · |Q|`, each product is written in `|P ∩ Q|` ways, and these are the
`(xd)(d⁻¹y)` with `d` in `P ∩ Q`. -/
theorem products_of_two (G : Type*) [Group G] [Finite G] (P Q : Subgroup G) :
    ((Nat.card P = 9 → Nat.card Q = 9 → Nat.card (P ⊓ Q : Subgroup G) = 3 →
        {z : G | ∃ x ∈ P, ∃ y ∈ Q, x * y = z}.ncard = 27) ∧
      (Nat.card P = 4 → Nat.card Q = 4 → Nat.card (P ⊓ Q : Subgroup G) = 2 →
        {z : G | ∃ x ∈ P, ∃ y ∈ Q, x * y = z}.ncard = 8) ∧
      (Nat.card P = 25 → Nat.card Q = 25 → Nat.card (P ⊓ Q : Subgroup G) = 5 →
        {z : G | ∃ x ∈ P, ∃ y ∈ Q, x * y = z}.ncard = 125)) ∧
    {z : G | ∃ x ∈ P, ∃ y ∈ Q, x * y = z}.ncard * Nat.card (P ⊓ Q : Subgroup G) = Nat.card P * Nat.card Q ∧
    ∀ x ∈ P, ∀ y ∈ Q,
      {q : G × G | q.1 ∈ P ∧ q.2 ∈ Q ∧ q.1 * q.2 = x * y} =
        (fun d => (x * d, d⁻¹ * y)) '' ((P ⊓ Q : Subgroup G) : Set G) ∧
      {q : G × G | q.1 ∈ P ∧ q.2 ∈ Q ∧ q.1 * q.2 = x * y}.ncard = Nat.card (P ⊓ Q : Subgroup G) := by
  have key : {z : G | ∃ x ∈ P, ∃ y ∈ Q, x * y = z}.ncard * Nat.card (P ⊓ Q : Subgroup G) =
      Nat.card P * Nat.card Q := by
    have := ProductSize.ncard_product P Q
    have e := ProductSize.ncard_slabs P Q
    change ((P : Set G) * (Q : Set G)).ncard * _ = _
    rw [this, ← e]; ring
  refine ⟨⟨fun a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩, key, fun x hx y hy => ?_⟩
  · rw [a, b, c] at key; omega
  · rw [a, b, c] at key; omega
  · rw [a, b, c] at key; omega
  · have e : {q : G × G | q.1 ∈ P ∧ q.2 ∈ Q ∧ q.1 * q.2 = x * y} =
        (fun d => (x * d, d⁻¹ * y)) '' ((P ⊓ Q : Subgroup G) : Set G) := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨hu, hv, h⟩
        have h : u * v = x * y := h
        have k : x⁻¹ * u = y * v⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
        refine ⟨x⁻¹ * u, ⟨P.mul_mem (P.inv_mem hx) hu, ?_⟩, ?_⟩
        · rw [k]; exact Q.mul_mem hy (Q.inv_mem hv)
        · refine Prod.ext (by simp) ?_
          change (x⁻¹ * u)⁻¹ * y = v
          rw [k]; group
      · rintro ⟨d, ⟨hP, hQ⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact ⟨P.mul_mem hx hP, Q.mul_mem (Q.inv_mem hQ) hy, by change x * d * (d⁻¹ * y) = _; group⟩
    refine ⟨e, ?_⟩
    rw [e, Set.ncard_image_of_injective _ fun a b h => mul_left_cancel (Prod.ext_iff.1 h).1]
    rfl

/-- Drill `dev.grp.classification.simple-up-to-200.which-resist/generated-by-two`. If a group, finite or not, is
generated by two abelian subgroups `P` and `Q`, then `P ∩ Q` lies in the centre and is normal. -/
theorem generated_by_two (G : Type*) [Group G] (P Q : Subgroup G) (hP : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) (h : P ⊔ Q = ⊤) :
    (P ⊓ Q).Normal ∧ P ⊓ Q ≤ center G := by
  have c : P ⊓ Q ≤ center G := fun d hd => by
    have : P ⊔ Q ≤ centralizer {d} := sup_le
      (fun x hx => mem_centralizer_singleton_iff.2 (hP _ hx _ hd.1))
      (fun x hx => mem_centralizer_singleton_iff.2 (hQ _ hx _ hd.2))
    refine mem_center_iff.2 fun g => mem_centralizer_singleton_iff.1 (this (h ▸ mem_top g))
  refine ⟨⟨fun d hd g => ?_⟩, c⟩
  rw [mem_center_iff.1 (c hd) g, mul_inv_cancel_right]
  exact hd

/-- The even permutations of five things. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

/-- The group of the drill: the pairs of an even permutation of five things and an element of a group of
order `3`. -/
abbrev Pairs : Type := A5 × Multiplicative (ZMod 3)

/-- Drill `dev.grp.classification.simple-up-to-200.which-resist/ten-of-order-nine`. A group with `180` elements and
ten subgroups of order `9` need not have `80` elements besides `e` in them. In the group of the pairs there are ten
such subgroups. They consist of the pairs with first entry in a subgroup of order `3`, of which there are ten, and all
contain the pairs with first entry `e`. Together they have `63 = 21 · 3` elements, `e` among them. -/
theorem ten_of_order_nine :
    (¬ ∀ (G : Type) [Group G], Nat.card G = 180 → (ofOrder G 9).ncard = 10 →
      {x : G | x ≠ 1 ∧ ∃ T ∈ ofOrder G 9, x ∈ T}.ncard = 80) ∧
    (Nat.card Pairs = 180 ∧ (ofOrder Pairs 9).ncard = 10 ∧ (ofOrder A5 3).ncard = 10) ∧
    (∀ T : Subgroup Pairs, T ∈ ofOrder Pairs 9 ↔ ∃ H ∈ ofOrder A5 3, ∀ x : Pairs, x ∈ T ↔ x.1 ∈ H) ∧
    (∀ T ∈ ofOrder Pairs 9, ∀ c, ((1, c) : Pairs) ∈ T) ∧
    {a : A5 | ∃ H ∈ ofOrder A5 3, a ∈ H}.ncard = 21 ∧
    {x : Pairs | ∃ T ∈ ofOrder Pairs 9, x ∈ T}.ncard = 63 ∧
    {x : Pairs | x ≠ 1 ∧ ∃ T ∈ ofOrder Pairs 9, x ∈ T}.ncard = 62 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cA : Nat.card A5 = 60 := orders.2.2
  have c3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have cP : Nat.card Pairs = 180 := by rw [Nat.card_prod, cA, c3]
  have ten : (ofOrder A5 3).ncard = 10 := numbers_of_subgroups.2.2.2.2
  have cprod : ∀ H : Subgroup A5, Nat.card (H.prod (⊤ : Subgroup (Multiplicative (ZMod 3)))) = Nat.card H * 3 :=
    fun H => by rw [Nat.card_congr (H.prodEquiv ⊤).toEquiv, Nat.card_prod, card_top, c3]
  have form : ∀ T : Subgroup Pairs, T ∈ ofOrder Pairs 9 ↔ ∃ H ∈ ofOrder A5 3, H.prod ⊤ = T := by
    intro T
    constructor
    · intro hT
      have hT : Nat.card T = 9 := hT
      let H := T.map (MonoidHom.fst A5 (Multiplicative (ZMod 3)))
      have le : T ≤ H.prod ⊤ := fun x hx => ⟨⟨x, hx, rfl⟩, trivial⟩
      have d9 : Nat.card H ∣ 9 := hT ▸ card_map_dvd T _
      have d60 : Nat.card H ∣ 60 := cA ▸ card_subgroup_dvd_card H
      have d3 : Nat.card H ∣ 3 := (Nat.dvd_gcd d9 d60).trans (by norm_num)
      have l := card_le_of_le le
      rw [hT, cprod] at l
      have h3 : Nat.card H = 3 := by have := Nat.le_of_dvd (by norm_num) d3; omega
      exact ⟨H, h3, (eq_of_le_of_card_ge le (by rw [cprod, h3, hT])).symm⟩
    · rintro ⟨H, hH, rfl⟩
      change Nat.card _ = 9
      rw [cprod, show Nat.card H = 3 from hH]
  have nine : (ofOrder Pairs 9).ncard = 10 := by
    have e : ofOrder Pairs 9 = (fun H : Subgroup A5 => H.prod ⊤) '' ofOrder A5 3 := Set.ext form
    rw [e, Set.ncard_image_of_injective _ fun H K h => ?_, ten]
    ext a
    have := SetLike.ext_iff.1 h (a, 1)
    simpa [mem_prod] using this
  have mem3 : ∀ a : A5, (∃ H ∈ ofOrder A5 3, a ∈ H) ↔ a ^ 3 = 1 := by
    intro a
    constructor
    · rintro ⟨H, hH, ha⟩
      exact orderOf_dvd_iff_pow_eq_one.1 ((show Nat.card H = 3 from hH) ▸ H.orderOf_dvd_natCard ha)
    · intro h
      by_cases a1 : a = 1
      · obtain ⟨H, hH⟩ := Set.nonempty_of_ncard_ne_zero (s := ofOrder A5 3) (by rw [ten]; norm_num)
        exact ⟨H, hH, a1 ▸ one_mem H⟩
      · exact ⟨_, order_of_powers h a1, mem_zpowers a⟩
  have mem9 : ∀ x : Pairs, (∃ T ∈ ofOrder Pairs 9, x ∈ T) ↔ x.1 ^ 3 = 1 := by
    intro x
    rw [← mem3]
    constructor
    · rintro ⟨T, hT, hx⟩
      obtain ⟨H, hH, rfl⟩ := (form T).1 hT
      exact ⟨H, hH, hx.1⟩
    · rintro ⟨H, hH, hx⟩
      exact ⟨_, (form _).2 ⟨H, hH, rfl⟩, hx, trivial⟩
  have n21 : {a : A5 | ∃ H ∈ ofOrder A5 3, a ∈ H}.ncard = 21 := by
    rw [show {a : A5 | ∃ H ∈ ofOrder A5 3, a ∈ H} = ↑(Finset.univ.filter fun a : A5 => a ^ 3 = 1) by
      ext a; simp [mem3], Set.ncard_coe_finset]
    decide +kernel
  have n63 : {x : Pairs | ∃ T ∈ ofOrder Pairs 9, x ∈ T}.ncard = 63 := by
    have e : {x : Pairs | ∃ T ∈ ofOrder Pairs 9, x ∈ T} = {a : A5 | ∃ H ∈ ofOrder A5 3, a ∈ H} ×ˢ Set.univ := by
      ext x
      rw [Set.mem_prod]
      exact (mem9 x).trans ((mem3 x.1).symm.trans ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
    rw [e, Set.ncard_prod, n21, Set.ncard_univ, c3]
  have n62 : {x : Pairs | x ≠ 1 ∧ ∃ T ∈ ofOrder Pairs 9, x ∈ T}.ncard = 62 := by
    have e : {x : Pairs | x ≠ 1 ∧ ∃ T ∈ ofOrder Pairs 9, x ∈ T} =
        {x : Pairs | ∃ T ∈ ofOrder Pairs 9, x ∈ T} \ {1} := by
      ext x; exact and_comm
    rw [e, Set.ncard_sdiff_singleton_of_mem ((mem9 1).2 (one_pow 3)), n63]
  refine ⟨fun h => ?_, ⟨cP, nine, ten⟩, fun T => ?_, fun T hT c => ?_, n21, n63, n62⟩
  · have := h Pairs cP nine
    rw [n62] at this
    omega
  · rw [form]
    refine exists_congr fun H => and_congr_right fun _ => ⟨?_, fun h => ?_⟩
    · rintro rfl x
      exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    · ext x
      exact ⟨fun k => (h x).2 k.1, fun k => ⟨(h x).1 k, trivial⟩⟩
  · obtain ⟨H, -, rfl⟩ := (form T).1 hT
    exact ⟨one_mem H, trivial⟩

end Arche.Drills.Items.WhichResist
