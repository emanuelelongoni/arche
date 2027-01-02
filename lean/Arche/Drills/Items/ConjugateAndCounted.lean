import Arche.Drills.Items.BackInside
import Arche.Drills.Items.CutAndDivide

/-! Certificates for the fixed drills of `dev.grp.sylow.conjugacy.conjugate-and-counted`. `Sylow p G` is the
type of the Sylow `p`-subgroups of `G`, `S.map (MulAut.conj g)` is `gSg⁻¹`, and for `n > 0`, as in these drills, `ofOrder G n` is
the set of the subgroups of `G` with `n` elements. The things `1, 2, 3, 4` of the drills are written `0, 1, 2, 3`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ConjugateAndCounted

open Subgroup Equiv MulAction
open scoped Pointwise
open Arche.Drills.Items.BackInside (ofOrder of_order_prime count_prime order_of_powers)
open Arche.Drills.Items.CutAndDivide (square twoPairs count count_matrices card_square)

/-! ### General facts -/

/-- A left coset `gP` stays in its place under `h` exactly if `h` lies in `gPg⁻¹`. -/
theorem coset_stays {G : Type*} [Group G] (P : Subgroup G) (g h : G) :
    ((h * g : G) : G ⧸ P) = g ↔ h ∈ P.map (MulAut.conj g).toMonoidHom := by
  rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
  constructor
  · intro k
    exact ⟨_, k, by change g * (g⁻¹ * h * g) * g⁻¹ = h; group⟩
  · rintro ⟨x, hx, rfl⟩
    change g⁻¹ * (g * x * g⁻¹) * g ∈ P
    simpa [mul_assoc] using hx

/-- If the order of `H` is a power of `p`, and `p` does not divide the index of `P`, then `H` lies in some
`gPg⁻¹`. -/
theorem place {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (P H : Subgroup G) [P.FiniteIndex]
    (hH : IsPGroup p H) (h : ¬ p ∣ P.index) : ∃ g : G, H ≤ P.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨c, hc⟩ := hH.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ P) h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨g, fun x hx => (coset_stays P g x).1 (hc ⟨x, hx⟩)⟩

/-- The elements of order `p` are `p - 1` for each subgroup of order `p`. -/
theorem elements_of_order {G : Type*} [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime] :
    {x : G | orderOf x = p}.ncard = (ofOrder G p).ncard * (p - 1) := by
  have gen : ∀ T : Subgroup G, Nat.card T = p → ∀ x ∈ T, x ≠ 1 → orderOf x = p ∧ zpowers x = T := by
    intro T hT x hx n
    have o : orderOf x = p := by
      have d : orderOf x ∣ p := hT ▸ T.orderOf_dvd_natCard hx
      exact ((Nat.dvd_prime hp.out).1 d).resolve_left fun h => n (orderOf_eq_one_iff.1 h)
    exact ⟨o, eq_of_le_of_card_ge (zpowers_le.2 hx) (by rw [hT, Nat.card_zpowers, o])⟩
  have ne : ∀ x : G, orderOf x = p → x ≠ 1 := by
    rintro _ h rfl
    exact hp.out.one_lt.ne (orderOf_one.symm.trans h)
  let e : {x : G | orderOf x = p} ≃ (T : ofOrder G p) × {x : T.1 // x ≠ 1} :=
    { toFun := fun x => ⟨⟨zpowers x.1, (Nat.card_zpowers _).trans x.2⟩, ⟨x.1, mem_zpowers _⟩,
        fun h => ne x x.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.2.1, (gen _ y.1.2 _ y.2.1.2 fun h => y.2.2 (Subtype.ext h)).1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨T, hT⟩, ⟨x, hx⟩, n⟩
        obtain rfl := (gen T hT x hx fun h => n (Subtype.ext h)).2
        rfl }
  have : Fintype (ofOrder G p) := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun T _ => ?_,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have : Fintype T.1 := Fintype.ofFinite _
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, T.2]

/-- The numbers that the two conditions leave for the order `n` and the prime `p`: the divisors of `m` that
are `1` modulo `p`, where `m` is `n` without the full power of `p`. -/
def left (n p : ℕ) : Set ℕ := {k | k ∣ n / p ^ n.factorization p ∧ k ≡ 1 [MOD p]}

/-- The two conditions, if the order is written as `p ^ a * m`. -/
theorem left_eq (p a m : ℕ) (hp : p.Prime) (h : ¬ p ∣ m) :
    left (p ^ a * m) p = {k | k ∣ m ∧ k ≡ 1 [MOD p]} := by
  have m0 : m ≠ 0 := by rintro rfl; exact h (dvd_zero p)
  have f : (p ^ a * m).factorization p = a := by
    rw [Nat.factorization_mul (pow_pos hp.pos a).ne' m0, add_apply, hp.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h, add_zero]
  rw [left, f, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]

/-- What is left, as a finite list. -/
theorem left_list (p a m : ℕ) (hp : p.Prime) (h : ¬ p ∣ m) :
    left (p ^ a * m) p = (m.divisors.filter (· % p = 1 % p) : Finset ℕ) := by
  have m0 : m ≠ 0 := by rintro rfl; exact h (dvd_zero p)
  rw [left_eq p a m hp h]
  ext k
  simp [m0, Nat.ModEq]

/-- The number of Sylow `p`-subgroups satisfies the two conditions. -/
theorem sylow_left (G : Type*) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Sylow p G) ∈ left (Nat.card G) p := by
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  refine ⟨?_, card_sylow_modEq_one p G⟩
  have i := S.toSubgroup.card_mul_index
  have c : Nat.card S.toSubgroup = p ^ (Nat.card G).factorization p := S.card_eq_multiplicity
  rw [← c, ← i, Nat.mul_div_cancel_left _ Nat.card_pos]
  exact S.card_dvd_index

/-- If `p` divides the order once, the subgroups of order `p` are the Sylow `p`-subgroups; their number
satisfies the two conditions. -/
theorem prime_left {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : (Nat.card G).factorization p = 1) :
    (ofOrder G p).ncard = Nat.card (Sylow p G) ∧ (ofOrder G p).ncard ∈ left (Nat.card G) p := by
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  have e := (count_prime h S.toSubgroup ((of_order_prime h _).2 ⟨S, rfl⟩)).trans
    S.card_eq_index_normalizer.symm
  exact ⟨e, e ▸ sylow_left G p⟩

/-- The powers of the primes in the orders that occur here. -/
theorem powers : (12 : ℕ).factorization 2 = 2 ∧ (60 : ℕ).factorization 2 = 2 ∧
    (100 : ℕ).factorization 2 = 2 ∧ (24 : ℕ).factorization 2 = 3 ∧ (8 : ℕ).factorization 2 = 3 ∧
    (168 : ℕ).factorization 7 = 1 ∧ (30 : ℕ).factorization 5 = 1 ∧ (30 : ℕ).factorization 3 = 1 ∧
    (15 : ℕ).factorization 5 = 1 := by
  have key : ∀ n p k : ℕ, p.Prime → n ≠ 0 → p ^ k ∣ n → ¬ p ^ (k + 1) ∣ n → n.factorization p = k := by
    intro n p k hp hn a b
    rw [hp.pow_dvd_iff_le_factorization hn] at a b
    omega
  refine ⟨key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_,
    key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_, key _ _ _ ?_ ?_ ?_ ?_,
    key _ _ _ ?_ ?_ ?_ ?_⟩ <;> norm_num

/-! ### A place for each -/

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/in-this-one`. The answer is no: among the permutations
of three things the exchange `(0 1)` generates a Sylow `2`-subgroup `S`, the exchange `(0 2)` generates a
subgroup of order `2`, and this does not lie in `S`. In every finite group each subgroup whose order is a power
of `p` lies in some `gSg⁻¹`. -/
theorem in_this_one :
    (¬ ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G) (H : Subgroup G) (k : ℕ),
      Nat.card H = p ^ k → H ≤ S) ∧
    (∃ S : Sylow 2 (Perm (Fin 3)), (S : Subgroup (Perm (Fin 3))) = zpowers (swap 0 1) ∧
      Nat.card (zpowers (swap (0 : Fin 3) 2)) = 2 ∧ ¬ zpowers (swap (0 : Fin 3) 2) ≤ S) ∧
    ∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G) (H : Subgroup G) (k : ℕ),
      Nat.card H = p ^ k → ∃ g : G, H ≤ (S : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨m, -, S, hS⟩ := CutAndDivide.exchange 0 1 (by decide)
  obtain ⟨-, c, -⟩ := CutAndDivide.exchange 0 2 (by decide)
  have n : ¬ zpowers (swap (0 : Fin 3) 2) ≤ S := fun h => by
    have := h (mem_zpowers _)
    rw [hS, m] at this
    revert this; decide
  refine ⟨fun h => n (h _ 2 S _ 1 c), ⟨S, hS, c, n⟩, fun G _ _ p _ S H k hH => ?_⟩
  exact place _ H (IsPGroup.of_card hH) S.not_dvd_index

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/if-there-is-one`. The answer is yes, for every finite
group and every prime `p`. The explanation: an element of order `pᵏ` generates a subgroup of order `pᵏ`, this
lies in some `gSg⁻¹`, and each `gSg⁻¹` is a Sylow `p`-subgroup, so it is `S`. -/
theorem if_there_is_one (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G) :
    ((∀ T : Sylow p G, T = S) → ∀ (x : G) (k : ℕ), orderOf x = p ^ k → x ∈ S) ∧
    (∀ (x : G) (k : ℕ), orderOf x = p ^ k → Nat.card (zpowers x) = p ^ k ∧
      ∃ g : G, zpowers x ≤ (S : Subgroup G).map (MulAut.conj g).toMonoidHom) ∧
    ∀ g : G, ∃ T : Sylow p G, (T : Subgroup G) = (S : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  have a : ∀ (x : G) (k : ℕ), orderOf x = p ^ k → Nat.card (zpowers x) = p ^ k ∧
      ∃ g : G, zpowers x ≤ (S : Subgroup G).map (MulAut.conj g).toMonoidHom := fun x k h =>
    have c := (Nat.card_zpowers x).trans h
    ⟨c, place _ _ (IsPGroup.of_card c) S.not_dvd_index⟩
  have b : ∀ g : G, ∃ T : Sylow p G, (T : Subgroup G) = (S : Subgroup G).map (MulAut.conj g).toMonoidHom :=
    fun g => ⟨g • S, rfl⟩
  refine ⟨fun one x k h => ?_, a, b⟩
  obtain ⟨-, g, hg⟩ := a x k h
  obtain ⟨T, hT⟩ := b g
  rw [← hT, one T] at hg
  exact hg (mem_zpowers x)

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/when-a-place-is-sure`. The answer is yes, for every
group `G`, finite or not. The explanation: there are ten left cosets of `P`, the orbits of `H` on them have `1`,
`3` or `9` members, some orbit has one member, and a coset `gP` stays in its place under all of `H` exactly if
`H` lies in `gPg⁻¹`. An infinite group with such subgroups exists. -/
theorem when_a_place_is_sure :
    (∀ (G : Type*) [Group G] (P H : Subgroup G), P.index = 10 → Nat.card H = 9 →
      (∃ g : G, H ≤ P.map (MulAut.conj g).toMonoidHom) ∧
      Nat.card (G ⧸ P) = 10 ∧
      (∀ c : G ⧸ P, Nat.card (orbit H c) = 1 ∨ Nat.card (orbit H c) = 3 ∨ Nat.card (orbit H c) = 9) ∧
      (∃ c : G ⧸ P, Nat.card (orbit H c) = 1) ∧
      ∀ g : G, (∀ h ∈ H, ((h * g : G) : G ⧸ P) = g) ↔ H ≤ P.map (MulAut.conj g).toMonoidHom) ∧
    ∃ P H : Subgroup (Multiplicative ℤ × Multiplicative (ZMod 9)), P.index = 10 ∧ Nat.card H = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun G _ P H i c => ?_, (zpowers (Multiplicative.ofAdd 10)).prod ⊤, (⊥ : Subgroup _).prod ⊤, ?_, ?_⟩
  · have : P.FiniteIndex := ⟨by omega⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have hH : IsPGroup 3 H := IsPGroup.of_card (n := 2) (by rw [c]; rfl)
    have st : ∀ g : G, (∀ h ∈ H, ((h * g : G) : G ⧸ P) = g) ↔ H ≤ P.map (MulAut.conj g).toMonoidHom :=
      fun g => ⟨fun k h hh => (coset_stays P g h).1 (k h hh), fun k h hh => (coset_stays P g h).2 (k hh)⟩
    obtain ⟨g, hg⟩ := place P H hH (by rw [i]; norm_num)
    refine ⟨⟨g, hg⟩, i, fun x => ?_, ⟨(g : G ⧸ P), ?_⟩, st⟩
    · have d : Nat.card (orbit H x) ∣ 3 ^ 2 := by
        rw [Nat.card_coe_set_eq, ← index_stabilizer]
        exact (index_dvd_card _).trans (by rw [c]; norm_num)
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 d
      rw [e]
      interval_cases k <;> norm_num
    · have e : orbit H (g : G ⧸ P) = {(g : G ⧸ P)} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_orbit_self _, ?_⟩
        rintro _ ⟨h, rfl⟩
        exact (st g).2 hg h h.2
      rw [e]
      exact Nat.card_unique
  · rw [index_prod, index_top, mul_one]
    exact Int.index_zmultiples 10
  · rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, card_bot, card_top, one_mul]
    exact Nat.card_zmod 9

/-! ### The same order -/

/-- In every group of order `n` any two subgroups with four elements are isomorphic. -/
def Sure (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = n → ∀ A B : Subgroup G, Nat.card A = 4 → Nat.card B = 4 →
    Nonempty (A ≃* B)

/-- The identity, the reflections of the square in its two diagonals, and the half turn. -/
def diagonals : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 2 ∨ g = swap 1 3 ∨ g = swap 0 2 * swap 1 3}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
  inv_mem' := by rintro _ (rfl | rfl | rfl | rfl) <;> decide

instance : DecidablePred (· ∈ diagonals) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = swap 0 2 ∨ g = swap 1 3 ∨ g = swap 0 2 * swap 1 3))

/-- The four turns of the square: the powers of `(0 1 2 3)`. -/
abbrev turns : Subgroup (Perm (Fin 4)) := zpowers c[0, 1, 2, 3]

/-- If the full power of `2` in the order is `4`, any two subgroups of order `4` are conjugate, and so they are
isomorphic. -/
theorem four_conjugate {G : Type*} [Group G] (h0 : Nat.card G ≠ 0) (h : (Nat.card G).factorization 2 = 2)
    (A B : Subgroup G) (a : Nat.card A = 4) (b : Nat.card B = 4) :
    (∃ g : G, B = A.map (MulAut.conj g).toMonoidHom) ∧ Nonempty (A ≃* B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero h0
  let S : Sylow 2 G := Sylow.ofCard A (by rw [h, a]; rfl)
  let T : Sylow 2 G := Sylow.ofCard B (by rw [h, b]; rfl)
  obtain ⟨g, hg⟩ := exists_smul_eq G S T
  have e : B = A.map (MulAut.conj g).toMonoidHom := congrArg Sylow.toSubgroup hg.symm
  exact ⟨⟨g, e⟩, ⟨(A.equivMapOfInjective _ (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr e.symm)⟩⟩

/-- A group of order `4` in which every square is `e` is not cyclic. -/
theorem not_cyclic {G : Type*} [Group G] (A : Subgroup G) (c : Nat.card A = 4) (h : ∀ x ∈ A, x * x = 1) :
    ¬ IsCyclic A := fun ⟨g, hg⟩ => by
  have o := orderOf_eq_card_of_forall_mem_zpowers hg
  have d : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by
    rw [pow_two]; exact Subtype.ext (h g g.2))
  rw [o, c] at d
  revert d; decide

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/two-of-order-four`. One can be sure for `12`, `60` and
`100`, and not for `24` and `8`. The explanation: for the first three, in every group of this order any two
subgroups of order `4` are conjugate and isomorphic. Among the permutations of four things, and also in the
group of the eight symmetries of the square, there are a cyclic subgroup of order `4` and one that is not
cyclic. The full powers of `2` are `4`, `4`, `4`, `8` and `8`. -/
theorem two_of_order_four :
    (Sure 12 ∧ Sure 60 ∧ ¬ Sure 24 ∧ Sure 100 ∧ ¬ Sure 8) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 12 ∨ Nat.card G = 60 ∨ Nat.card G = 100 →
      ∀ A B : Subgroup G, Nat.card A = 4 → Nat.card B = 4 →
        (∃ g : G, B = A.map (MulAut.conj g).toMonoidHom) ∧ Nonempty (A ≃* B)) ∧
    (Nat.card (Perm (Fin 4)) = 24 ∧ Nat.card turns = 4 ∧ IsCyclic turns ∧
      (∀ x, x ∈ twoPairs ↔ x = 1 ∨ x = swap 0 1 ∨ x = swap 2 3 ∨ x = swap 0 1 * swap 2 3) ∧
      Nat.card twoPairs = 4 ∧ ¬ IsCyclic twoPairs) ∧
    (Nat.card square = 8 ∧ turns ≤ square ∧ diagonals ≤ square ∧ Nat.card diagonals = 4 ∧
      ¬ IsCyclic diagonals) ∧
    ((12 : ℕ).factorization 2 = 2 ∧ (60 : ℕ).factorization 2 = 2 ∧ (100 : ℕ).factorization 2 = 2 ∧
      (24 : ℕ).factorization 2 = 3 ∧ (8 : ℕ).factorization 2 = 3) := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := powers
  have main0 : ∀ (G : Type) [Group G], Nat.card G = 12 ∨ Nat.card G = 60 ∨ Nat.card G = 100 →
      ∀ A B : Subgroup G, Nat.card A = 4 → Nat.card B = 4 → Nonempty (A ≃* B) := fun G _ h A B a b =>
    (four_conjugate (by omega) (by rcases h with h | h | h <;> rw [h] <;> assumption) A B a b).2
  have c24 : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have cT : Nat.card turns = 4 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have cP : Nat.card twoPairs = 4 := count _ _ (by decide)
  have cD : Nat.card diagonals = 4 := count _ _ (by decide)
  have nP : ¬ IsCyclic twoPairs := not_cyclic _ cP (by decide)
  have nD : ¬ IsCyclic diagonals := not_cyclic _ cD (by decide)
  have tS : turns ≤ square := zpowers_le.2 (by decide)
  have dS : diagonals ≤ square := fun x hx => by revert x; decide
  refine ⟨⟨fun G _ h => main0 G (.inl h), fun G _ h => main0 G (.inr (.inl h)), fun h => ?_,
    fun G _ h => main0 G (.inr (.inr h)), fun h => ?_⟩, fun G _ h A B =>
      four_conjugate (by omega) (by rcases h with h | h | h <;> rw [h] <;> assumption) A B,
    ⟨c24, cT, inferInstance, fun _ => Iff.rfl, cP, nP⟩, ⟨card_square, tS, dS, cD, nD⟩, f1, f2, f3, f4, f5⟩
  · obtain ⟨e⟩ := h _ c24 turns twoPairs cT cP
    exact nP (e.isCyclic.1 inferInstance)
  · have i := subgroupOfEquivOfLe tS
    have j := subgroupOfEquivOfLe dS
    obtain ⟨e⟩ := h _ card_square (turns.subgroupOf square) (diagonals.subgroupOf square)
      ((Nat.card_congr i.toEquiv).trans cT) ((Nat.card_congr j.toEquiv).trans cD)
    exact nD (((i.symm.trans e).trans j).isCyclic.1 inferInstance)

/-! ### Who stays in place? -/

/-- The invertible matrices with three rows and columns and entries modulo `2` are `168`, and they have eight
subgroups of order `7`. -/
theorem matrices : Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧ (ofOrder (GL (Fin 3) (ZMod 2)) 7).ncard = 8 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have c : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
    rw [Matrix.card_GL_field, ZMod.card]; decide
  refine ⟨c, ?_⟩
  have f : (Nat.card (GL (Fin 3) (ZMod 2))).factorization 7 = 1 := by rw [c]; exact powers.2.2.2.2.2.1
  have l := (prime_left f).2
  rw [c, show 168 = 7 ^ 1 * 24 by norm_num, left_list 7 1 24 (by norm_num) (by norm_num),
    show (Nat.divisors 24).filter (· % 7 = 1 % 7) = {1, 8} by decide +kernel] at l
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at l
  refine l.resolve_left fun one => ?_
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.1 one
  let a : GL (Fin 3) (ZMod 2) := ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0],
    by decide +kernel, by decide +kernel⟩
  let b : GL (Fin 3) (ZMod 2) := ⟨!![0, 1, 0; 0, 0, 1; 1, 1, 0], !![1, 0, 1; 1, 0, 0; 0, 1, 0],
    by decide +kernel, by decide +kernel⟩
  have ha : zpowers a = T := by
    have : zpowers a ∈ ofOrder _ 7 := order_of_powers (by decide +kernel) (by decide +kernel)
    rwa [hT] at this
  have hb : zpowers b = T := by
    have : zpowers b ∈ ofOrder _ 7 := order_of_powers (by decide +kernel) (by decide +kernel)
    rwa [hT] at this
  have m : b ∈ zpowers a := by rw [ha, ← hb]; exact mem_zpowers b
  have k : b * a = a * b := by
    obtain ⟨n, hn⟩ := m
    rw [← hn]
    exact ((Commute.refl a).zpow_left n).eq
  revert k
  decide +kernel

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/eight-of-order-seven`. For every group `G` of order
`168` with exactly eight subgroups of order `7`, and each of them, `S`: the numbers are `21`, `48` and `6`. The
explanation: the eight are conjugate, two different ones share only `e`, an element of order `7` with
`gSg⁻¹ = S` generates `S`, and there is such a group. -/
theorem eight_of_order_seven :
    (∀ (G : Type*) [Group G] (S : Subgroup G), Nat.card G = 168 → (ofOrder G 7).ncard = 8 → Nat.card S = 7 →
      ({g : G | S.map (MulAut.conj g).toMonoidHom = S}.ncard = 21 ∧ {x : G | orderOf x = 7}.ncard = 48 ∧
        {x : G | orderOf x = 7 ∧ S.map (MulAut.conj x).toMonoidHom = S}.ncard = 6) ∧
      (∀ T : Subgroup G, Nat.card T = 7 → ∃ g : G, T = S.map (MulAut.conj g).toMonoidHom) ∧
      (∀ T R : Subgroup G, Nat.card T = 7 → Nat.card R = 7 → T ≠ R → T ⊓ R = ⊥) ∧
      ∀ x : G, orderOf x = 7 → S.map (MulAut.conj x).toMonoidHom = S → zpowers x = S) ∧
    ∃ (G : Type) (_ : Group G), Nat.card G = 168 ∧ (ofOrder G 7).ncard = 8 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨fun G _ S cG eight cS => ?_, _, _, matrices⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f : (Nat.card G).factorization 7 = 1 := by rw [cG]; exact powers.2.2.2.2.2.1
  obtain ⟨P, rfl⟩ := (of_order_prime f S).1 cS
  have own : ∀ x : G, orderOf x = 7 → P.toSubgroup.map (MulAut.conj x).toMonoidHom = P →
      zpowers x = P := fun x hx h => by
    have c : Nat.card (zpowers x) = 7 := (Nat.card_zpowers x).trans hx
    have q : IsPGroup 7 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [c, pow_one])
    have le : zpowers x ≤ normalizer (P : Set G) := zpowers_le.2 (BackInside.mem_norm.2 h)
    have : zpowers x ≤ P := by
      rw [← inf_eq_left, ← q.inf_normalizer_sylow P, inf_eq_left]
      exact le
    exact eq_of_le_of_card_ge this (by rw [c]; exact cS.le)
  refine ⟨⟨?_, ?_, ?_⟩, fun T hT => ?_, fun T R hT hR ne => ?_, own⟩
  · have e : {g : G | P.toSubgroup.map (MulAut.conj g).toMonoidHom = P} = normalizer (P : Set G) :=
      Set.ext fun g => BackInside.mem_norm.symm
    have i := (normalizer (P : Set G)).card_mul_index
    have j : 8 = (normalizer (P : Set G)).index := eight.symm.trans (count_prime f P.toSubgroup cS)
    rw [← j, cG] at i
    rw [e]
    change Nat.card (normalizer (P : Set G)) = 21
    omega
  · rw [elements_of_order, eight]
  · have e : {x : G | orderOf x = 7 ∧ P.toSubgroup.map (MulAut.conj x).toMonoidHom = P} =
        (P : Set G) \ {1} := by
      ext x
      constructor
      · rintro ⟨o, h⟩
        refine ⟨(own x o h).le (mem_zpowers x), ?_⟩
        rintro rfl
        rw [orderOf_one] at o
        omega
      · rintro ⟨hx, n⟩
        refine ⟨?_, BackInside.mem_norm.1 (le_normalizer hx)⟩
        have d : orderOf x ∣ 7 := cS ▸ P.toSubgroup.orderOf_dvd_natCard hx
        exact ((Nat.dvd_prime (by norm_num)).1 d).resolve_left fun h => n (orderOf_eq_one_iff.1 h)
    have c : (P : Set G).ncard = 7 := cS
    rw [e, Set.ncard_sdiff_singleton_of_mem (one_mem P), c]
  · obtain ⟨Q, rfl⟩ := (of_order_prime f T).1 hT
    obtain ⟨g, rfl⟩ := exists_smul_eq G P Q
    exact ⟨g, rfl⟩
  · by_contra h
    have d : Nat.card (T ⊓ R : Subgroup G) ∣ 7 := hT ▸ card_dvd_of_le inf_le_left
    have c := ((Nat.dvd_prime (by norm_num)).1 d).resolve_left fun k => h (card_eq_one.1 k)
    have a := eq_of_le_of_card_ge (inf_le_left : T ⊓ R ≤ T) (by rw [c, hT])
    have b := eq_of_le_of_card_ge (inf_le_right : T ⊓ R ≤ R) (by rw [c, hR])
    exact ne (a.symm.trans b)

/-! ### What the conditions leave -/

/-- What is left for the order `30` and the prime `5`. -/
theorem left_thirty : left 30 5 = {1, 6} := by
  rw [show 30 = 5 ^ 1 * 6 by norm_num, left_list 5 1 6 (by norm_num) (by norm_num),
    show (Nat.divisors 6).filter (· % 5 = 1 % 5) = {1, 6} by decide +kernel]
  simp

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/only-one-left`. The two conditions leave only `1` for
`35` and `7`, for `45` and `3`, and for `28` and `7`. For `30` and `5` they leave `1` and `6`, and for `12` and
`3` they leave `1` and `4`. In every finite group the number of Sylow `p`-subgroups is among those that are
left. The divisors and the remainders of the explanation are proved too. -/
theorem only_one_left :
    (left 35 7 = {1} ∧ left 45 3 = {1} ∧ left 30 5 = {1, 6} ∧ left 12 3 = {1, 4} ∧ left 28 7 = {1}) ∧
    (left 30 5 ≠ {1} ∧ left 12 3 ≠ {1}) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      Nat.card (Sylow p G) ∈ left (Nat.card G) p) ∧
    (35 = 7 ^ 1 * 5 ∧ 45 = 3 ^ 2 * 5 ∧ 30 = 5 ^ 1 * 6 ∧ 12 = 3 ^ 1 * 4 ∧ 28 = 7 ^ 1 * 4 ∧
      Nat.divisors 5 = {1, 5} ∧ Nat.divisors 4 = {1, 2, 4} ∧
      5 % 7 ≠ 1 ∧ 5 % 3 = 2 ∧ 2 % 7 ≠ 1 ∧ 4 % 7 ≠ 1 ∧ 6 % 5 = 1 ∧ 4 % 3 = 1) := by
  have a : left 12 3 = {1, 4} := by
    rw [show 12 = 3 ^ 1 * 4 by norm_num, left_list 3 1 4 (by norm_num) (by norm_num),
      show (Nat.divisors 4).filter (· % 3 = 1 % 3) = {1, 4} by decide +kernel]
    simp
  refine ⟨⟨?_, ?_, left_thirty, a, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun G _ _ p _ => sylow_left G p,
    by decide +kernel⟩
  · rw [show 35 = 7 ^ 1 * 5 by norm_num, left_list 7 1 5 (by norm_num) (by norm_num),
      show (Nat.divisors 5).filter (· % 7 = 1 % 7) = {1} by decide +kernel]
    simp
  · rw [show 45 = 3 ^ 2 * 5 by norm_num, left_list 3 2 5 (by norm_num) (by norm_num),
      show (Nat.divisors 5).filter (· % 3 = 1 % 3) = {1} by decide +kernel]
    simp
  · rw [show 28 = 7 ^ 1 * 4 by norm_num, left_list 7 1 4 (by norm_num) (by norm_num),
      show (Nat.divisors 4).filter (· % 7 = 1 % 7) = {1} by decide +kernel]
    simp
  · have : 6 ∈ left 30 5 := by rw [left_thirty]; simp
    rw [h] at this
    simp at this
  · have : 4 ∈ left 12 3 := by rw [a]; simp
    rw [h] at this
    simp at this

/-- A group of order `15` has only one subgroup of order `5`. -/
theorem fifteen (G : Type*) [Group G] (h : Nat.card G = 15) : (ofOrder G 5).ncard = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have l := (prime_left (G := G) (p := 5) (by rw [h]; exact powers.2.2.2.2.2.2.2.2)).2
  rw [h, show 15 = 5 ^ 1 * 3 by norm_num, left_list 5 1 3 (by norm_num) (by norm_num),
    show (Nat.divisors 3).filter (· % 5 = 1 % 5) = {1} by decide +kernel] at l
  simpa using l

/-- If `T` is normal of order `3` and `P` has order `5` in a group of order `30`, the products form a normal
subgroup of order `15` and index `2`, and every element of order `5` lies in it. -/
theorem products {G : Type*} [Group G] (h : Nat.card G = 30) (T P : Subgroup G) (n : T.Normal)
    (cT : Nat.card T = 3) (cP : Nat.card P = 5) :
    ∃ K : Subgroup G, (∀ g : G, g ∈ K ↔ ∃ t ∈ T, ∃ x ∈ P, t * x = g) ∧ Nat.card K = 15 ∧ K.index = 2 ∧
      K.Normal ∧ ∀ x : G, orderOf x = 5 → x ∈ K := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have e : ((T ⊔ P : Subgroup G) : Set G) = (T : Set G) * (P : Set G) := normal_mul T P
  have c : Nat.card (T ⊔ P : Subgroup G) = 15 := by
    have a : 3 ∣ Nat.card (T ⊔ P : Subgroup G) := cT ▸ card_dvd_of_le le_sup_left
    have b : 5 ∣ Nat.card (T ⊔ P : Subgroup G) := cP ▸ card_dvd_of_le le_sup_right
    have le : Nat.card (T ⊔ P : Subgroup G) ≤ 3 * 5 := by
      have := Set.natCard_mul_le (s := (T : Set G)) (t := (P : Set G))
      rw [← e] at this
      exact this.trans (Nat.mul_le_mul cT.le cP.le)
    have := Nat.card_pos (α := (T ⊔ P : Subgroup G))
    omega
  have i : (T ⊔ P).index = 2 := by
    have := (T ⊔ P).card_mul_index
    rw [c, h] at this
    omega
  refine ⟨T ⊔ P, fun g => ?_, c, i, normal_of_index_eq_two i, fun x hx => ?_⟩
  · rw [← SetLike.mem_coe, e, Set.mem_mul]
    rfl
  · have y : (x ^ 2) ^ 3 = x := by
      rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_succ, ← hx, pow_orderOf_eq_one, one_mul]
    rw [← y]
    exact pow_mem (sq_mem_of_index_two i x) 3

/-- The counts in a group of order `30`. -/
theorem counts {G : Type*} [Group G] (h : Nat.card G = 30) :
    {x : G | orderOf x = 5}.ncard = (ofOrder G 5).ncard * 4 ∧
    {x : G | orderOf x = 3}.ncard = (ofOrder G 3).ncard * 2 ∧
    ((ofOrder G 3).ncard = 1 ∨ (ofOrder G 3).ncard = 10) ∧
    ¬ ((ofOrder G 5).ncard = 6 ∧ (ofOrder G 3).ncard = 10) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have a := elements_of_order (G := G) 5
  have b := elements_of_order (G := G) 3
  refine ⟨a, b, ?_, fun ⟨s, t⟩ => ?_⟩
  · have l := (prime_left (G := G) (p := 3) (by rw [h]; exact powers.2.2.2.2.2.2.2.1)).2
    rw [h, show 30 = 3 ^ 1 * 10 by norm_num, left_list 3 1 10 (by norm_num) (by norm_num),
      show (Nat.divisors 10).filter (· % 3 = 1 % 3) = {1, 10} by decide +kernel, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton] at l
    exact l
  · have d : Disjoint {x : G | orderOf x = 5} {x : G | orderOf x = 3} :=
      Set.disjoint_left.2 fun x (hx : orderOf x = 5) (hy : orderOf x = 3) => by omega
    have u := Set.ncard_union_eq d
    have v := Set.ncard_le_card ({x : G | orderOf x = 5} ∪ {x : G | orderOf x = 3})
    rw [s] at a
    rw [t] at b
    omega

/-- A subgroup that is the only one of order `3` is normal. -/
theorem alone_normal {G : Type*} [Group G] (T : Subgroup G) (h : ofOrder G 3 = {T}) : T.Normal := by
  have m : ∀ R : Subgroup G, Nat.card R = 3 ↔ R = T := fun R => by
    change R ∈ ofOrder G 3 ↔ _
    rw [h]; rfl
  refine normalizer_eq_top_iff.1 ((eq_top_iff' _).2 fun g => BackInside.mem_norm.2 ((m _).1 ?_))
  rw [card_map_of_injective (MulAut.conj g).injective]
  exact (m T).2 rfl

/-- A group of order `30` has only one subgroup of order `5`. -/
theorem thirty {G : Type*} [Group G] (h : Nat.card G = 30) : (ofOrder G 5).ncard = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨-, -, c, d⟩ := counts h
  have l := (prime_left (G := G) (p := 5) (by rw [h]; exact powers.2.2.2.2.2.2.1)).2
  rw [h, left_thirty] at l
  refine l.resolve_right fun six => ?_
  have six : (ofOrder G 5).ncard = 6 := six
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.1 (c.resolve_right fun t => d ⟨six, t⟩)
  obtain ⟨P, hP⟩ := Set.nonempty_of_ncard_ne_zero (s := ofOrder G 5) (by omega)
  have cT : T ∈ ofOrder G 3 := by rw [hT]; rfl
  obtain ⟨K, -, cK, -, -, all⟩ := products h T P (alone_normal T hT) cT hP
  have e : {Q : Subgroup G | Q ≤ K ∧ Nat.card Q = 5} = ofOrder G 5 := by
    refine Set.ext fun Q => ⟨fun q => q.2, fun q => ⟨fun x hx => ?_, q⟩⟩
    have q : Nat.card Q = 5 := q
    rcases (Nat.dvd_prime Nat.prime_five).1 (q ▸ Q.orderOf_dvd_natCard hx) with o | o
    · rw [orderOf_eq_one_iff.1 o]; exact one_mem _
    · exact all x o
  have := BackInside.inside_count K 5
  rw [e, fifteen K cK] at this
  omega

/-- Drill `dev.grp.sylow.conjugacy.conjugate-and-counted/left-but-not-there`. The two conditions leave `1` and
`6` for the order `30` and the prime `5`, but every group of order `30` has exactly one subgroup of order `5`.
The explanation: six would have `24` elements of order `5`; there are one or ten subgroups of order `3`, and ten
would have `20` elements of order `3`, which is too many. A subgroup `T` of order `3` that is the only one is
normal. If `T` is normal of order `3` and `P` has order `5`, the products `tx` with `t` in `T` and `x` in `P`
form a normal subgroup of order `15` and index `2` that contains every element of order `5`. A group of order
`15` has only one subgroup of order `5`. -/
theorem left_but_not_there :
    left 30 5 = {1, 6} ∧
    (∀ (G : Type*) [Group G], Nat.card G = 30 → (ofOrder G 5).ncard = 1 ∧ (ofOrder G 5).ncard ≠ 6) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 30 →
      {x : G | orderOf x = 5}.ncard = (ofOrder G 5).ncard * 4 ∧
      {x : G | orderOf x = 3}.ncard = (ofOrder G 3).ncard * 2 ∧
      ((ofOrder G 3).ncard = 1 ∨ (ofOrder G 3).ncard = 10) ∧
      ¬ ((ofOrder G 5).ncard = 6 ∧ (ofOrder G 3).ncard = 10) ∧
      (∀ T : Subgroup G, ofOrder G 3 = {T} → T.Normal) ∧
      ∀ T P : Subgroup G, T.Normal → Nat.card T = 3 → Nat.card P = 5 →
        ∃ K : Subgroup G, (∀ g : G, g ∈ K ↔ ∃ t ∈ T, ∃ x ∈ P, t * x = g) ∧ Nat.card K = 15 ∧ K.index = 2 ∧
          K.Normal ∧ ∀ x : G, orderOf x = 5 → x ∈ K) ∧
    (6 * 4 = 24 ∧ 10 * 2 = 20 ∧ 30 < 24 + 20) ∧
    ∀ (G : Type*) [Group G], Nat.card G = 15 → (ofOrder G 5).ncard = 1 := by
  refine ⟨left_thirty, fun G _ h => ?_, fun G _ h => ?_, by norm_num, fun G _ h => fifteen G h⟩
  · rw [thirty h]; norm_num
  · obtain ⟨a, b, c, d⟩ := counts h
    exact ⟨a, b, c, d, fun T => alone_normal T, fun T P => products h T P⟩

end Arche.Drills.Items.ConjugateAndCounted
