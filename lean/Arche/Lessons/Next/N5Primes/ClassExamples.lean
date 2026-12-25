import Arche.Lessons.Next.N5Primes.Classes
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Last digits of primes, and remainders modulo eight

What `Classes.primes_outside` gives in examples: the last digits, the moduli `3`, `4`, `6` where a
single class is left, the remainders modulo `8`, and primes that are not squares modulo `q`.
-/

namespace Arche.Lessons.Next.N5Primes.ClassExamples
open Classes

/-! ### The four last digits of primes -/

/-- The class of `3` modulo `10`, with inverse `7`. -/
def three : (ZMod 10)ˣ := ⟨3, 7, by decide, by decide⟩
/-- The class of `7` modulo `10`. -/
def seven : (ZMod 10)ˣ := ⟨7, 3, by decide, by decide⟩
/-- The class of `9` modulo `10`, its own inverse. -/
def nine : (ZMod 10)ˣ := ⟨9, 9, by decide, by decide⟩

/-- The four units modulo `10`, as powers of `3`. -/
lemma units_ten : ∀ u : (ZMod 10)ˣ, u = 1 ∨ u = three ∨ u = nine ∨ u = seven := by decide

/-- A prime other than `2` and `5` ends in `1`, `3`, `7` or `9`. -/
lemma ending {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have a : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have b : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h).symm
  omega

/-- A subgroup that contains `3` or `7` is the whole group. -/
lemma top_of_generator {H : Subgroup (ZMod 10)ˣ} (h : three ∈ H ∨ seven ∈ H) : H = ⊤ := by
  have h3 : three ∈ H := by
    rcases h with h | h
    · exact h
    · exact (show seven ^ 3 = three by decide) ▸ H.pow_mem h 3
  refine (Subgroup.eq_top_iff' H).mpr fun u => ?_
  rcases units_ten u with rfl | rfl | rfl | rfl
  · exact H.one_mem
  · exact h3
  · exact (show three ^ 2 = nine by decide) ▸ H.pow_mem h3 2
  · exact (show three ^ 3 = seven by decide) ▸ H.pow_mem h3 3

/-- The proper subgroups of the units modulo `10` are `{1}` and `{1, 9}`. -/
lemma proper_ten (H : Subgroup (ZMod 10)ˣ) :
    H ≠ ⊤ ↔ (H : Set (ZMod 10)ˣ) = {1} ∨ (H : Set (ZMod 10)ˣ) = {1, nine} := by
  constructor
  · intro hH
    have h3 : three ∉ H := fun h => hH (top_of_generator (.inl h))
    have h7 : seven ∉ H := fun h => hH (top_of_generator (.inr h))
    by_cases h9 : nine ∈ H
    · right
      ext u
      rcases units_ten u with rfl | rfl | rfl | rfl
      · simp
      · simpa [h3] using (by decide : ¬ (three = 1 ∨ three = nine))
      · simp [h9]
      · simpa [h7] using (by decide : ¬ (seven = 1 ∨ seven = nine))
    · left
      ext u
      rcases units_ten u with rfl | rfl | rfl | rfl
      · simp
      · simpa [h3] using (by decide : three ≠ 1)
      · simpa [h9] using (by decide : nine ≠ 1)
      · simpa [h7] using (by decide : seven ≠ 1)
  · rintro h rfl
    have h3 : three ∈ ((⊤ : Subgroup (ZMod 10)ˣ) : Set (ZMod 10)ˣ) := Subgroup.mem_top _
    rcases h with h | h <;> rw [h] at h3 <;> revert h3
    · exact (by decide : ¬ three = 1)
    · exact (by decide : ¬ (three = 1 ∨ three = nine))

/-- Two numbers with one class have one remainder. -/
lemma mod_eq {m a p : ℕ} (h : ((a : ℕ) : ZMod m) = p) : p % m = a % m :=
  ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm

/-- `H = {1, 9}`: infinitely many primes end in `3` or in `7`. -/
lemma three_or_seven : {p : ℕ | p.Prime ∧ (p % 10 = 3 ∨ p % 10 = 7)}.Infinite := by
  have hH : Subgroup.zpowers nine ≠ ⊤ := by
    intro e
    have : three ∈ Subgroup.zpowers nine := e ▸ Subgroup.mem_top _
    rw [mem_zpowers_iff_mem_range_orderOf, show orderOf nine = 2 from
      orderOf_eq_prime (by decide) (by decide)] at this
    revert this; decide
  refine ((primes_outside 10).1 _ hH).mono ?_
  rintro p ⟨hp, u, hu, huH⟩
  refine ⟨hp, ?_⟩
  rcases units_ten u with rfl | rfl | rfl | rfl
  · exact absurd (Subgroup.one_mem _) huH
  · exact .inl (mod_eq (a := 3) hu)
  · exact absurd (Subgroup.mem_zpowers _) huH
  · exact .inr (mod_eq (a := 7) hu)

/-! ### When a single class is left -/

/-- A proper subgroup of a finite group has at most half of the elements. -/
lemma card_half {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : H ≠ ⊤) :
    2 * Nat.card H ≤ Nat.card G := by
  have two : 2 ≤ H.index := by
    have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.mp h)
    omega
  calc 2 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ two
    _ = Nat.card G := by rw [mul_comm, H.card_mul_index]

/-- At least half of the classes lie outside a proper subgroup of the units. -/
lemma outside_half {m : ℕ} [NeZero m] {H : Subgroup (ZMod m)ˣ} (hH : H ≠ ⊤) :
    m.totient ≤ 2 * {u : (ZMod m)ˣ | u ∉ H}.ncard := by
  have c := Set.ncard_add_ncard_compl (H : Set (ZMod m)ˣ)
  have e : (H : Set (ZMod m)ˣ).ncard = Nat.card H := (Nat.card_coe_set_eq _).symm
  have t : Nat.card (ZMod m)ˣ = m.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have h := card_half hH
  change _ + {u : (ZMod m)ˣ | u ∉ H}.ncard = _ at c
  omega

/-- The numbers with `φ(m) = 2` are `3`, `4` and `6`: a prime power that divides `m` is
`1`, `2`, `3` or `4`, so `m` divides `12`. -/
lemma totient_two {m : ℕ} (h : m.totient = 2) : m = 3 ∨ m = 4 ∨ m = 6 := by
  have d : m ∣ 12 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have t := Nat.totient_dvd_of_dvd hd
    rw [h, Nat.totient_prime_pow hp hk] at t
    have t1 : p - 1 ≤ 2 := Nat.le_of_dvd two_pos ((dvd_mul_left _ _).trans t)
    have t2 : p ^ (k - 1) * (p - 1) ≤ 2 := Nat.le_of_dvd two_pos t
    have := hp.two_le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at t2
    have lt : j < 2 ^ j := Nat.lt_two_pow_self
    obtain rfl | rfl : p = 2 ∨ p = 3 := by omega
    · have : j < 2 := by
        by_contra hj
        have := Nat.pow_le_pow_right two_pos (show 2 ≤ j by omega)
        omega
      interval_cases j <;> decide
    · have : j < 1 := by
        by_contra hj
        have := Nat.pow_le_pow_right three_pos (show 1 ≤ j by omega)
        omega
      interval_cases j; decide
  have le := Nat.le_of_dvd (by norm_num) d
  interval_cases m <;> revert h d <;> decide

/-- If the units modulo `m` are `1` and the class of `a`, then infinitely many primes have
the remainder `a`. -/
lemma single {m a : ℕ} [NeZero m] (g : (ZMod m)ˣ) (hg : (g : ZMod m) = a) (ne : g ≠ 1)
    (all : ∀ u : (ZMod m)ˣ, u = 1 ∨ u = g) : {p : ℕ | p.Prime ∧ p % m = a % m}.Infinite := by
  have hH : (⊥ : Subgroup (ZMod m)ˣ) ≠ ⊤ := by
    intro e
    exact ne (Subgroup.mem_bot.mp (e ▸ Subgroup.mem_top g))
  refine ((primes_outside m).1 _ hH).mono ?_
  rintro p ⟨hp, u, hu, huH⟩
  rcases all u with rfl | rfl
  · exact absurd (Subgroup.one_mem _) huH
  · exact ⟨hp, mod_eq (hg.symm.trans hu)⟩

/-- Infinitely many primes are not `1` modulo `m`, for `m ≥ 3`. The class of `-1` is a unit
different from `1`, so `{1}` is a proper subgroup. -/
lemma not_one {m : ℕ} (hm : 3 ≤ m) : {p : ℕ | p.Prime ∧ ¬ p ≡ 1 [MOD m]}.Infinite := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (2 < m) := ⟨hm⟩
  have hH : (⊥ : Subgroup (ZMod m)ˣ) ≠ ⊤ := by
    intro e
    have h : (-1 : (ZMod m)ˣ) = 1 := Subgroup.mem_bot.mp (e ▸ Subgroup.mem_top _)
    exact ZMod.neg_one_ne_one (by simpa using congrArg Units.val h)
  refine ((primes_outside m).1 _ hH).mono ?_
  rintro p ⟨hp, u, hu, huH⟩
  refine ⟨hp, fun h => huH (Subgroup.mem_bot.mpr (Units.ext ?_))⟩
  rw [hu, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_one, Units.val_one]

/-- Certifies `nt.spread.eg-endings`, without the counts below one million.
The group: the endings of primes, the powers of `3`, the proper subgroups.
What the theorem gives: for `{1, 9}`, for `{1}`, that the first is more, that `3` or `7` occurs
infinitely often, and that each of the two generates. What is true: Dirichlet's theorem for the
four endings. When a single class is left: the bound by one half, the moduli `3`, `4`, `6`, and
what the theorem gives there. -/
theorem endings :
    -- The group.
    ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
        p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9) ∧
      (3 ^ 1 % 10 = 3 ∧ 3 ^ 2 % 10 = 9 ∧ 3 ^ 3 % 10 = 7 ∧ 3 ^ 4 % 10 = 1) ∧
      ((three : ZMod 10) = 3 ∧ (seven : ZMod 10) = 7 ∧ (nine : ZMod 10) = 9) ∧
      Nat.card (ZMod 10)ˣ = 4 ∧
      (∀ u : (ZMod 10)ˣ, u ∈ Subgroup.zpowers three) ∧
      (∀ H : Subgroup (ZMod 10)ˣ,
        H ≠ ⊤ ↔ (H : Set (ZMod 10)ˣ) = {1} ∨ (H : Set (ZMod 10)ˣ) = {1, nine}) ∧
      (∃ H : Subgroup (ZMod 10)ˣ, (H : Set (ZMod 10)ˣ) = {1, nine})) ∧
    -- What the theorem gives.
    ({p : ℕ | p.Prime ∧ (p % 10 = 3 ∨ p % 10 = 7)}.Infinite ∧
      {p : ℕ | p.Prime ∧ p % 10 ≠ 1}.Infinite ∧
      {p : ℕ | p.Prime ∧ (p % 10 = 3 ∨ p % 10 = 7)} ⊂ {p : ℕ | p.Prime ∧ p % 10 ≠ 1} ∧
      ({p : ℕ | p.Prime ∧ p % 10 = 3}.Infinite ∨ {p : ℕ | p.Prime ∧ p % 10 = 7}.Infinite) ∧
      Subgroup.closure {three} = ⊤ ∧ Subgroup.closure {seven} = ⊤) ∧
    -- What is true.
    (∀ a ∈ ({1, 3, 7, 9} : Finset ℕ), {p : ℕ | p.Prime ∧ p % 10 = a}.Infinite) ∧
    -- When a single class is left.
    ((∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → 2 * Nat.card H ≤ Nat.card G) ∧
      (∀ (m : ℕ) [NeZero m] (H : Subgroup (ZMod m)ˣ), H ≠ ⊤ →
        m.totient ≤ 2 * {u : (ZMod m)ˣ | u ∉ H}.ncard) ∧
      (∀ (m : ℕ) [NeZero m], (∃ H : Subgroup (ZMod m)ˣ, {u : (ZMod m)ˣ | u ∉ H}.ncard = 1) ↔
        m.totient = 2) ∧
      (∀ m : ℕ, m.totient = 2 ↔ m = 3 ∨ m = 4 ∨ m = 6) ∧
      {p : ℕ | p.Prime ∧ p % 3 = 2}.Infinite ∧ {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite ∧
      {p : ℕ | p.Prime ∧ p % 6 = 5}.Infinite) := by
  refine ⟨⟨fun p => ending, by decide, ⟨rfl, rfl, rfl⟩, ?_, ?_, proper_ten, ?_⟩,
    ⟨three_or_seven, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨fun G _ _ H => card_half, fun m _ H => outside_half,
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · intro u
    rw [top_of_generator (.inl (Subgroup.mem_zpowers three))]
    exact Subgroup.mem_top u
  · refine ⟨Subgroup.zpowers nine, ?_⟩
    ext u
    rw [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, show orderOf nine = 2 from
      orderOf_eq_prime (by decide) (by decide)]
    revert u; decide
  · refine (not_one (m := 10) (by norm_num)).mono ?_
    rintro p ⟨hp, h⟩
    exact ⟨hp, fun e => h e⟩
  · refine ⟨fun p ⟨hp, h⟩ => ⟨hp, by omega⟩, fun h => ?_⟩
    have := (h (show (19 : ℕ) ∈ _ from ⟨by norm_num, by norm_num⟩)).2
    omega
  · -- One of two sets with an infinite union is infinite.
    rw [← Set.infinite_union]
    refine three_or_seven.mono ?_
    rintro p ⟨hp, h | h⟩
    exacts [.inl ⟨hp, h⟩, .inr ⟨hp, h⟩]
  · exact top_of_generator (.inl (Subgroup.subset_closure rfl))
  · exact top_of_generator (.inr (Subgroup.subset_closure rfl))
  · -- Dirichlet's theorem.
    intro a ha
    have h : a.Coprime 10 ∧ a % 10 = a := by revert a; decide
    refine (Nat.infinite_setOfPred_prime_and_modEq (q := 10) (by norm_num) h.1).mono ?_
    rintro p ⟨hp, e⟩
    exact ⟨hp, Eq.trans e h.2⟩
  · intro m _
    constructor
    · rintro ⟨H, h1⟩
      have hH : H ≠ ⊤ := by
        rintro rfl
        simp at h1
      have le := outside_half hH
      -- `φ(m)` is not `1`, since the trivial group has no proper subgroup.
      have card : Nat.card (ZMod m)ˣ = m.totient := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      have half := card_half hH
      have pos : 0 < Nat.card H := Nat.card_pos
      omega
    · intro h
      refine ⟨⊥, ?_⟩
      have c := Set.ncard_add_ncard_compl ({1} : Set (ZMod m)ˣ)
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, h] at c
      have e : {u : (ZMod m)ˣ | u ∉ (⊥ : Subgroup (ZMod m)ˣ)} = ({1} : Set (ZMod m)ˣ)ᶜ := by
        ext u; simp
      rw [e]; omega
  · refine fun m => ⟨totient_two, ?_⟩
    rintro (rfl | rfl | rfl) <;> decide
  · exact single (m := 3) (a := 2) (-1) (by decide) (by decide) (by decide)
  · exact single (m := 4) (a := 3) (-1) (by decide) (by decide) (by decide)
  · exact single (m := 6) (a := 5) (-1) (by decide) (by decide) (by decide)

/-! ### Remainders modulo eight -/

/-- Step 1. The squares of the units modulo `8` are `1`, so one class together with `1` is a
subgroup with at most two elements. By part (b) one class is not enough. -/
lemma two_of_three : ∃ a ∈ ({3, 5, 7} : Finset ℕ), ∃ b ∈ ({3, 5, 7} : Finset ℕ), a ≠ b ∧
    {p : ℕ | p.Prime ∧ p % 8 = a}.Infinite ∧ {p : ℕ | p.Prime ∧ p % 8 = b}.Infinite := by
  by_contra! none
  have val : ∀ u : (ZMod 8)ˣ, u ≠ 1 → (u : ZMod 8).val ∈ ({3, 5, 7} : Finset ℕ) := by decide
  have sq : ∀ u : (ZMod 8)ˣ, u * u = 1 := by decide
  -- All classes with infinitely many primes lie in `{1, g}` for one class `g`.
  obtain ⟨g, hg⟩ : ∃ g : (ZMod 8)ˣ, ∀ u : (ZMod 8)ˣ,
      {p : ℕ | p.Prime ∧ (p : ZMod 8) = u}.Infinite → u = 1 ∨ u = g := by
    have rem (u : (ZMod 8)ˣ) (h : {p : ℕ | p.Prime ∧ (p : ZMod 8) = u}.Infinite) :
        {p : ℕ | p.Prime ∧ p % 8 = (u : ZMod 8).val}.Infinite := by
      refine h.mono ?_
      rintro p ⟨hp, e⟩
      exact ⟨hp, by rw [← e, ZMod.val_natCast]⟩
    by_cases ex : ∃ g : (ZMod 8)ˣ, g ≠ 1 ∧ {p : ℕ | p.Prime ∧ (p : ZMod 8) = g}.Infinite
    · obtain ⟨g, g1, hg⟩ := ex
      refine ⟨g, fun u hu => or_iff_not_imp_left.mpr fun u1 => ?_⟩
      by_contra ne
      exact rem g hg (none _ (val u u1) _ (val g g1)
        (fun e => ne (Units.ext (ZMod.val_injective 8 e))) (rem u hu))
    · push Not at ex
      exact ⟨1, fun u hu => .inl (by_contra fun u1 => hu (ex u u1))⟩
  -- The subgroup `{1, g}`.
  let K : Subgroup (ZMod 8)ˣ :=
    { carrier := {1, g}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact .inl (one_mul 1)
        · exact .inr (one_mul _)
        · exact .inr (mul_one _)
        · exact .inl (sq _)
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact .inl inv_one
        · exact .inr (inv_eq_of_mul_eq_one_left (sq _)) }
  have top : K = ⊤ := by
    rw [eq_top_iff, ← (primes_outside 8).2, Subgroup.closure_le]
    exact fun u hu => hg u hu
  -- But the group has four elements.
  have four : Nat.card (ZMod 8)ˣ = 4 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have le : Nat.card K ≤ 2 := by
    rw [show Nat.card K = ({1, g} : Set (ZMod 8)ˣ).ncard from Nat.card_coe_set_eq _]
    exact (Set.ncard_insert_le 1 {g}).trans (by rw [Set.ncard_singleton])
  rw [top, Subgroup.card_top, four] at le
  omega

/-- Step 3. The squares of units are a subgroup. The units `1` and `-1` have the same square, so
squaring is not injective, therefore not surjective, and the subgroup is proper. -/
lemma not_square {q : ℕ} (hq : q.Prime) (odd : Odd q) :
    {p : ℕ | p.Prime ∧ ¬ ∃ x : ℤ, (p : ℤ) ≡ x ^ 2 [ZMOD q]}.Infinite := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  -- The subgroup `H` of the squares of units.
  let H : Subgroup (ZMod q)ˣ :=
    { carrier := {u | ∃ v, u = v ^ 2}
      one_mem' := ⟨1, (one_pow 2).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, (mul_pow a b 2).symm⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, (inv_pow a 2).symm⟩ }
  -- A square of a class that is a unit is the square of a unit.
  have mem (u : (ZMod q)ˣ) (y : ZMod q) (h : (u : ZMod q) = y ^ 2) : u ∈ H := by
    have y0 : y ≠ 0 := by
      rintro rfl
      simp at h
    exact ⟨Units.mk0 y y0, Units.ext (by simpa using h)⟩
  have hH : H ≠ ⊤ := by
    intro top
    have surjective : Function.Surjective fun v : (ZMod q)ˣ => v ^ 2 := fun u => by
      obtain ⟨v, hv⟩ : u ∈ H := top ▸ Subgroup.mem_top u
      exact ⟨v, hv.symm⟩
    -- On a finite set squaring would then be injective.
    have injective := Finite.injective_iff_surjective.mpr surjective
    have same : (1 : (ZMod q)ˣ) = -1 := injective (by simp)
    have : Fact (2 < q) := ⟨by have := hq.two_le; have := odd.pos; grind⟩
    exact ZMod.neg_one_ne_one (n := q) (by simpa using (congrArg Units.val same).symm)
  refine ((primes_outside q).1 H hH).mono ?_
  rintro p ⟨hp, u, hu, huH⟩
  refine ⟨hp, fun ⟨x, hx⟩ => huH (mem u x ?_)⟩
  have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hx
  push_cast at this
  rw [hu, this]

/-- Certifies `x.nt.spread.eight.solution`, from `Classes.primes_outside` alone:
(a) at least two of the remainders `3`, `5`, `7` modulo `8` occur for infinitely many primes;
(b) for `m ≥ 3` infinitely many primes are not `1` modulo `m`; (c) for an odd prime `q` infinitely
many primes are not congruent to a square modulo `q`. -/
theorem remainders_eight :
    (∃ a ∈ ({3, 5, 7} : Finset ℕ), ∃ b ∈ ({3, 5, 7} : Finset ℕ), a ≠ b ∧
      {p : ℕ | p.Prime ∧ p % 8 = a}.Infinite ∧ {p : ℕ | p.Prime ∧ p % 8 = b}.Infinite) ∧
    (∀ m : ℕ, 3 ≤ m → {p : ℕ | p.Prime ∧ ¬ p ≡ 1 [MOD m]}.Infinite) ∧
    (∀ q : ℕ, q.Prime → Odd q →
      {p : ℕ | p.Prime ∧ ¬ ∃ x : ℤ, (p : ℤ) ≡ x ^ 2 [ZMOD q]}.Infinite) :=
  ⟨two_of_three, fun _ => not_one, fun _ => not_square⟩

end Arche.Lessons.Next.N5Primes.ClassExamples
