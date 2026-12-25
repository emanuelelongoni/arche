import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! Certificates for the fixed drills of
`dev.grp.foundations.finitely-generated-has-maximal.just-before-everything`. A maximal subgroup is a
coatom of the lattice of subgroups: `IsCoatom M` says that `M` is not the whole group and that every
strictly larger subgroup is the whole group. `⊤` is the whole group, `⊥` the subgroup with one element, and
`zmultiples a` consists of the multiples of `a`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.JustBeforeEverything

open AddSubgroup (zmultiples)

/-- Maximal in the words of the drills: not the whole group, and nothing strictly between. -/
@[to_additive maximal_iff_add /-- Maximal in the words of the drills: not the whole group, and nothing strictly
between. -/]
theorem maximal_iff {G : Type*} [Group G] (M : Subgroup G) :
    IsCoatom M ↔ M ≠ ⊤ ∧ ¬ ∃ K, M < K ∧ K < ⊤ :=
  ⟨fun h => ⟨h.1, fun ⟨K, a, b⟩ => b.ne (h.2 K a)⟩,
    fun h => ⟨h.1, fun K a => by_contra fun b => h.2 ⟨K, a, lt_top_iff_ne_top.2 b⟩⟩⟩

/-! ### The integers -/

/-- Every subgroup of the integers consists of the multiples of one natural number. -/
theorem int_subgroup (K : AddSubgroup ℤ) : ∃ k : ℕ, K = zmultiples (k : ℤ) := by
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq K).1 (AddSubgroup.isAddCyclic K)
  exact ⟨g.natAbs, by rw [← hg, Int.zmultiples_natAbs]⟩

/-- The multiples of `a` are everything exactly for `a = 1`. -/
theorem int_top (a : ℕ) : zmultiples (a : ℤ) = ⊤ ↔ a = 1 := by
  constructor
  · intro h
    have : (1 : ℤ) ∈ zmultiples (a : ℤ) := h ▸ AddSubgroup.mem_top _
    exact Nat.dvd_one.1 (by exact_mod_cast Int.mem_zmultiples_iff.1 this)
  · rintro rfl
    exact eq_top_iff.2 fun x _ => Int.mem_zmultiples_iff.2 (by simp)

/-- The maximal subgroups of the integers are the sets of multiples of a prime number. -/
theorem int_maximal (n : ℕ) : IsCoatom (zmultiples (n : ℤ)) ↔ n.Prime := by
  constructor
  · intro h
    have n1 : n ≠ 1 := fun e => h.1 ((int_top n).2 e)
    refine Nat.prime_def_minFac.2 ⟨?_, ?_⟩
    · rcases n with _ | _ | n
      · exfalso
        have := h.2 (zmultiples ((2 : ℕ) : ℤ)) (lt_of_le_of_ne (by simp) fun e => by
          have : (2 : ℤ) ∈ zmultiples ((0 : ℕ) : ℤ) := e ▸ AddSubgroup.mem_zmultiples _
          simp at this)
        exact absurd ((int_top 2).1 this) (by norm_num)
      · exact absurd rfl n1
      · omega
    · have le : zmultiples (n : ℤ) ≤ zmultiples (n.minFac : ℤ) :=
        Int.zmultiples_le_zmultiples_iff.2 (by exact_mod_cast n.minFac_dvd)
      have ne : zmultiples (n.minFac : ℤ) ≠ ⊤ := fun e =>
        (Nat.minFac_prime n1).ne_one ((int_top _).1 e)
      have := (h.le_iff_eq ne).1 le
      have d : (n : ℤ) ∣ n.minFac :=
        Int.mem_zmultiples_iff.1 (this ▸ AddSubgroup.mem_zmultiples _)
      exact Nat.dvd_antisymm n.minFac_dvd (by exact_mod_cast d)
  · intro h
    refine ⟨fun e => h.ne_one ((int_top n).1 e), fun K hK => ?_⟩
    obtain ⟨k, rfl⟩ := int_subgroup K
    have d : k ∣ n := by exact_mod_cast Int.zmultiples_le_zmultiples_iff.1 hK.le
    rcases (Nat.dvd_prime h).1 d with rfl | rfl
    · exact (int_top 1).2 rfl
    · exact absurd rfl hK.ne

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/maximal-among-integers`. The multiples of `7` and the even numbers are maximal; the multiples
of `9`, `{0}` and `ℤ` are not. The multiples of `k` contain the multiples of `n` exactly when `k` divides
`n`, and the multiples of `n` are maximal exactly when `n` is a prime number. Strictly between the multiples
of `9` and `ℤ` lie the multiples of `3`, and between `{0}` and `ℤ` the even numbers. -/
theorem maximal_among_integers :
    (IsCoatom (zmultiples (7 : ℤ)) ∧ ¬ IsCoatom (zmultiples (9 : ℤ)) ∧
      IsCoatom (zmultiples (2 : ℤ)) ∧ ¬ IsCoatom (⊥ : AddSubgroup ℤ) ∧
      ¬ IsCoatom (⊤ : AddSubgroup ℤ)) ∧
    (∀ k n : ℤ, zmultiples n ≤ zmultiples k ↔ k ∣ n) ∧
    (∀ n : ℕ, IsCoatom (zmultiples (n : ℤ)) ↔ n.Prime) ∧
    (zmultiples (9 : ℤ) < zmultiples 3 ∧ zmultiples (3 : ℤ) < ⊤) ∧
    ((⊥ : AddSubgroup ℤ) < zmultiples 2 ∧ zmultiples (2 : ℤ) < ⊤) := by
  have t3 : zmultiples (3 : ℤ) < ⊤ := lt_top_iff_ne_top.2 fun e =>
    absurd ((int_top 3).1 (by exact_mod_cast e)) (by norm_num)
  have t2 : zmultiples (2 : ℤ) < ⊤ := lt_top_iff_ne_top.2 fun e =>
    absurd ((int_top 2).1 (by exact_mod_cast e)) (by norm_num)
  have a : zmultiples (9 : ℤ) < zmultiples 3 := lt_of_le_not_ge
    (Int.zmultiples_le_zmultiples_iff.2 (by norm_num))
    fun h => absurd (Int.zmultiples_le_zmultiples_iff.1 h) (by norm_num)
  have b : (⊥ : AddSubgroup ℤ) < zmultiples 2 := bot_lt_iff_ne_bot.2 (by simp)
  exact ⟨⟨by exact_mod_cast (int_maximal 7).2 (by norm_num), fun h => t3.ne (h.2 _ a),
    by exact_mod_cast (int_maximal 2).2 (by norm_num), fun h => t2.ne (h.2 _ b), fun h => h.1 rfl⟩,
    fun k n => Int.zmultiples_le_zmultiples_iff, int_maximal, ⟨a, t3⟩, b, t2⟩

/-! ### Residues, and the group with four elements -/

/-- If `d` divides `n`, the residue of `x` is a multiple of `d` exactly when `x` is. -/
theorem mem_mod {n d : ℕ} (h : d ∣ n) (x : ℤ) :
    (x : ZMod n) ∈ zmultiples (d : ZMod n) ↔ (d : ℤ) ∣ x := by
  constructor
  · rintro ⟨k, hk⟩
    have hk : ((k * d : ℤ) : ZMod n) = (x : ZMod n) := by
      rw [← hk]; push_cast; simp [zsmul_eq_mul]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hk
    have := (Int.natCast_dvd_natCast.2 h).trans this
    exact (dvd_sub_left (Dvd.intro_left k rfl)).1 this
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; simp [zsmul_eq_mul, mul_comm]⟩

/-- The maximal subgroups of the residues modulo `n` are the sets of multiples of `p`, for the prime numbers
`p` that divide `n`. -/
theorem mod_maximal (n : ℕ) (M : AddSubgroup (ZMod n)) :
    IsCoatom M ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ M = zmultiples (p : ZMod n) := by
  let f : ℤ →+ ZMod n := Int.castAddHom (ZMod n)
  have sur : Function.Surjective f := ZMod.intCast_surjective
  constructor
  · intro h
    have c : IsCoatom (M.comap f) := by
      refine ⟨fun t => h.1 (AddSubgroup.comap_injective sur (by rw [t, AddSubgroup.comap_top])),
        fun K hK => ?_⟩
      have e : (K.map f).comap f = K :=
        AddSubgroup.comap_map_eq_self ((AddMonoidHom.ker_le_comap f M).trans hK.le)
      rw [← e, h.2 (K.map f) ((AddSubgroup.comap_lt_comap_of_surjective sur).1 (by rwa [e])),
        AddSubgroup.comap_top]
    obtain ⟨p, hp⟩ := int_subgroup (M.comap f)
    rw [hp] at c
    refine ⟨p, (int_maximal p).1 c, ?_, ?_⟩
    · have : (n : ℤ) ∈ M.comap f := by simp [f, M.zero_mem]
      rw [hp, Int.mem_zmultiples_iff] at this
      exact_mod_cast this
    · rw [← AddSubgroup.map_comap_eq_self_of_surjective sur M, hp, AddMonoidHom.map_zmultiples]
      simp [f]
  · rintro ⟨p, pr, d, rfl⟩
    have e : (zmultiples (p : ZMod n)).comap f = zmultiples (p : ℤ) := by
      ext x; exact (mem_mod d x).trans Int.mem_zmultiples_iff.symm
    have c := (int_maximal p).2 pr
    rw [← e] at c
    refine ⟨fun t => c.1 (by rw [t, AddSubgroup.comap_top]), fun K hK => ?_⟩
    have := c.2 (K.comap f) ((AddSubgroup.comap_lt_comap_of_surjective sur).2 hK)
    exact AddSubgroup.comap_injective sur (by rw [this, AddSubgroup.comap_top])

/-- Different divisors of `n` have different sets of multiples modulo `n`. -/
theorem mod_injective {n p q : ℕ} (hp : p ∣ n) (hq : q ∣ n)
    (h : zmultiples (p : ZMod n) = zmultiples (q : ZMod n)) : p = q := by
  have a := (mem_mod hq p).1 (h ▸ by simp)
  have b := (mem_mod hp q).1 (h ▸ by simp)
  exact Nat.dvd_antisymm (by exact_mod_cast b) (by exact_mod_cast a)

/-- So there are as many maximal subgroups modulo `n` as prime numbers that divide `n`. -/
theorem mod_count (n : ℕ) (hn : n ≠ 0) :
    Nat.card {M : AddSubgroup (ZMod n) // IsCoatom M} = n.primeFactors.card := by
  have e : {M : AddSubgroup (ZMod n) | IsCoatom M} =
      (fun p : ℕ => zmultiples (p : ZMod n)) '' (n.primeFactors : Set ℕ) := by
    ext M
    simp only [Set.mem_ofPred_eq, mod_maximal, Set.mem_image, Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨fun ⟨p, a, b, c⟩ => ⟨p, ⟨a, b, hn⟩, c.symm⟩, fun ⟨p, ⟨a, b, _⟩, c⟩ => ⟨p, a, b, c.symm⟩⟩
  change Nat.card {M : AddSubgroup (ZMod n) | IsCoatom M} = _
  rw [Nat.card_coe_set_eq, e, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro p hp q hq h
  exact mod_injective (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq) h

/-- `G` consists of four different elements `e, a, b, c` with `a² = b² = c² = e`, and the product of two
different ones among `a, b, c` is the third. -/
structure IsFour {G : Type*} [Group G] (a b c : G) : Prop where
  all : ∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c
  ne : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
  sq : a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1
  mul : a * b = c ∧ b * a = c ∧ a * c = b ∧ c * a = b ∧ b * c = a ∧ c * b = a

/-- The description is the same for `b, c, a`. -/
theorem IsFour.turn {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) : IsFour b c a := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h.mul
  exact ⟨fun x => by rcases h.all x with h | h | h | h <;> simp [h],
    ⟨n2, n3, n1, n6, n4.symm, n5.symm⟩, ⟨h.sq.2.1, h.sq.2.2, h.sq.1⟩, ⟨m5, m6, m2, m1, m4, m3⟩⟩

/-- An element `a` with `a² = e` generates only `e` and `a`. -/
theorem mem_powers {G : Type*} [Group G] {a : G} (h : a ^ 2 = 1) (x : G) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; change a ^ (2 * m) = 1; rw [zpow_mul]; norm_cast; simp [h]
    · right; change a ^ (2 * m + 1) = a; rw [zpow_add_one, zpow_mul]; norm_cast; simp [h]
  · rintro (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]

/-- `{e, a}` is a maximal subgroup of such a group. -/
theorem IsFour.coatom {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) :
    IsCoatom (Subgroup.zpowers a) := by
  obtain ⟨-, n2, n3, n4, n5, -⟩ := h.ne
  obtain ⟨m1, -, m3, -, -, -⟩ := h.mul
  refine ⟨fun t => ?_, fun K hK => ?_⟩
  · have : b ∈ Subgroup.zpowers a := t ▸ Subgroup.mem_top b
    rcases (mem_powers h.sq.1 b).1 this with e | e
    exacts [n2 e, n4 e.symm]
  · have ha : a ∈ K := hK.le (Subgroup.mem_zpowers a)
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_lt hK
    rw [mem_powers h.sq.1, not_or] at hx'
    have hbc : b ∈ K ∧ c ∈ K := by
      rcases h.all x with e | e | rfl | rfl
      · exact absurd e hx'.1
      · exact absurd e hx'.2
      · exact ⟨hx, m1 ▸ K.mul_mem ha hx⟩
      · exact ⟨m3 ▸ K.mul_mem ha hx, hx⟩
    refine eq_top_iff.2 fun y _ => ?_
    rcases h.all y with rfl | rfl | rfl | rfl
    exacts [K.one_mem, ha, hbc.1, hbc.2]

/-- The maximal subgroups of such a group are `{e, a}`, `{e, b}` and `{e, c}`. -/
theorem IsFour.maximal {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) (M : Subgroup G) :
    IsCoatom M ↔ M = Subgroup.zpowers a ∨ M = Subgroup.zpowers b ∨ M = Subgroup.zpowers c := by
  constructor
  · intro m
    have up : ∀ x, IsCoatom (Subgroup.zpowers x) → x ∈ M → M = Subgroup.zpowers x := fun x hx k =>
      (hx.le_iff_eq m.1).1 (Subgroup.zpowers_le.2 k)
    by_cases ha : a ∈ M
    · exact .inl (up a h.coatom ha)
    by_cases hb : b ∈ M
    · exact .inr (.inl (up b h.turn.coatom hb))
    by_cases hc : c ∈ M
    · exact .inr (.inr (up c h.turn.turn.coatom hc))
    have : M = ⊥ := (Subgroup.eq_bot_iff_forall M).2 fun x hx => by
      rcases h.all x with e | rfl | rfl | rfl
      exacts [e, absurd hx ha, absurd hx hb, absurd hx hc]
    subst this
    exact absurd (m.2 _ (bot_lt_iff_ne_bot.2 (by simpa using h.ne.1))) h.coatom.1
  · rintro (rfl | rfl | rfl)
    exacts [h.coatom, h.turn.coatom, h.turn.turn.coatom]

/-- There is such a group. -/
theorem four_exists : ∃ a b c : Multiplicative (ZMod 2 × ZMod 2), IsFour a b c :=
  ⟨.ofAdd (1, 0), .ofAdd (0, 1), .ofAdd (1, 1), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/how-many-maximal`. There are `2`, `1`, `3` and `1` maximal subgroups. Modulo `12` they are the
multiples of `2` and the multiples of `3`, modulo `8` the multiples of `2`, and in every group
`{e, a, b, c}` as described they are `{e, a}`, `{e, b}`, `{e, c}`; there is such a group. Modulo `7` the only
proper subgroup is `{0}`, and it is maximal. -/
theorem how_many_maximal :
    (Nat.card {M : AddSubgroup (ZMod 12) // IsCoatom M} = 2 ∧
      Nat.card {M : AddSubgroup (ZMod 8) // IsCoatom M} = 1 ∧
      (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c →
        Nat.card {M : Subgroup G // IsCoatom M} = 3) ∧
      Nat.card {M : AddSubgroup (ZMod 7) // IsCoatom M} = 1) ∧
    (∀ M : AddSubgroup (ZMod 12), IsCoatom M ↔ M = zmultiples 2 ∨ M = zmultiples 3) ∧
    (∀ M : AddSubgroup (ZMod 8), IsCoatom M ↔ M = zmultiples 2) ∧
    (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c → ∀ M : Subgroup G,
      IsCoatom M ↔ (M : Set G) = {1, a} ∨ (M : Set G) = {1, b} ∨ (M : Set G) = {1, c}) ∧
    (∃ a b c : Multiplicative (ZMod 2 × ZMod 2), IsFour a b c) ∧
    ((∀ M : AddSubgroup (ZMod 7), M ≠ ⊤ ↔ M = ⊥) ∧ IsCoatom (⊥ : AddSubgroup (ZMod 7))) := by
  have f12 : Nat.primeFactors 12 = {2, 3} := by decide +kernel
  have f8 : Nat.primeFactors 8 = {2} := by decide +kernel
  have f7 : Nat.primeFactors 7 = {7} := by decide +kernel
  have key : ∀ n : ℕ, n ≠ 0 → ∀ M : AddSubgroup (ZMod n),
      IsCoatom M ↔ ∃ p ∈ n.primeFactors, M = zmultiples (p : ZMod n) := fun n hn M => by
    rw [mod_maximal]
    simp only [Nat.mem_primeFactors]
    exact ⟨fun ⟨p, a, b, c⟩ => ⟨p, ⟨a, b, hn⟩, c⟩, fun ⟨p, ⟨a, b, _⟩, c⟩ => ⟨p, a, b, c⟩⟩
  have m7 : ∀ M : AddSubgroup (ZMod 7), IsCoatom M ↔ M = ⊥ := fun M => by
    rw [key 7 (by norm_num), f7]
    simp only [Finset.mem_singleton, exists_eq_left]
    rw [show ((7 : ℕ) : ZMod 7) = 0 by decide, AddSubgroup.zmultiples_zero_eq_bot]
  have b7 := (m7 ⊥).2 rfl
  refine ⟨⟨by rw [mod_count _ (by norm_num), f12]; rfl, by rw [mod_count _ (by norm_num), f8]; rfl,
    fun G _ a b c h => ?_, by rw [mod_count _ (by norm_num), f7]; rfl⟩,
    fun M => by rw [key 12 (by norm_num), f12]; simp, fun M => by rw [key 8 (by norm_num), f8]; simp,
    fun G _ a b c h M => ?_, four_exists, fun M => ⟨fun t => ?_, ?_⟩, b7⟩
  · have sep : ∀ {x y : G}, x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → x ≠ y →
        Subgroup.zpowers x ≠ Subgroup.zpowers y := fun {x y} _ hy x1 xy e => by
      rcases (mem_powers hy x).1 (e ▸ Subgroup.mem_zpowers x) with e | e
      exacts [x1 e, xy e]
    obtain ⟨n1, n2, -, n4, n5, n6⟩ := h.ne
    obtain ⟨s1, s2, s3⟩ := h.sq
    change Nat.card {M : Subgroup G | IsCoatom M} = _
    rw [Nat.card_coe_set_eq, Set.ncard_eq_three]
    exact ⟨_, _, _, sep s1 s2 n1 n4, sep s1 s3 n1 n5, sep s2 s3 n2 n6, by
      ext M; simpa using h.maximal M⟩
  · have s : ∀ x : G, x ^ 2 = 1 → (M = Subgroup.zpowers x ↔ (M : Set G) = {1, x}) := fun x hx => by
      rw [← SetLike.coe_set_eq]
      have : (Subgroup.zpowers x : Set G) = {1, x} := by ext y; exact mem_powers hx y
      rw [this]
    rw [h.maximal, s a h.sq.1, s b h.sq.2.1, s c h.sq.2.2]
  · exact ((b7.le_iff_eq t).1 bot_le)
  · rintro rfl; exact b7.1

/-- A maximal subgroup that is contained in a proper subgroup is equal to it. -/
theorem eq_of_le {G : Type*} [Group G] (M N : Subgroup G) (hM : M ≠ ⊤) (hN : IsCoatom N) (le : N ≤ M) :
    N = M := ((hN.le_iff_eq hM).1 le).symm

/-- Of two different maximal subgroups the second has an element outside the first, and the subgroup
generated by both is larger than the first. -/
theorem larger {G : Type*} [Group G] (M N : Subgroup G) (hM : IsCoatom M) (hN : IsCoatom N)
    (ne : M ≠ N) : (∃ x ∈ N, x ∉ M) ∧ M < Subgroup.closure ((M : Set G) ∪ N) := by
  have ex : ∃ x ∈ N, x ∉ M := not_le_iff_exists_mem_notMem.1 fun le => ne (eq_of_le M N hM.1 hN le).symm
  obtain ⟨x, hx, hx'⟩ := ex
  exact ⟨⟨x, hx, hx'⟩, lt_iff_le_and_exists_mem_notMem.2
    ⟨fun y hy => Subgroup.subset_closure (.inl hy), x, Subgroup.subset_closure (.inr hx), hx'⟩⟩

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/two-maximal-together`. In every group two different maximal subgroups `M` and `N` together
generate everything. If `N` were contained in `M`, they would be equal; so `N` has an element outside `M`,
and the subgroup generated by both is larger than `M`. In `ℤ` the multiples of `2` and of `3` are two
different maximal subgroups. -/
theorem two_maximal_together :
    (∀ (G : Type*) [Group G] (M N : Subgroup G), IsCoatom M → IsCoatom N → M ≠ N →
      Subgroup.closure ((M : Set G) ∪ N) = ⊤) ∧
    (∀ (G : Type*) [Group G] (M N : Subgroup G), M ≠ ⊤ → IsCoatom N → N ≤ M → N = M) ∧
    (∀ (G : Type*) [Group G] (M N : Subgroup G), IsCoatom M → IsCoatom N → M ≠ N →
      (∃ x ∈ N, x ∉ M) ∧ M < Subgroup.closure ((M : Set G) ∪ N)) ∧
    (IsCoatom (zmultiples (2 : ℤ)) ∧ IsCoatom (zmultiples (3 : ℤ)) ∧
      zmultiples (2 : ℤ) ≠ zmultiples 3) := by
  refine ⟨fun G _ M N hM hN ne => hM.2 _ (larger M N hM hN ne).2, fun _ _ => eq_of_le, fun _ _ => larger,
    by exact_mod_cast (int_maximal 2).2 (by norm_num),
    by exact_mod_cast (int_maximal 3).2 (by norm_num), fun e => ?_⟩
  exact absurd (Int.zmultiples_le_zmultiples_iff.1 e.le) (by norm_num)

/-! ### Going through a list -/

open Classical in
/-- The subgroup after the numbers `1, …, k`, begun with the multiples of `n`: the next number is added to
the generators unless one would then get everything. -/
noncomputable def climb (n : ℤ) : ℕ → AddSubgroup ℤ
  | 0 => zmultiples n
  | k + 1 => if climb n k ⊔ zmultiples ((k + 1 : ℕ) : ℤ) = ⊤ then climb n k
      else climb n k ⊔ zmultiples ((k + 1 : ℕ) : ℤ)

/-- For `n ≠ 1`, nothing changes before the smallest prime number `p` that divides `n`, and from `p` on one
has the multiples of `p`. -/
theorem climb_eq (n : ℕ) (hn : n ≠ 1) (k : ℕ) :
    climb n k = if k < n.minFac then zmultiples (n : ℤ) else zmultiples (n.minFac : ℤ) := by
  have pr := Nat.minFac_prime hn
  have max := (int_maximal _).2 pr
  induction k with
  | zero => rw [ite_eq_left pr.pos]; rfl
  | succ k ih =>
    rw [climb, ih]
    rcases lt_trichotomy (k + 1) n.minFac with h | h | h
    · have co : IsCoprime (n : ℤ) ((k + 1 : ℕ) : ℤ) := by
        refine Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_dvd fun q hq h1 h2 => ?_)
        have := Nat.minFac_le_of_dvd hq.two_le h1
        have := Nat.le_of_dvd (Nat.succ_pos k) h2
        omega
      obtain ⟨u, v, e⟩ := co
      rw [ite_eq_left (show k < _ by omega), ite_eq_left h, ite_eq_left]
      refine eq_top_iff.2 fun x _ => AddSubgroup.mem_sup.2
        ⟨x * u * n, Int.mem_zmultiples_iff.2 (Dvd.intro_left _ rfl), x * v * (k + 1 : ℕ),
          Int.mem_zmultiples_iff.2 (Dvd.intro_left _ rfl), ?_⟩
      linear_combination x * e
    · have e : zmultiples (n : ℤ) ⊔ zmultiples ((k + 1 : ℕ) : ℤ) = zmultiples (n.minFac : ℤ) := by
        rw [h]
        exact sup_eq_right.2 (Int.zmultiples_le_zmultiples_iff.2 (by exact_mod_cast n.minFac_dvd))
      rw [ite_eq_left (show k < _ by omega), ite_eq_right (show ¬ k + 1 < _ by omega), e, ite_eq_right max.1]
    · rw [ite_eq_right (show ¬ k < _ by omega), ite_eq_right (show ¬ k + 1 < _ by omega)]
      split_ifs with t
      · rfl
      · exact (max.le_iff_eq t).1 le_sup_left

/-- What one has in the end: an integer is reached in some step exactly when `p` divides it. -/
theorem climb_end (n : ℕ) (hn : n ≠ 1) (x : ℤ) : (∃ k, x ∈ climb n k) ↔ (n.minFac : ℤ) ∣ x := by
  constructor
  · rintro ⟨k, hk⟩
    rw [climb_eq n hn] at hk
    split_ifs at hk
    · exact (Int.natCast_dvd_natCast.2 n.minFac_dvd).trans (Int.mem_zmultiples_iff.1 hk)
    · exact Int.mem_zmultiples_iff.1 hk
  · intro h
    exact ⟨n.minFac, by rw [climb_eq n hn, ite_eq_right (lt_irrefl _)]; exact Int.mem_zmultiples_iff.2 h⟩

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/climb-in-the-integers`. In the end one has the multiples of `2`, `3`, `5`, `7` for `n = 12`,
`15`, `35`, `49`, and for every natural number `n ≠ 1` the multiples of the smallest prime number that
divides `n`. For `12` the number `1` is refused and `2` is taken, and together with any odd number one would
get everything. For `15` the numbers `1` and `2` are refused, with `15 - 7 · 2 = 1`, and `3` is taken. -/
theorem climb_in_the_integers :
    ((∀ x, (∃ k, x ∈ climb 12 k) ↔ 2 ∣ x) ∧ (∀ x, (∃ k, x ∈ climb 15 k) ↔ 3 ∣ x) ∧
      (∀ x, (∃ k, x ∈ climb 35 k) ↔ 5 ∣ x) ∧ (∀ x, (∃ k, x ∈ climb 49 k) ↔ 7 ∣ x)) ∧
    (∀ n : ℕ, n ≠ 1 → ∀ x, (∃ k, x ∈ climb n k) ↔ (n.minFac : ℤ) ∣ x) ∧
    (climb 12 1 = zmultiples 12 ∧ climb 12 2 = zmultiples 2 ∧
      ∀ m : ℤ, Odd m → zmultiples (2 : ℤ) ⊔ zmultiples m = ⊤) ∧
    ((15 : ℤ) - 7 * 2 = 1 ∧ zmultiples (15 : ℤ) ⊔ zmultiples 2 = ⊤ ∧ climb 15 2 = zmultiples 15 ∧
      climb 15 3 = zmultiples 3) := by
  have m12 : Nat.minFac 12 = 2 := by norm_num
  have m15 : Nat.minFac 15 = 3 := by norm_num
  have m35 : Nat.minFac 35 = 5 := by norm_num
  have m49 : Nat.minFac 49 = 7 := by norm_num
  have a := climb_end 12 (by norm_num)
  have b := climb_end 15 (by norm_num)
  have c := climb_end 35 (by norm_num)
  have d := climb_end 49 (by norm_num)
  have s := climb_eq 12 (by norm_num)
  have t := climb_eq 15 (by norm_num)
  rw [m12] at a s
  rw [m15] at b t
  rw [m35] at c
  rw [m49] at d
  have odd : ∀ m : ℤ, Odd m → zmultiples (2 : ℤ) ⊔ zmultiples m = ⊤ := by
    rintro m ⟨r, rfl⟩
    refine eq_top_iff.2 fun x _ => AddSubgroup.mem_sup.2
      ⟨2 * (-r * x), Int.mem_zmultiples_iff.2 (Dvd.intro _ rfl), (2 * r + 1) * x,
        Int.mem_zmultiples_iff.2 (Dvd.intro _ rfl), by ring⟩
  exact ⟨⟨a, b, c, d⟩, climb_end, ⟨by simpa using s 1, by simpa using s 2, odd⟩, by norm_num,
    by rw [sup_comm]; exact odd 15 (by decide), by simpa using t 2, by simpa using t 3⟩

/-! ### The rational numbers -/

/-- The multiples of `1/N`. -/
def parts (N : ℕ) : AddSubgroup ℚ := zmultiples (1 / N : ℚ)

/-- A fraction is a multiple of `1/N` exactly when its denominator divides `N`. -/
theorem mem_parts {N : ℕ} (hN : N ≠ 0) (x : ℚ) : x ∈ parts N ↔ x.den ∣ N := by
  have h0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  constructor
  · rintro ⟨k, rfl⟩
    have : (k • (1 / N : ℚ)) = Rat.divInt k N := by
      rw [zsmul_eq_mul, Rat.divInt_eq_div]; push_cast; ring
    change (k • (1 / N : ℚ)).den ∣ N
    rw [this]
    exact_mod_cast Rat.den_dvd k N
  · rintro ⟨k, hk⟩
    refine ⟨x.num * k, ?_⟩
    change (x.num * k) • (1 / N : ℚ) = x
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hN' : (N : ℚ) = x.den * k := by exact_mod_cast hk
    have hk0 : (k : ℚ) ≠ 0 := fun e => h0 (by rw [hN', e, mul_zero])
    rw [zsmul_eq_mul, hN']
    conv_rhs => rw [← Rat.num_div_den x]
    push_cast
    field_simp

/-- No set of multiples of a fraction `1/N` is everything. -/
theorem parts_ne_top {N : ℕ} (hN : N ≠ 0) : (1 / (2 * N) : ℚ) ∉ parts N := by
  rintro ⟨k, hk⟩
  have h0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hk : (k : ℚ) * (1 / N) = 1 / (2 * N) := by rw [← hk]; simp [zsmul_eq_mul]
  field_simp at hk
  have : k * 2 = 1 := by exact_mod_cast hk
  omega

/-- Finitely many fractions have a common denominator. -/
theorem common (s : Set ℚ) (hs : s.Finite) : ∃ N : ℕ, N ≠ 0 ∧ s ⊆ parts N := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨N, hN, h⟩ := ih
    have ne : x.den * N ≠ 0 := mul_ne_zero x.den_nz hN
    refine ⟨x.den * N, ne, Set.insert_subset ((mem_parts ne x).2 (Dvd.intro _ rfl)) fun y hy => ?_⟩
    exact (mem_parts ne y).2 (((mem_parts hN y).1 (h hy)).trans (Dvd.intro_left _ rfl))

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/misses-something`. Let `H 0 ⊆ H 1 ⊆ …` be proper subgroups of any group. The union is a
subgroup, each member misses some element, and if one element lies in none of them, then the union is not
everything. But the third line does not follow: the multiples of `1/(n+1)!` in `ℚ`, beginning with those of
`1`, `1/2`, `1/6`, are such a sequence, no rational number lies outside all of them, and the union is `ℚ`.
What the first one misses, for example `1/2`, may be in the second. If finitely many elements generate
the group, the union is not everything. -/
theorem misses_something :
    (∀ (G : Type*) [Group G] (H : ℕ → Subgroup G), Monotone H → (∀ i, H i ≠ ⊤) →
      (∃ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G)) ∧ (∀ i, ∃ g, g ∉ H i) ∧
      ((∃ g, ∀ i, g ∉ H i) → ⋃ i, (H i : Set G) ≠ Set.univ)) ∧
    (∃ H : ℕ → AddSubgroup ℚ, (∀ n, H n = zmultiples (1 / ((n + 1).factorial : ℚ))) ∧
      (H 0 = zmultiples 1 ∧ H 1 = zmultiples (1 / 2) ∧ H 2 = zmultiples (1 / 6)) ∧
      Monotone H ∧ (∀ i, H i ≠ ⊤) ∧ (¬ ∃ g, ∀ i, g ∉ H i) ∧ ⋃ i, (H i : Set ℚ) = Set.univ ∧
      (1 / 2 : ℚ) ∉ H 0 ∧ (1 / 2 : ℚ) ∈ H 1) ∧
    (∀ (G : Type*) [Group G] [Group.FG G] (H : ℕ → Subgroup G), Monotone H → (∀ i, H i ≠ ⊤) →
      ⋃ i, (H i : Set G) ≠ Set.univ) := by
  refine ⟨fun G _ H mono ne => ⟨⟨⨆ i, H i, Subgroup.coe_iSup_of_directed mono.directed_le⟩, fun i => ?_,
    fun ⟨g, hg⟩ e => ?_⟩, ⟨fun n => parts (n + 1).factorial, fun n => rfl, ⟨?_, ?_, ?_⟩, ?_, fun i t => ?_,
    ?_, ?_, ?_, ?_⟩, fun G _ fg H mono ne e => ?_⟩
  · by_contra h
    push Not at h
    exact ne i (eq_top_iff.2 fun g _ => h g)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (e ▸ Set.mem_univ g)
    exact hg i hi
  · simp [parts]
  · simp [parts]
  · simp [parts, Nat.factorial]
  · intro m n h x hx
    exact (mem_parts (Nat.factorial_ne_zero _) x).2 (((mem_parts (Nat.factorial_ne_zero _) x).1 hx).trans
      (Nat.factorial_dvd_factorial (by omega)))
  · exact parts_ne_top (Nat.factorial_ne_zero _) (t ▸ AddSubgroup.mem_top _)
  · rintro ⟨g, hg⟩
    exact hg g.den ((mem_parts (Nat.factorial_ne_zero _) g).2 (Nat.dvd_factorial g.pos (by omega)))
  · refine Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨g.den, ?_⟩
    exact (mem_parts (Nat.factorial_ne_zero _) g).2 (Nat.dvd_factorial g.pos (by omega))
  · simpa using parts_ne_top (N := 1) one_ne_zero
  · exact (mem_parts (Nat.factorial_ne_zero _) _).2 (by norm_num [Nat.factorial])
  · obtain ⟨s, hs, fin⟩ := (Group.fg_iff (G := G)).1 fg
    have : ∀ t : Finset G, ∃ i, (t : Set G) ⊆ H i := fun t => by
      classical
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert x t _ ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (e ▸ Set.mem_univ x)
        refine ⟨max i j, ?_⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset (mono (le_max_right i j) hj) (hi.trans (mono (le_max_left i j)))
    obtain ⟨i, hi⟩ := this fin.toFinset
    rw [Set.Finite.coe_toFinset] at hi
    exact ne i (top_le_iff.1 (hs ▸ (Subgroup.closure_le _).2 hi))

/-- If all numbers given are multiples of `1/N`, and `1/N` is reached, then exactly `N` answers the
question. -/
theorem unique_part (S : Set ℚ) (N : ℕ) (hN : N ≠ 0) (h : ∀ s ∈ S, s ∈ parts N)
    (r : (1 / N : ℚ) ∈ AddSubgroup.closure S) :
    ∀ K : ℕ, 0 < K → (AddSubgroup.closure S = zmultiples (1 / K : ℚ) ↔ K = N) := by
  have e : AddSubgroup.closure S = parts N :=
    le_antisymm ((AddSubgroup.closure_le _).2 h) (AddSubgroup.zmultiples_le_of_mem r)
  have den : ∀ K : ℕ, 0 < K → (1 / K : ℚ).den = K := fun K hK => by
    rw [one_div, Rat.inv_natCast_den_of_pos hK]
  intro K hK
  refine ⟨fun h => ?_, fun h => by rw [h, e]; rfl⟩
  have h : parts N = parts K := e.symm.trans h
  have a : (1 / N : ℚ) ∈ parts K := h ▸ AddSubgroup.mem_zmultiples _
  have b : (1 / K : ℚ) ∈ parts N := h ▸ AddSubgroup.mem_zmultiples _
  rw [mem_parts hK.ne', den N (Nat.pos_of_ne_zero hN)] at a
  rw [mem_parts hN, den K hK] at b
  exact Nat.dvd_antisymm b a

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/common-denominator`. The subgroups generated by the given numbers consist of the multiples of
`1/N` for exactly one positive integer `N`: it is `6`, `12`, `30`, `9`. The differences are those of the
explanation, and `1/3` is a multiple of `1/9`. -/
theorem common_denominator :
    (∀ N : ℕ, 0 < N →
      ((AddSubgroup.closure {1 / 2, 1 / 3} = zmultiples (1 / N : ℚ) ↔ N = 6) ∧
        (AddSubgroup.closure {1 / 4, 1 / 6} = zmultiples (1 / N : ℚ) ↔ N = 12) ∧
        (AddSubgroup.closure {1 / 2, 1 / 3, 1 / 5} = zmultiples (1 / N : ℚ) ↔ N = 30) ∧
        (AddSubgroup.closure {1 / 3, 1 / 9} = zmultiples (1 / N : ℚ) ↔ N = 9))) ∧
    ((1 / 2 - 1 / 3 : ℚ) = 1 / 6 ∧ (1 / 4 - 1 / 6 : ℚ) = 1 / 12 ∧ (1 / 5 - 1 / 6 : ℚ) = 1 / 30 ∧
      (1 / 3 : ℚ) ∈ zmultiples (1 / 9 : ℚ)) := by
  have g : ∀ {S : Set ℚ} {x : ℚ}, x ∈ S → x ∈ AddSubgroup.closure S := fun h =>
    AddSubgroup.subset_closure h
  have a := unique_part {1 / 2, 1 / 3} 6 (by norm_num)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      mem_parts (show 6 ≠ 0 by norm_num)]; norm_num)
    (by convert sub_mem (g (S := {1 / 2, 1 / 3}) (x := 1 / 2) (by simp)) (g (x := 1 / 3) (by simp))
          using 1; norm_num)
  have b := unique_part {1 / 4, 1 / 6} 12 (by norm_num)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      mem_parts (show 12 ≠ 0 by norm_num)]; norm_num)
    (by convert sub_mem (g (S := {1 / 4, 1 / 6}) (x := 1 / 4) (by simp)) (g (x := 1 / 6) (by simp))
          using 1; norm_num)
  have c := unique_part {1 / 2, 1 / 3, 1 / 5} 30 (by norm_num)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      mem_parts (show 30 ≠ 0 by norm_num)]; norm_num)
    (by convert sub_mem (g (S := {1 / 2, 1 / 3, 1 / 5}) (x := 1 / 5) (by simp))
          (sub_mem (g (x := 1 / 2) (by simp)) (g (x := 1 / 3) (by simp))) using 1; norm_num)
  have d := unique_part {1 / 3, 1 / 9} 9 (by norm_num)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      mem_parts (show 9 ≠ 0 by norm_num)]; norm_num)
    (g (by simp))
  exact ⟨fun N hN => ⟨a N hN, b N hN, c N hN, d N hN⟩, by norm_num, by norm_num, by norm_num,
    3, by norm_num⟩

/-- If `H` is proper and finitely many further elements together with `H` generate `G`, then `H` lies in a
maximal subgroup. -/
@[to_additive maximal_above_add /-- If `H` is proper and finitely many further elements together with `H` generate `G`, then
`H` lies in a maximal subgroup. -/]
theorem maximal_above {G : Type*} [Group G] (H : Subgroup G) (hH : H ≠ ⊤) (s : Set G) (hs : s.Finite)
    (h : Subgroup.closure ((H : Set G) ∪ s) = ⊤) : ∃ M, IsCoatom M ∧ H ≤ M := by
  have test : ∀ K : Subgroup G, H ≤ K → s ⊆ K → K = ⊤ := fun K a b =>
    top_le_iff.1 (h ▸ (Subgroup.closure_le K).2 (Set.union_subset a b))
  obtain ⟨M, le, max⟩ := zorn_le_nonempty₀ {K : Subgroup G | H ≤ K ∧ K ≠ ⊤} (fun c hc chain K hK => by
    have dir : DirectedOn (· ≤ ·) c := chain.directedOn
    refine ⟨sSup c, ⟨(hc hK).1.trans (le_sSup hK), fun t => ?_⟩, fun L hL => le_sSup hL⟩
    have : ∀ t : Set G, t.Finite → ∃ L ∈ c, t ⊆ L := fun u hu => by
      induction u, hu using Set.Finite.induction_on with
      | empty => exact ⟨K, hK, Set.empty_subset _⟩
      | @insert x u _ _ ih =>
        obtain ⟨L, hL, a⟩ := ih
        obtain ⟨L', hL', b⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K, hK⟩ dir).1 (t ▸ Subgroup.mem_top x)
        obtain ⟨N, hN, d, e⟩ := dir L hL L' hL'
        exact ⟨N, hN, Set.insert_subset (e b) (a.trans d)⟩
    obtain ⟨L, hL, a⟩ := this s hs
    exact (hc hL).2 (test L (hc hL).1 a)) H ⟨le_rfl, hH⟩
  refine ⟨M, ⟨max.prop.2, fun K hK => by_contra fun t => ?_⟩, le⟩
  exact hK.not_ge (max.le_of_ge ⟨le.trans hK.le, t⟩ hK.le)

/-- The rational numbers have no maximal subgroup. -/
theorem rat_no_maximal (M : AddSubgroup ℚ) : ¬ IsCoatom M := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra c
    push Not at c
    exact h.1 (eq_top_iff.2 fun g _ => c g)
  have all : ∀ y : ℚ, ∃ m ∈ M, ∃ k : ℤ, y = m + k * x := fun y => by
    have t : M ⊔ zmultiples x = ⊤ := h.2 _ (lt_of_le_of_ne le_sup_left fun e =>
      hx (e ▸ (le_sup_right : zmultiples x ≤ M ⊔ _) (AddSubgroup.mem_zmultiples x)))
    obtain ⟨m, hm, _, ⟨k, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 (t ▸ AddSubgroup.mem_top y)
    exact ⟨m, hm, k, by rw [← e]; simp [zsmul_eq_mul]⟩
  obtain ⟨m, hm, k, e⟩ := all (x / 2)
  have d0 : ((1 - 2 * k : ℤ) : ℚ) ≠ 0 := by
    have : (1 - 2 * k : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have dx : ((1 - 2 * k : ℤ) : ℚ) * x ∈ M := by
    have := M.zsmul_mem hm 2
    rw [zsmul_eq_mul] at this
    convert this using 1
    push_cast
    linear_combination 2 * e
  obtain ⟨m', hm', k', e'⟩ := all (x / (1 - 2 * k : ℤ))
  apply hx
  have := M.add_mem (M.zsmul_mem hm' (1 - 2 * k)) (M.zsmul_mem dx k')
  rw [zsmul_eq_mul, zsmul_eq_mul] at this
  convert this using 1
  rw [div_eq_iff d0] at e'
  linear_combination e'

/-- The fractions with an odd denominator in lowest terms. -/
def oddParts : AddSubgroup ℚ where
  carrier := {x | Odd x.den}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (Odd.mul hx hy).of_dvd_nat (Rat.add_den_dvd x y)
  neg_mem' {x} hx := by simpa using hx

/-- There is no fraction of which all fractions with odd denominators are multiples. -/
theorem odd_not_multiples (q : ℚ) : ¬ ∀ x ∈ oddParts, x ∈ zmultiples q := by
  intro h
  have hd : (1 / (2 * q.den + 1 : ℕ) : ℚ).den = 2 * q.den + 1 := by
    rw [one_div, Rat.inv_natCast_den_of_pos (Nat.succ_pos _)]
  have m : (1 / (2 * q.den + 1 : ℕ) : ℚ) ∈ parts q.den :=
    AddSubgroup.zmultiples_le_of_mem ((mem_parts q.den_nz q).2 dvd_rfl)
      (h _ (by change Odd _; rw [hd]; exact ⟨_, rfl⟩))
  rw [mem_parts q.den_nz, hd] at m
  have := Nat.le_of_dvd q.pos m
  omega

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/any-proper-subgroup`. For every proper subgroup `H` of `ℚ` something lies strictly between `H`
and `ℚ`, and no finite set of elements generates `ℚ` together with `H`. The other two options fail for the
fractions with odd denominators: they form a proper subgroup that is not finitely generated and contains
`1/3`, they are not all integers, and they are not all multiples of one fraction. The explanation uses that
`ℚ` has no maximal subgroup. -/
theorem any_proper_subgroup :
    (∀ H : AddSubgroup ℚ, H ≠ ⊤ → ∃ K, H < K ∧ K < ⊤) ∧
    (¬ ∀ H : AddSubgroup ℚ, H ≠ ⊤ → H.FG) ∧
    (¬ ∀ H : AddSubgroup ℚ, H ≠ ⊤ →
      (∀ x ∈ H, ∃ n : ℤ, x = n) ∨ ∃ q : ℚ, ∀ x ∈ H, x ∈ zmultiples q) ∧
    (∀ H : AddSubgroup ℚ, H ≠ ⊤ → ¬ ∃ s : Set ℚ, s.Finite ∧ AddSubgroup.closure ((H : Set ℚ) ∪ s) = ⊤) ∧
    (∀ M : AddSubgroup ℚ, ¬ IsCoatom M) ∧
    (oddParts ≠ ⊤ ∧ ¬ oddParts.FG ∧ (1 / 3 : ℚ) ∈ oddParts ∧ (¬ ∃ n : ℤ, (1 / 3 : ℚ) = n) ∧
      ∀ q : ℚ, ¬ ∀ x ∈ oddParts, x ∈ zmultiples q) := by
  have ne : oddParts ≠ ⊤ := fun e => by
    have : (1 / 2 : ℚ) ∈ oddParts := e ▸ AddSubgroup.mem_top _
    change Odd (1 / 2 : ℚ).den at this
    norm_num at this
  have fg : ¬ oddParts.FG := by
    intro h
    obtain ⟨s, hs, fin⟩ := (AddSubgroup.fg_iff _).1 h
    obtain ⟨N, _, h⟩ := common s fin
    exact odd_not_multiples _ (hs ▸ (AddSubgroup.closure_le _).2 h)
  have third : (1 / 3 : ℚ) ∈ oddParts := by
    change Odd (1 / 3 : ℚ).den
    norm_num
  have int : ¬ ∃ n : ℤ, (1 / 3 : ℚ) = n := by
    rintro ⟨n, hn⟩
    have : (1 : ℚ) = n * 3 := by linear_combination 3 * hn
    have : (1 : ℤ) = n * 3 := by exact_mod_cast this
    omega
  refine ⟨fun H hH => by_contra fun c => rat_no_maximal H ((maximal_iff_add H).2 ⟨hH, c⟩),
    fun h => fg (h _ ne), fun h => ?_, fun H hH ⟨s, hs, e⟩ => ?_, rat_no_maximal, ne, fg, third, int,
    odd_not_multiples⟩
  · rcases h _ ne with a | ⟨q, a⟩
    exacts [int (a _ third), odd_not_multiples q a]
  · obtain ⟨M, hM, _⟩ := maximal_above_add H hH s hs e
    exact rat_no_maximal M hM

/-! ### What is enough, and what lies outside -/

/-- A proper subgroup of a finite group lies in a maximal one. -/
theorem maximal_above_finite {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ M, IsCoatom M ∧ H ≤ M :=
  maximal_above H hH Set.univ Set.finite_univ (by simp)

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/sure-to-lie-in-maximal`. Let `H` be a proper subgroup of any group `G`. If `G` is finite, or
generated by five elements, or by `H` and one element `x`, then `H` lies in a maximal subgroup; it is always
enough that `H` and finitely many elements generate `G`. For a countable group and for an abelian group
this can fail: `ℚ` is both and has no maximal subgroup, so `{0}` lies in none. -/
theorem sure_to_lie_in_maximal :
    ((∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧
      (∀ (G : Type*) [Group G] (x : Fin 5 → G), Subgroup.closure (Set.range x) = ⊤ →
        ∀ H : Subgroup G, H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧
      (¬ ∀ (A : Type) [AddGroup A] [Countable A] (H : AddSubgroup A), H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧
      (¬ ∀ (A : Type) [AddCommGroup A] (H : AddSubgroup A), H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G) (x : G), H ≠ ⊤ →
        Subgroup.closure ((H : Set G) ∪ {x}) = ⊤ → ∃ M, IsCoatom M ∧ H ≤ M)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (s : Set G), H ≠ ⊤ → s.Finite →
      Subgroup.closure ((H : Set G) ∪ s) = ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧
    (Countable ℚ ∧ (⊥ : AddSubgroup ℚ) ≠ ⊤ ∧ ∀ M : AddSubgroup ℚ, ¬ IsCoatom M) :=
  ⟨⟨fun _ _ _ => maximal_above_finite, fun _ _ x hx H hH => maximal_above H hH _ (Set.finite_range x)
      (top_le_iff.1 (hx ▸ Subgroup.closure_mono Set.subset_union_right)),
    fun h => by obtain ⟨M, hM, _⟩ := h ℚ ⊥ bot_ne_top; exact rat_no_maximal M hM,
    fun h => by obtain ⟨M, hM, _⟩ := h ℚ ⊥ bot_ne_top; exact rat_no_maximal M hM,
    fun _ _ H x hH e => maximal_above H hH _ (Set.finite_singleton x) e⟩,
    fun _ _ H s hH hs e => maximal_above H hH s hs e, inferInstance, bot_ne_top, rat_no_maximal⟩

/-- In a finite group the elements outside all maximal subgroups are those that generate it alone. -/
theorem outside_iff {G : Type*} [Group G] [Finite G] (x : G) :
    (∀ M : Subgroup G, IsCoatom M → x ∉ M) ↔ Subgroup.zpowers x = ⊤ := by
  constructor
  · intro h
    by_contra c
    obtain ⟨M, hM, le⟩ := maximal_above_finite _ c
    exact h M hM (le (Subgroup.mem_zpowers x))
  · intro h M hM hx
    exact hM.1 (top_le_iff.1 (h ▸ Subgroup.zpowers_le.2 hx))

/-- A residue modulo `n` lies in no maximal subgroup exactly when no prime number divides both it and `n`. -/
theorem mod_outside (n : ℕ) [NeZero n] (x : ZMod n) :
    (∀ M : AddSubgroup (ZMod n), IsCoatom M → x ∉ M) ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ x.val := by
  have e : ∀ p, p ∣ n → (x ∈ zmultiples (p : ZMod n) ↔ p ∣ x.val) := fun p hp => by
    have := mem_mod hp (x.val : ℤ)
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natCast_dvd_natCast] at this
  constructor
  · intro h p hp d
    have hp' := Nat.dvd_of_mem_primeFactors hp
    exact h _ ((mod_maximal n _).2 ⟨p, Nat.prime_of_mem_primeFactors hp, hp', rfl⟩) ((e p hp').2 d)
  · rintro h M hM hx
    obtain ⟨p, pr, d, rfl⟩ := (mod_maximal n M).1 hM
    exact h p (Nat.mem_primeFactors.2 ⟨pr, d, NeZero.ne n⟩) ((e p d).1 hx)

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/outside-all`. The numbers of elements that lie in no maximal subgroup are `4`, `6`, `2` and `0`.
Modulo `8` the elements are `1, 3, 5, 7`, modulo `9` those not divisible by `3`, modulo `6` they are `1` and
`5`. In every finite group they are the elements that generate it alone. In every group `{e, a, b, c}` as
described each of `a, b, c` generates only itself and `e`; there is such a group. -/
theorem outside_all :
    (Nat.card {x : ZMod 8 // ∀ M : AddSubgroup (ZMod 8), IsCoatom M → x ∉ M} = 4 ∧
      Nat.card {x : ZMod 9 // ∀ M : AddSubgroup (ZMod 9), IsCoatom M → x ∉ M} = 6 ∧
      Nat.card {x : ZMod 6 // ∀ M : AddSubgroup (ZMod 6), IsCoatom M → x ∉ M} = 2 ∧
      ∀ (G : Type*) [Group G] (a b c : G), IsFour a b c →
        Nat.card {x : G // ∀ M : Subgroup G, IsCoatom M → x ∉ M} = 0) ∧
    (∀ (G : Type*) [Group G] [Finite G] (x : G),
      (∀ M : Subgroup G, IsCoatom M → x ∉ M) ↔ Subgroup.zpowers x = ⊤) ∧
    ({x : ZMod 8 | ∀ M : AddSubgroup (ZMod 8), IsCoatom M → x ∉ M} = {1, 3, 5, 7} ∧
      {x : ZMod 9 | ∀ M : AddSubgroup (ZMod 9), IsCoatom M → x ∉ M} = {x | ¬ 3 ∣ x.val} ∧
      {x : ZMod 6 | ∀ M : AddSubgroup (ZMod 6), IsCoatom M → x ∉ M} = {1, 5}) ∧
    (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c →
      ∀ x : G, x ≠ 1 → (Subgroup.zpowers x : Set G) = {1, x} ∧ Nat.card (Subgroup.zpowers x) = 2) ∧
    (∃ a b c : Multiplicative (ZMod 2 × ZMod 2), IsFour a b c) := by
  have f8 : Nat.primeFactors 8 = {2} := by decide +kernel
  have f9 : Nat.primeFactors 9 = {3} := by decide +kernel
  have f6 : Nat.primeFactors 6 = {2, 3} := by decide +kernel
  have e8 : {x : ZMod 8 | ∀ M : AddSubgroup (ZMod 8), IsCoatom M → x ∉ M} =
      (({1, 3, 5, 7} : Finset (ZMod 8)) : Set (ZMod 8)) := by
    ext x; rw [Set.mem_ofPred_eq, mod_outside, f8, Finset.mem_coe]; revert x; decide +kernel
  have e9 : {x : ZMod 9 | ∀ M : AddSubgroup (ZMod 9), IsCoatom M → x ∉ M} =
      ((Finset.univ.filter fun x : ZMod 9 => ¬ 3 ∣ x.val : Finset (ZMod 9)) : Set (ZMod 9)) := by
    ext x; rw [Set.mem_ofPred_eq, mod_outside, f9, Finset.mem_coe]; revert x; decide +kernel
  have e6 : {x : ZMod 6 | ∀ M : AddSubgroup (ZMod 6), IsCoatom M → x ∉ M} =
      (({1, 5} : Finset (ZMod 6)) : Set (ZMod 6)) := by
    ext x; rw [Set.mem_ofPred_eq, mod_outside, f6, Finset.mem_coe]; revert x; decide +kernel
  refine ⟨⟨?_, ?_, ?_, fun G _ a b c h => ?_⟩, fun G _ _ => outside_iff, ⟨by rw [e8]; simp,
    by rw [e9]; simp, by rw [e6]; simp⟩, fun G _ a b c h x hx => ?_, four_exists⟩
  · change Nat.card {x : ZMod 8 | ∀ M : AddSubgroup (ZMod 8), IsCoatom M → x ∉ M} = 4
    rw [Nat.card_coe_set_eq, e8, Set.ncard_coe_finset]; decide +kernel
  · change Nat.card {x : ZMod 9 | ∀ M : AddSubgroup (ZMod 9), IsCoatom M → x ∉ M} = 6
    rw [Nat.card_coe_set_eq, e9, Set.ncard_coe_finset]; decide +kernel
  · change Nat.card {x : ZMod 6 | ∀ M : AddSubgroup (ZMod 6), IsCoatom M → x ∉ M} = 2
    rw [Nat.card_coe_set_eq, e6, Set.ncard_coe_finset]; decide +kernel
  · have : IsEmpty {x : G // ∀ M : Subgroup G, IsCoatom M → x ∉ M} := ⟨fun ⟨x, hx⟩ => by
      rcases h.all x with rfl | rfl | rfl | rfl
      · exact hx _ h.coatom (one_mem _)
      · exact hx _ h.coatom (Subgroup.mem_zpowers _)
      · exact hx _ h.turn.coatom (Subgroup.mem_zpowers _)
      · exact hx _ h.turn.turn.coatom (Subgroup.mem_zpowers _)⟩
    exact Nat.card_of_isEmpty
  · have sq : x ^ 2 = 1 := by
      rcases h.all x with rfl | rfl | rfl | rfl
      exacts [one_pow 2, h.sq.1, h.sq.2.1, h.sq.2.2]
    exact ⟨by ext y; exact mem_powers sq y, by rw [Nat.card_zpowers, orderOf_eq_prime sq hx]⟩

/-! ### Few subgroups -/

/-- A cyclic group of order `n` has as many subgroups as `n` has positive divisors. -/
theorem card_subgroups_cyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have og : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun H : Subgroup G =>
    (⟨Nat.card H, Nat.mem_divisors.2 ⟨Subgroup.card_subgroup_dvd_card H, Nat.card_pos.ne'⟩⟩ :
      ((Nat.card G).divisors : Set ℕ))) ⟨fun H K e => ?_, fun ⟨d, hd⟩ => ?_⟩)
  · have e : Nat.card H = Nat.card K := congrArg Subtype.val e
    have roots : ∀ L : Subgroup G, (L : Set G) =
        ((Finset.univ.filter fun x : G => x ^ Nat.card L = 1 : Finset G) : Set G) := fun L => by
      refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_ (Set.toFinite _)
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : L)))
      · rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
        exact IsCyclic.card_pow_eq_one_le Nat.card_pos
    exact SetLike.coe_injective (by rw [roots H, roots K, e])
  · obtain ⟨⟨k, hk⟩, h0⟩ := Nat.mem_divisors.1 hd
    refine ⟨Subgroup.zpowers (g ^ k), Subtype.ext ?_⟩
    have k0 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
    change Nat.card (Subgroup.zpowers (g ^ k)) = d
    rw [Nat.card_zpowers, orderOf_pow_of_dvd k0 (by rw [og, hk]; exact Dvd.intro_left _ rfl), og, hk,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero k0)]

/-- A number with exactly three positive divisors is the square of a prime number, and conversely. -/
theorem three_divisors (n : ℕ) : n.divisors.card = 3 ↔ ∃ p, p.Prime ∧ n = p ^ 2 := by
  constructor
  · intro h
    have n0 : n ≠ 0 := by rintro rfl; simp at h
    have n1 : n ≠ 1 := by rintro rfl; simp at h
    have pr := Nat.minFac_prime n1
    obtain ⟨m, hm⟩ := n.minFac_dvd
    have m0 : m ≠ 0 := by rintro rfl; exact n0 hm
    have np : ¬ n.Prime := fun p => by rw [p.divisors, Finset.card_pair p.one_lt.ne] at h; omega
    have m1 : m ≠ 1 := by
      rintro rfl
      rw [mul_one] at hm
      exact np (hm ▸ pr)
    have p1 := pr.one_lt
    have mn : m < n := by
      have := Nat.pos_of_ne_zero m0
      calc m < n.minFac * m := by nlinarith
        _ = n := hm.symm
    have pn : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (Nat.pos_of_ne_zero n0))
      fun e => np (e ▸ pr)
    refine ⟨n.minFac, pr, ?_⟩
    have : m = n.minFac := by
      by_contra c
      have sub : ({1, n.minFac, m, n} : Finset ℕ) ⊆ n.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Nat.mem_divisors.2 ⟨?_, n0⟩
        rcases hx with e | e | e | e
        · simp [e]
        · exact e ▸ n.minFac_dvd
        · exact e ▸ Dvd.intro_left _ hm.symm
        · simp [e]
      have := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair mn.ne, h] at this
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm c, pn.ne⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨p1.ne, Ne.symm m1, Ne.symm n1⟩
    rw [pow_two]
    rwa [this] at hm
  · rintro ⟨p, pr, rfl⟩
    rw [Nat.divisors_prime_pow pr]; simp

/-- An infinite cyclic group has infinitely many subgroups. -/
theorem infinite_subgroups (G : Type*) [Group G] [Infinite G] [IsCyclic G] : Infinite (Subgroup G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have o : orderOf g = 0 := Infinite.orderOf_eq_zero_of_forall_mem_zpowers hg
  refine Infinite.of_injective (fun n : ℕ => Subgroup.zpowers (g ^ n)) fun m n e => ?_
  have inj := injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 o)
  have key : ∀ m n : ℕ, Subgroup.zpowers (g ^ m) = Subgroup.zpowers (g ^ n) → n ∣ m := fun m n e => by
    obtain ⟨k, hk⟩ : g ^ m ∈ Subgroup.zpowers (g ^ n) := e ▸ Subgroup.mem_zpowers _
    have : g ^ ((n : ℤ) * k) = g ^ (m : ℤ) := by rw [zpow_mul]; simpa using hk
    exact Int.natCast_dvd_natCast.1 (Dvd.intro _ (inj this))
  exact Nat.dvd_antisymm (key n m e.symm) (key m n e)

/-- A group with exactly three subgroups is cyclic, and the third subgroup shows a generator. -/
theorem generator_of_three (G : Type*) [Group G] (h : Nat.card (Subgroup G) = 3) :
    ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ (∀ L, L = ⊥ ∨ L = H ∨ L = ⊤) ∧
      ∀ g, g ∉ H → Subgroup.zpowers g = ⊤ := by
  have nt : (⊥ : Subgroup G) ≠ ⊤ := fun e => by
    have : Subsingleton (Subgroup G) := subsingleton_of_bot_eq_top e
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  obtain ⟨x, y, z, xy, xz, yz, e⟩ := Set.ncard_eq_three.1 ((Set.ncard_univ (Subgroup G)).trans h)
  have all : ∀ L : Subgroup G, L = x ∨ L = y ∨ L = z := fun L => by
    simpa [e] using Set.mem_univ L
  obtain ⟨H, b, t, a⟩ : ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ ∀ L, L = ⊥ ∨ L = H ∨ L = ⊤ := by
    rcases all ⊥ with hb | hb | hb <;> rcases all ⊤ with ht | ht | ht
    · exact absurd (hb.trans ht.symm) nt
    · exact ⟨z, by rw [hb]; exact xz.symm, by rw [ht]; exact yz.symm, fun L => by
        rw [hb, ht]; have := all L; tauto⟩
    · exact ⟨y, by rw [hb]; exact xy.symm, by rw [ht]; exact yz, fun L => by
        rw [hb, ht]; have := all L; tauto⟩
    · exact ⟨z, by rw [hb]; exact yz.symm, by rw [ht]; exact xz.symm, fun L => by
        rw [hb, ht]; have := all L; tauto⟩
    · exact absurd (hb.trans ht.symm) nt
    · exact ⟨x, by rw [hb]; exact xy, by rw [ht]; exact xz, fun L => by
        rw [hb, ht]; have := all L; tauto⟩
    · exact ⟨y, by rw [hb]; exact yz, by rw [ht]; exact xy.symm, fun L => by
        rw [hb, ht]; have := all L; tauto⟩
    · exact ⟨x, by rw [hb]; exact xz, by rw [ht]; exact xy, fun L => by
        rw [hb, ht]; have := all L; tauto⟩
    · exact absurd (hb.trans ht.symm) nt
  refine ⟨H, b, t, a, fun g hg => ?_⟩
  rcases a (Subgroup.zpowers g) with e | e | e
  · rw [Subgroup.zpowers_eq_bot] at e
    exact absurd (e ▸ H.one_mem) hg
  · exact absurd (e ▸ Subgroup.mem_zpowers g) hg
  · exact e

/-- So a group with exactly three subgroups is cyclic. -/
theorem cyclic_of_three (G : Type*) [Group G] (h : Nat.card (Subgroup G) = 3) : IsCyclic G := by
  obtain ⟨H, -, t, -, gen⟩ := generator_of_three G h
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra c
    push Not at c
    exact t (eq_top_iff.2 fun g _ => c g)
  exact ⟨g, fun x => (Subgroup.eq_top_iff' _).1 (gen g hg) x⟩

/-- And it is finite. -/
theorem finite_of_three (G : Type*) [Group G] (h : Nat.card (Subgroup G) = 3) : ¬ Infinite G := fun _ => by
  have := cyclic_of_three G h
  have := infinite_subgroups G
  rw [Nat.card_eq_zero_of_infinite] at h
  omega

/-- A group of order `3` has only two subgroups. -/
theorem order_three (G : Type*) [Group G] (h : Nat.card G = 3) : Nat.card (Subgroup G) = 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := isCyclic_of_prime_card h
  rw [card_subgroups_cyclic, h]; decide +kernel

/-- Drill `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything/three-subgroups`. A group with exactly three subgroups is cyclic, and its order is the square of
a prime number; so it is finite. Its order need not be `3` and need not be `4`: a group of order `3` has only
two subgroups, and the residues modulo `9` have three. The rest are the steps of the explanation: any element
outside the third subgroup generates the group, an infinite cyclic group has infinitely many subgroups, a
cyclic group of order `n` has as many as `n` has positive divisors, and the numbers with exactly three
divisors are the squares of the prime numbers. Conversely every cyclic group of order `p²` has three. -/
theorem three_subgroups :
    ((∀ (G : Type*) [Group G], Nat.card (Subgroup G) = 3 →
        IsCyclic G ∧ ∃ p, p.Prime ∧ Nat.card G = p ^ 2) ∧
      (∀ (G : Type*) [Group G], Nat.card (Subgroup G) = 3 → Nat.card G ≠ 3) ∧
      (¬ ∀ (G : Type) [Group G], Nat.card (Subgroup G) = 3 → Nat.card G = 4) ∧
      (∀ (G : Type*) [Group G], Nat.card (Subgroup G) = 3 → ¬ Infinite G)) ∧
    ((∀ (G : Type*) [Group G], Nat.card G = 3 → Nat.card (Subgroup G) = 2) ∧
      Nat.card (Subgroup (Multiplicative (ZMod 4))) = 3 ∧ Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      Nat.card (Subgroup (Multiplicative (ZMod 9))) = 3 ∧ Nat.card (Multiplicative (ZMod 9)) = 9) ∧
    (∀ (G : Type*) [Group G], Nat.card (Subgroup G) = 3 →
      ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ (∀ L, L = ⊥ ∨ L = H ∨ L = ⊤) ∧
        ∀ g, g ∉ H → Subgroup.zpowers g = ⊤) ∧
    (∀ (G : Type*) [Group G] [Infinite G] [IsCyclic G], Infinite (Subgroup G)) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G],
      Nat.card (Subgroup G) = (Nat.card G).divisors.card) ∧
    (∀ n : ℕ, n.divisors.card = 3 ↔ ∃ p, p.Prime ∧ n = p ^ 2) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G] (p : ℕ), p.Prime → Nat.card G = p ^ 2 →
      Nat.card (Subgroup G) = 3) := by
  have n4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
  have n9 : Nat.card (Multiplicative (ZMod 9)) = 9 := by simp
  have four : Nat.card (Subgroup (Multiplicative (ZMod 4))) = 3 := by
    rw [card_subgroups_cyclic, n4]; decide +kernel
  have nine : Nat.card (Subgroup (Multiplicative (ZMod 9))) = 3 := by
    rw [card_subgroups_cyclic, n9]; decide +kernel
  refine ⟨⟨fun G _ h => ⟨cyclic_of_three G h, ?_⟩, fun G _ h h3 => ?_, fun h => ?_, fun G _ => finite_of_three G⟩,
    ⟨fun G _ => order_three G, four, n4, nine, n9⟩, fun G _ => generator_of_three G,
    fun G _ _ _ => infinite_subgroups G, fun G _ _ _ => card_subgroups_cyclic G, three_divisors,
    fun G _ _ p hp h => ?_⟩
  · have := not_infinite_iff_finite.1 (finite_of_three G h)
    have := cyclic_of_three G h
    exact (three_divisors _).1 ((card_subgroups_cyclic G).symm.trans h)
  · have := order_three G h3
    omega
  · have := h _ nine
    omega
  · have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero 2 hp.ne_zero)
    rw [card_subgroups_cyclic]
    exact (three_divisors _).2 ⟨p, hp, h⟩

end Arche.Drills.Items.JustBeforeEverything
