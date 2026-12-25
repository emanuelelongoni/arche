import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.MaximalOrder

open Shared Monoid

universe u
variable {G : Type u} [Group G]

/-- `g ^ k = 1` for every `g` exactly when `k` is a common multiple of the element orders. -/
theorem kills_iff_common_multiple (k : ℕ) :
    (∀ g : G, g ^ k = 1) ↔ ∀ d ∈ Set.range (orderOf : G → ℕ), d ∣ k := by
  simp [orderOf_dvd_iff_pow_eq_one]

/-- Statement 1: with finite exponent, finitely many orders occur, the exponent is their least
common multiple, and the integers `n` with `g ^ n = 1` for all `g` are its multiples. -/
theorem statement_one (h : ExponentExists G) :
    (∀ n : ℤ, (∀ g : G, g ^ n = 1) ↔ (exponent G : ℤ) ∣ n) ∧
    ∃ fin : (Set.range (orderOf : G → ℕ)).Finite, exponent G = fin.toFinset.lcm id := by
  have hE : 0 < exponent G := h.exponent_pos
  -- every order divides `E`, so finitely many occur
  have ord (g : G) : orderOf g ∣ exponent G := orderOf_dvd_of_pow_eq_one (pow_exponent_eq_one g)
  have fin : (Set.range (orderOf : G → ℕ)).Finite := by
    refine (Nat.divisors (exponent G)).finite_toSet.subset ?_
    rintro _ ⟨g, rfl⟩
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨ord g, hE.ne'⟩)
  let L := fin.toFinset.lcm id
  have common (k : ℕ) : (∀ g : G, g ^ k = 1) ↔ L ∣ k := by
    rw [kills_iff_common_multiple, Finset.lcm_dvd_iff]
    simp
  have LE : L ∣ exponent G := (common _).mp pow_exponent_eq_one
  have Lpos : 0 < L := Nat.pos_of_dvd_of_pos LE hE
  -- the least positive integer that kills `G` is `L`
  have eq : exponent G = L := le_antisymm
    (exponent_min' L Lpos ((common L).mpr dvd_rfl)) (Nat.le_of_dvd hE LE)
  refine ⟨fun n => ?_, fin, eq⟩
  rw [Int.natCast_dvd, eq, ← common]
  refine forall_congr' fun g => ?_
  rcases Int.natAbs_eq n with e | e
  · conv_lhs => rw [e, zpow_natCast]
  · conv_lhs => rw [e, zpow_neg, zpow_natCast, inv_eq_one]

theorem dvd_of_kills (h : ExponentExists G) {k : ℕ} (hk : ∀ g : G, g ^ k = 1) :
    exponent G ∣ k := by
  have := ((statement_one h).1 k).mp fun g => by rw [zpow_natCast, hk]
  exact_mod_cast this

/-- If `m(G)` is defined, `M = lcm(1, …, m(G))` is positive and kills `G`. -/
theorem lcm_kills {m : ℕ} (hm : IsLargestOrder G m) :
    0 < (Finset.Icc 1 m).lcm id ∧ ∀ g : G, g ^ (Finset.Icc 1 m).lcm id = 1 := by
  constructor
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    simp at h0
  · intro g
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Finset.dvd_lcm (f := id)
      (Finset.mem_Icc.mpr ⟨(hm.1 g).orderOf_pos, hm.2.2 ⟨g, rfl⟩⟩)

/-- A non-empty bounded set of orders has a largest member. -/
theorem largest_of_bounded (h : ∀ g : G, IsOfFinOrder g)
    (hb : ∃ B : ℕ, ∀ g : G, orderOf g ≤ B) : ∃ m, IsLargestOrder G m := by
  obtain ⟨B, hB⟩ := hb
  have bdd : BddAbove (Set.range (orderOf : G → ℕ)) := ⟨B, by rintro _ ⟨g, rfl⟩; exact hB g⟩
  exact ⟨_, h, Nat.sSup_mem ⟨_, 1, rfl⟩ bdd, fun _ hd => le_csSup bdd hd⟩

theorem bounded_of_exponent (h : ExponentExists G) :
    (∀ g : G, IsOfFinOrder g) ∧ ∃ B : ℕ, ∀ g : G, orderOf g ≤ B := by
  have hE : 0 < exponent G := h.exponent_pos
  have ord (g : G) : orderOf g ∣ exponent G := orderOf_dvd_of_pow_eq_one (pow_exponent_eq_one g)
  exact ⟨fun g => orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos (ord g) hE),
    _, fun g => Nat.le_of_dvd hE (ord g)⟩

/-- Statement 2. -/
theorem statement_two :
    [ExponentExists G, (∀ g : G, IsOfFinOrder g) ∧ ∃ B : ℕ, ∀ g : G, orderOf g ≤ B,
      ∃ m, IsLargestOrder G m].TFAE ∧
    ∀ m, IsLargestOrder G m → m ∣ exponent G ∧ exponent G ∣ (Finset.Icc 1 m).lcm id := by
  have back : (∃ m, IsLargestOrder G m) → ExponentExists G := fun ⟨_, hm⟩ =>
    ⟨_, (lcm_kills hm).1, (lcm_kills hm).2⟩
  refine ⟨?_, fun m hm => ⟨?_, dvd_of_kills (back ⟨m, hm⟩) (lcm_kills hm).2⟩⟩
  · tfae_have 1 → 2 := bounded_of_exponent
    tfae_have 2 → 3 := fun h => largest_of_bounded h.1 h.2
    tfae_have 3 → 1 := back
    tfae_finish
  · obtain ⟨g, hg⟩ := hm.2.1
    exact hg ▸ orderOf_dvd_of_pow_eq_one (pow_exponent_eq_one g)

/-- Statement 3. -/
theorem statement_three [Finite G] : ExponentExists G ∧ exponent G ∣ Nat.card G := by
  have kills (g : G) : g ^ Nat.card G = 1 := by
    -- Lagrange for the subgroup `⟨g⟩`
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← Nat.card_zpowers]
    exact Subgroup.card_subgroup_dvd_card _
  have h : ExponentExists G := ⟨_, Nat.card_pos, kills⟩
  exact ⟨h, dvd_of_kills h kills⟩

/-- Statement 4, for `m = m(G)`. -/
theorem statement_four (h : ExponentExists G) {m : ℕ} (hm : IsLargestOrder G m) :
    [m = exponent G, ∀ g : G, orderOf g ∣ m, ∃ g : G, orderOf g = exponent G].TFAE := by
  have mE : m ∣ exponent G := (statement_two.2 m hm).1
  tfae_have 1 → 2 := fun e g => e ▸ orderOf_dvd_of_pow_eq_one (pow_exponent_eq_one g)
  tfae_have 2 → 3 := by
    intro all
    have Em : exponent G ∣ m := dvd_of_kills h fun g => orderOf_dvd_iff_pow_eq_one.mp (all g)
    obtain ⟨g, hg⟩ := hm.2.1
    exact ⟨g, hg.trans (Nat.dvd_antisymm mE Em)⟩
  tfae_have 3 → 1 := by
    rintro ⟨g, hg⟩
    exact le_antisymm (Nat.le_of_dvd h.exponent_pos mE) (hg ▸ hm.2.2 ⟨g, rfl⟩)
  tfae_finish

/-- The conditions in 4 can fail: `m(S₃) = 3` and `exp(S₃) = 6`. -/
theorem symmetric_three :
    IsLargestOrder (Equiv.Perm (Fin 3)) 3 ∧ exponent (Equiv.Perm (Fin 3)) = 6 := by
  have h2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have h3 : orderOf (finRotate 3) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have all : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
  have six : ∀ g : Equiv.Perm (Fin 3), g ^ 6 = 1 := by decide
  refine ⟨⟨fun g => isOfFinOrder_of_finite g, ⟨_, h3⟩, ?_⟩, ?_⟩
  · rintro _ ⟨g, rfl⟩
    rcases all g with e | e
    · exact (orderOf_le_of_pow_eq_one (by norm_num) e).trans (by norm_num)
    · exact orderOf_le_of_pow_eq_one (by norm_num) e
  · have ex : ExponentExists (Equiv.Perm (Fin 3)) := (statement_three).1
    refine Nat.dvd_antisymm (dvd_of_kills ex six) ?_
    have d2 : 2 ∣ exponent (Equiv.Perm (Fin 3)) := h2.symm.dvd.trans <| orderOf_dvd_of_pow_eq_one
      (pow_exponent_eq_one _)
    have d3 : 3 ∣ exponent (Equiv.Perm (Fin 3)) := h3.symm.dvd.trans <| orderOf_dvd_of_pow_eq_one
      (pow_exponent_eq_one _)
    omega

/-- grp.abelian.maximal-order-and-exponent.proof-orders-divide. -/
theorem exponent_and_largest_order (G : Type u) [Group G] :
    (ExponentExists G →
      (∀ n : ℤ, (∀ g : G, g ^ n = 1) ↔ (exponent G : ℤ) ∣ n) ∧
      ∃ fin : (Set.range (orderOf : G → ℕ)).Finite, exponent G = fin.toFinset.lcm id) ∧
    ([ExponentExists G, (∀ g : G, IsOfFinOrder g) ∧ ∃ B : ℕ, ∀ g : G, orderOf g ≤ B,
      ∃ m, IsLargestOrder G m].TFAE ∧
      ∀ m, IsLargestOrder G m → m ∣ exponent G ∧ exponent G ∣ (Finset.Icc 1 m).lcm id) ∧
    (Finite G → ExponentExists G ∧ exponent G ∣ Nat.card G) ∧
    (ExponentExists G → ∀ m, IsLargestOrder G m →
      [m = exponent G, ∀ g : G, orderOf g ∣ m, ∃ g : G, orderOf g = exponent G].TFAE) ∧
    (IsLargestOrder (Equiv.Perm (Fin 3)) 3 ∧ exponent (Equiv.Perm (Fin 3)) = 6) :=
  ⟨statement_one, statement_two, fun _ => statement_three,
    fun h _ hm => statement_four h hm, symmetric_three⟩

end Arche.Lessons.CertFour.AbFinite.MaximalOrder
