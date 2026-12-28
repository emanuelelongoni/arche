import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Drills.Items.Commuting
import Arche.Lessons.Sol.L8.B23

/-!
Certificates for worked solutions: counting in two ways 13 to 15, definition on generators and
relations 01 to 05.
-/

namespace Arche.Lessons.Sol.L8.B65

open Subgroup DihedralGroup Filter

/-! ### Commuting pairs in dihedral groups -/

section D

variable {n : ℕ}

theorem two_mul_zero_odd (ho : Odd n) (k : ZMod n) : 2 * k = 0 ↔ k = 0 := by
  have h2 : IsUnit (2 : ZMod n) := by
    have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 ho)).isUnit
    simpa using this
  exact h2.mul_right_eq_zero

theorem two_mul_zero_even [NeZero n] (he : Even n) (k : ZMod n) :
    2 * k = 0 ↔ k = 0 ∨ k = ((n / 2 : ℕ) : ZMod n) := by
  obtain ⟨m, hm⟩ := he
  have hm2 : n / 2 = m := by omega
  rw [hm2]
  constructor
  · intro h
    have h1 : ((2 * k.val : ℕ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
    have hlt := k.val_lt
    have : c < 2 := by
      by_contra hh
      have := Nat.mul_le_mul_left n (Nat.le_of_not_lt hh)
      omega
    interval_cases c
    · left
      exact (ZMod.val_eq_zero k).1 (by omega)
    · right
      have : k.val = m := by omega
      rw [← this, ZMod.natCast_zmod_val]
  · rintro (rfl | rfl)
    · simp
    · have : ((2 * m : ℕ) : ZMod n) = 0 := by
        rw [show 2 * m = n by omega, ZMod.natCast_self]
      simpa using this

theorem r_eq_one (k : ZMod n) : (r k : DihedralGroup n) = 1 ↔ k = 0 := by
  rw [one_def, r.injEq]

theorem sr_ne_one (j : ZMod n) : (sr j : DihedralGroup n) ≠ 1 := by
  rw [one_def]; intro h; cases h

theorem comm_r_r (k j : ZMod n) : Commute (r k) (r j : DihedralGroup n) := by
  change r k * r j = r j * r k
  rw [r_mul_r, r_mul_r, add_comm]

theorem comm_r_sr (k j : ZMod n) : Commute (r k) (sr j : DihedralGroup n) ↔ 2 * k = 0 := by
  change r k * sr j = sr j * r k ↔ _
  rw [r_mul_sr, sr_mul_r, sr.injEq]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

theorem comm_sr_sr (j i : ZMod n) :
    Commute (sr j) (sr i : DihedralGroup n) ↔ 2 * (j - i) = 0 := by
  change sr j * sr i = sr i * sr j ↔ _
  rw [sr_mul_sr, sr_mul_sr, r.injEq]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

theorem r_sq (k : ZMod n) : (r k : DihedralGroup n) ^ 2 = 1 ↔ 2 * k = 0 := by
  rw [pow_two, r_mul_r, one_def, r.injEq, two_mul]

theorem cent_central [NeZero n] (k : ZMod n) (hk : 2 * k = 0) :
    centralizer ({r k} : Set (DihedralGroup n)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_centralizer_singleton_iff]
  cases g with
  | r j => exact comm_r_r j k
  | sr j => exact ((comm_r_sr k j).2 hk).symm

theorem cent_rotation [NeZero n] (k : ZMod n) (hk : 2 * k ≠ 0) :
    centralizer ({r k} : Set (DihedralGroup n)) = zpowers (r 1) ∧
      Nat.card (centralizer ({r k} : Set (DihedralGroup n))) = n := by
  have h : centralizer ({r k} : Set (DihedralGroup n)) = zpowers (r 1) := by
    ext g
    rw [mem_centralizer_singleton_iff, mem_zpowers_iff]
    cases g with
    | r j =>
      refine ⟨fun _ => ⟨(j.val : ℤ), ?_⟩, fun _ => comm_r_r j k⟩
      rw [r_one_zpow]; simp
    | sr j =>
      constructor
      · intro h
        exact absurd ((comm_r_sr k j).1 (Commute.symm h)) hk
      · rintro ⟨z, hz⟩
        rw [r_one_zpow] at hz
        cases hz
  refine ⟨h, ?_⟩
  rw [h, Nat.card_zpowers, orderOf_r_one]

theorem cent_refl_odd (ho : Odd n) (j : ZMod n) :
    (centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n)) = {1, sr j} ∧
      Nat.card (centralizer ({sr j} : Set (DihedralGroup n))) = 2 := by
  have h : (centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n)) = {1, sr j} := by
    ext g
    rw [SetLike.mem_coe, mem_centralizer_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases g with
    | r k =>
      rw [comm_r_sr, two_mul_zero_odd ho, r_eq_one, or_iff_left (by intro h; cases h)]
    | sr i =>
      rw [comm_sr_sr, two_mul_zero_odd ho, sub_eq_zero, or_iff_right (sr_ne_one i), sr.injEq]
  refine ⟨h, ?_⟩
  change Nat.card ((centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n))) = 2
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair (sr_ne_one j).symm]

theorem cent_refl_even [NeZero n] (hn : 3 ≤ n) (he : Even n) (j : ZMod n) :
    (centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n))
        = {1, r ((n / 2 : ℕ) : ZMod n), sr j, sr (j + ((n / 2 : ℕ) : ZMod n))} ∧
      Nat.card (centralizer ({sr j} : Set (DihedralGroup n))) = 4 := by
  set m : ZMod n := ((n / 2 : ℕ) : ZMod n) with hm
  have hm0 : m ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff _ _).1 h
    have := Nat.le_of_dvd (by omega) this
    omega
  have h : (centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n))
      = {1, r m, sr j, sr (j + m)} := by
    ext g
    rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    cases g with
    | r k =>
      rw [comm_r_sr, two_mul_zero_even he, ← hm, r_eq_one, r.injEq]
      constructor
      · rintro (h | h)
        exacts [Or.inl h, Or.inr (Or.inl h)]
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · simp [reduceCtorEq] at h
        · simp [reduceCtorEq] at h
    | sr i =>
      rw [comm_sr_sr, two_mul_zero_even he, ← hm, sub_eq_zero, sub_eq_iff_eq_add',
        sr.injEq, sr.injEq]
      constructor
      · rintro (h | h)
        exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
      · rintro (h | h | h | h)
        · exact absurd h (sr_ne_one i)
        · simp [reduceCtorEq] at h
        · exact Or.inl h
        · exact Or.inr h
  refine ⟨h, ?_⟩
  change Nat.card ((centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n))) = 4
  rw [h, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_pair]
  all_goals
    try simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, one_def, r.injEq,
      reduceCtorEq, not_false_eq_true, and_self, and_true]
  all_goals
    first
    | exact hm0.symm
    | exact fun h => hm0 (by rw [sr.injEq] at h; linear_combination -h)

abbrev Pairs (n : ℕ) := {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1}

theorem classes (hn : 3 ≤ n) :
    (Odd n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2) ∧
    (Even n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 6) / 2) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨fun ho => Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise16OddClassCount ho,
    fun he => Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise16EvenClassCount hn he⟩

theorem pairs_formula (hn : 3 ≤ n) :
    (Odd n → Nat.card (Pairs n) = n * (n + 3)) ∧
    (Even n → Nat.card (Pairs n) = n * (n + 6)) := by
  have : NeZero n := ⟨by omega⟩
  have h : Nat.card (Pairs n)
      = Nat.card (ConjClasses (DihedralGroup n)) * (2 * n) := by
    rw [← DihedralGroup.nat_card]
    exact card_comm_eq_card_conjClasses_mul_card (DihedralGroup n)
  constructor
  · intro ho
    rw [h, (classes hn).1 ho]
    have : (n + 3) / 2 * 2 = n + 3 := by
      obtain ⟨m, hm⟩ := ho; omega
    rw [← mul_assoc, this, mul_comm]
  · intro he
    rw [h, (classes hn).2 he]
    have : (n + 6) / 2 * 2 = n + 6 := by
      obtain ⟨m, hm⟩ := he; omega
    rw [← mul_assoc, this, mul_comm]

theorem half (hn : 3 ≤ n) :
    (2 * n) ^ 2 ≤ 2 * Nat.card (Pairs n) ↔ n = 3 ∨ n = 4 ∨ n = 6 := by
  have e : (2 * n) ^ 2 = n * (4 * n) := by ring
  rcases Nat.even_or_odd n with he | ho
  · rw [(pairs_formula hn).2 he, e, show 2 * (n * (n + 6)) = n * (2 * n + 12) by ring,
      Nat.mul_le_mul_left_iff (by omega)]
    obtain ⟨m, hm⟩ := he
    omega
  · rw [(pairs_formula hn).1 ho, e, show 2 * (n * (n + 3)) = n * (2 * n + 6) by ring,
      Nat.mul_le_mul_left_iff (by omega)]
    obtain ⟨m, hm⟩ := ho
    omega

theorem conj_r [NeZero n] (k : ZMod n) (y : DihedralGroup n) :
    IsConj (r k) y ↔ y = r k ∨ y = r (-k) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    cases g with
    | r j => left; rw [inv_r, r_mul_r, r_mul_r, r.injEq]; ring
    | sr j => right; rw [inv_sr, sr_mul_r, sr_mul_sr, r.injEq]; ring
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, by rw [inv_sr, sr_mul_r, sr_mul_sr, r.injEq]; ring⟩

theorem conj_sr [NeZero n] (j : ZMod n) (y : DihedralGroup n) :
    IsConj (sr j) y ↔ ∃ c : ZMod n, y = sr (j + 2 * c) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    cases g with
    | r i =>
      refine ⟨-i, ?_⟩
      rw [inv_r, r_mul_sr, sr_mul_r, sr.injEq]; ring
    | sr i =>
      refine ⟨i - j, ?_⟩
      rw [inv_sr, sr_mul_sr, r_mul_sr, sr.injEq]; ring
  · rintro ⟨c, rfl⟩
    exact ⟨r (-c), by rw [inv_r, r_mul_sr, sr_mul_r, sr.injEq]; ring⟩

theorem refl_classes [NeZero n] (hn : 3 ≤ n) :
    (Odd n → ∀ j i : ZMod n, IsConj (sr j) (sr i : DihedralGroup n)) ∧
    (Even n → ¬ IsConj (sr 0) (sr 1 : DihedralGroup n) ∧
      (∀ j : ZMod n, IsConj (sr 0) (sr j : DihedralGroup n)
        ∨ IsConj (sr 1) (sr j : DihedralGroup n)) ∧
      ∀ j : ZMod n, Nat.card {y : DihedralGroup n // IsConj (sr j) y} = n / 2) := by
  constructor
  · intro ho j i
    rw [conj_sr]
    have h2 : IsUnit (2 : ZMod n) := by
      have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 ho)).isUnit
      simpa using this
    obtain ⟨u, hu⟩ := h2
    refine ⟨(↑u⁻¹ : ZMod n) * (i - j), ?_⟩
    rw [sr.injEq, ← hu, Units.mul_inv_cancel_left]; ring
  · intro he
    have h2 : 2 ∣ n := even_iff_two_dvd.1 he
    have not01 : ¬ IsConj (sr 0) (sr 1 : DihedralGroup n) := by
      rw [conj_sr]
      rintro ⟨c, hc⟩
      rw [sr.injEq, zero_add] at hc
      have := congrArg (ZMod.castHom h2 (ZMod 2)) hc
      rw [map_one, map_mul, map_ofNat] at this
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at this
      exact one_ne_zero this
    have two : ∀ j : ZMod n, IsConj (sr 0) (sr j : DihedralGroup n)
        ∨ IsConj (sr 1) (sr j : DihedralGroup n) := by
      intro j
      rw [conj_sr, conj_sr]
      rcases Nat.even_or_odd j.val with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine Or.inl ⟨(c : ZMod n), ?_⟩
        rw [sr.injEq, ← ZMod.natCast_zmod_val j, hc]; push_cast; ring
      · refine Or.inr ⟨(c : ZMod n), ?_⟩
        rw [sr.injEq, ← ZMod.natCast_zmod_val j, hc]; push_cast; ring
    refine ⟨not01, two, fun j => ?_⟩
    have c4 : Nat.card (centralizer ({sr j} : Set (DihedralGroup n))) = 4 :=
      (cent_refl_even hn he j).2
    have orb : Nat.card {y : DihedralGroup n // IsConj (sr j) y}
        = (centralizer ({sr j} : Set (DihedralGroup n))).index := by
      have h1 := MulAction.index_stabilizer (ConjAct (DihedralGroup n))
        (sr j : DihedralGroup n)
      rw [ConjAct.stabilizer_eq_centralizer] at h1
      have h3 : MulAction.orbit (ConjAct (DihedralGroup n)) (sr j : DihedralGroup n)
          = {y | IsConj (sr j) y} := by
        ext y
        rw [ConjAct.mem_orbit_conjAct, Set.mem_ofPred_eq, isConj_comm]
      rw [h3, ← Nat.card_coe_set_eq] at h1
      exact h1.symm
    have := (centralizer ({sr j} : Set (DihedralGroup n))).card_mul_index
    rw [c4, DihedralGroup.nat_card, ← orb] at this
    omega

theorem proportion_bounds (hn : 3 ≤ n) :
    (n : ℝ) * (n + 3) ≤ Nat.card (Pairs n) ∧ (Nat.card (Pairs n) : ℝ) ≤ n * (n + 6) := by
  rcases Nat.even_or_odd n with he | ho
  · rw [(pairs_formula hn).2 he]; push_cast
    refine ⟨?_, le_rfl⟩
    gcongr; norm_num
  · rw [(pairs_formula hn).1 ho]; push_cast
    refine ⟨le_rfl, ?_⟩
    gcongr; norm_num

theorem limits :
    Tendsto (fun n : ℕ => (Nat.card (Pairs n) : ℝ) / (2 * n) ^ 2) atTop (nhds (1 / 4)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / Nat.card (Pairs n)) atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have key : ∀ c : ℝ, Tendsto (fun n : ℕ => 1 + c * (1 / (n : ℝ))) atTop (nhds 1) := by
    intro c
    simpa using (h0.const_mul c).const_add 1
  have e : ∀ c : ℝ, ∀ n : ℕ, 3 ≤ n → 1 + c * (1 / (n : ℝ)) = (n * (n + c)) / n ^ 2 := by
    intro c n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have r : Tendsto (fun n : ℕ => (Nat.card (Pairs n) : ℝ) / n ^ 2) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (key 3) (key 6) ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      rw [e 3 n hn]
      exact div_le_div_of_nonneg_right (proportion_bounds hn).1 (by positivity)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      rw [e 6 n hn]
      exact div_le_div_of_nonneg_right (proportion_bounds hn).2 (by positivity)
  constructor
  · refine (r.div_const 4).congr fun n => ?_
    rw [div_div]; congr 1; ring
  · have := r.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr fun n => ?_
    rw [inv_div]

end D

/-- x.tech.count-two-ways.13.solution -/
theorem commuting_pairs_dihedral :
    (∀ n : ℕ, 3 ≤ n →
      -- the relation and the three products
      (∀ k j i : ZMod n,
        (sr 0 : DihedralGroup n) * r k * sr 0 = r (-k) ∧
        r k * (r j * sr 0) = r (j + k) * (sr 0 : DihedralGroup n) ∧
        r j * sr 0 * r k = r (j - k) * (sr 0 : DihedralGroup n) ∧
        r j * sr 0 * (r i * sr 0) = (r (j - i) : DihedralGroup n)) ∧
      -- who commutes with whom
      (∀ k j i : ZMod n,
        Commute (r k) (r j : DihedralGroup n) ∧
        (Commute (r k) (sr j : DihedralGroup n) ↔ (r k : DihedralGroup n) ^ 2 = 1) ∧
        (Commute (sr j) (sr i : DihedralGroup n) ↔ (r (j - i) : DihedralGroup n) ^ 2 = 1)) ∧
      -- centralisers, n odd
      (Odd n →
        centralizer ({1} : Set (DihedralGroup n)) = ⊤ ∧
        Nat.card (DihedralGroup n) = 2 * n ∧
        (∀ k : ZMod n, k ≠ 0 →
          centralizer ({r k} : Set (DihedralGroup n)) = zpowers (r 1) ∧
          Nat.card (centralizer ({r k} : Set (DihedralGroup n))) = n) ∧
        (∀ j : ZMod n,
          (centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n)) = {1, sr j} ∧
          Nat.card (centralizer ({sr j} : Set (DihedralGroup n))) = 2)) ∧
      -- centralisers, n even
      (Even n →
        centralizer ({1} : Set (DihedralGroup n)) = ⊤ ∧
        centralizer ({r ((n / 2 : ℕ) : ZMod n)} : Set (DihedralGroup n)) = ⊤ ∧
        (∀ k : ZMod n, k ≠ 0 → k ≠ ((n / 2 : ℕ) : ZMod n) →
          centralizer ({r k} : Set (DihedralGroup n)) = zpowers (r 1) ∧
          Nat.card (centralizer ({r k} : Set (DihedralGroup n))) = n) ∧
        (∀ j : ZMod n,
          (centralizer ({sr j} : Set (DihedralGroup n)) : Set (DihedralGroup n))
            = {1, r ((n / 2 : ℕ) : ZMod n), sr j, sr (j + ((n / 2 : ℕ) : ZMod n))} ∧
          Nat.card (centralizer ({sr j} : Set (DihedralGroup n))) = 4)) ∧
      -- (b)
      (Odd n → Nat.card (Pairs n) = n * (n + 3)) ∧
      (Even n → Nat.card (Pairs n) = n * (n + 6)) ∧
      -- (c)
      Nat.card (Pairs n) = Nat.card (ConjClasses (DihedralGroup n))
        * Nat.card (DihedralGroup n) ∧
      (Odd n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2) ∧
      (Even n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 6) / 2) ∧
      -- (d)
      ((2 * n) ^ 2 ≤ 2 * Nat.card (Pairs n) ↔ n = 3 ∨ n = 4 ∨ n = 6) ∧
      -- the classes
      (∀ (k : ZMod n) (y : DihedralGroup n), IsConj (r k) y ↔ y = r k ∨ y = r (-k)) ∧
      (Odd n → ∀ j i : ZMod n, IsConj (sr j) (sr i : DihedralGroup n)) ∧
      (Even n → ¬ IsConj (sr 0) (sr 1 : DihedralGroup n) ∧
        (∀ j : ZMod n, IsConj (sr 0) (sr j : DihedralGroup n)
          ∨ IsConj (sr 1) (sr j : DihedralGroup n)) ∧
        ∀ j : ZMod n, Nat.card {y : DihedralGroup n // IsConj (sr j) y} = n / 2) ∧
      (∀ (j : ZMod n) (k : ZMod n), ¬ IsConj (sr j) (r k : DihedralGroup n))) ∧
    -- (a) and the proportions in (d)
    (Nat.card (Pairs 3) = 18 ∧ Nat.card (Pairs 4) = 40 ∧ Nat.card (Pairs 5) = 40 ∧
      Nat.card (Pairs 6) = 72) ∧
    (Nat.card (ConjClasses (DihedralGroup 3)) = 3 ∧ Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
      Nat.card (ConjClasses (DihedralGroup 5)) = 4 ∧
      Nat.card (ConjClasses (DihedralGroup 6)) = 6) ∧
    (commProb (DihedralGroup 3) = 1 / 2 ∧ commProb (DihedralGroup 4) = 5 / 8 ∧
      commProb (DihedralGroup 6) = 1 / 2) ∧
    (∀ (G : Type*) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) → commProb G ≤ 5 / 8) ∧
    (¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    -- the limit, and pairs of rotations
    Tendsto (fun n : ℕ => (Nat.card (Pairs n) : ℝ) / (2 * n) ^ 2) atTop (nhds (1 / 4)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / Nat.card (Pairs n)) atTop (nhds 1) := by
  have p3 : Nat.card (Pairs 3) = 18 := (pairs_formula (n := 3) (by norm_num)).1 (by decide)
  have p4 : Nat.card (Pairs 4) = 40 := (pairs_formula (n := 4) (by norm_num)).2 (by decide)
  have p5 : Nat.card (Pairs 5) = 40 := (pairs_formula (n := 5) (by norm_num)).1 (by decide)
  have p6 : Nat.card (Pairs 6) = 72 := (pairs_formula (n := 6) (by norm_num)).2 (by decide)
  have c3 : Nat.card (ConjClasses (DihedralGroup 3)) = 3 :=
    (classes (n := 3) (by norm_num)).1 (by decide)
  have c4 : Nat.card (ConjClasses (DihedralGroup 4)) = 5 :=
    (classes (n := 4) (by norm_num)).2 (by decide)
  have c5 : Nat.card (ConjClasses (DihedralGroup 5)) = 4 :=
    (classes (n := 5) (by norm_num)).1 (by decide)
  have c6 : Nat.card (ConjClasses (DihedralGroup 6)) = 6 :=
    (classes (n := 6) (by norm_num)).2 (by decide)
  refine ⟨?_, ⟨p3, p4, p5, p6⟩, ⟨c3, c4, c5, c6⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, limits.1, limits.2⟩
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have one : centralizer ({1} : Set (DihedralGroup n)) = ⊤ := by
      rw [one_def]; exact cent_central 0 (mul_zero _)
    refine ⟨?_, ?_, ?_, ?_, (pairs_formula hn).1, (pairs_formula hn).2, ?_, (classes hn).1,
      (classes hn).2, half hn, conj_r, (refl_classes hn).1, (refl_classes hn).2, ?_⟩
    · intro k j i
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [sr_mul_r, sr_mul_sr, r.injEq]; ring
      · rw [r_mul_sr, r_mul_sr, r_mul_sr, sr.injEq]; ring
      · rw [r_mul_sr, sr_mul_r, r_mul_sr, sr.injEq]; ring
      · rw [r_mul_sr, r_mul_sr, sr_mul_sr, r.injEq]; ring
    · intro k j i
      rw [r_sq, r_sq]
      exact ⟨comm_r_r k j, comm_r_sr k j, comm_sr_sr j i⟩
    · intro ho
      exact ⟨one, DihedralGroup.nat_card,
        fun k hk => cent_rotation k (fun h => hk ((two_mul_zero_odd ho k).1 h)),
        fun j => cent_refl_odd ho j⟩
    · intro he
      refine ⟨one, cent_central _ ((two_mul_zero_even he _).2 (Or.inr rfl)),
        fun k h1 h2 => cent_rotation k (fun h => ?_), fun j => cent_refl_even hn he j⟩
      rcases (two_mul_zero_even he k).1 h with h | h
      exacts [h1 h, h2 h]
    · exact card_comm_eq_card_conjClasses_mul_card (DihedralGroup n)
    · intro j k h
      obtain ⟨c, hc⟩ := (conj_sr j _).1 h
      cases hc
  · have h : Nat.card (ConjClasses (DihedralGroup 3)) = 3 := c3
    rw [commProb_def', h, DihedralGroup.nat_card]; norm_num
  · rw [commProb_def', c4, DihedralGroup.nat_card]; norm_num
  · rw [commProb_def', c6, DihedralGroup.nat_card]; norm_num
  · intro G _ _ h
    exact Arche.Drills.Items.Commuting.five_eighths h
  · intro h
    have := h (r 1) (sr 0)
    revert this
    decide

/-! ### A group with few roots of each order is cyclic -/

/-- x.tech.count-two-ways.14.solution -/
theorem cyclic_of_few_roots {G : Type*} [Group G] [Finite G]
    (h : ∀ d, d ∣ Nat.card G → Nat.card {x : G // x ^ d = 1} ≤ d) :
    Nat.card G = ∑ d ∈ (Nat.card G).divisors, Nat.card {x : G // orderOf x = d} ∧
    ∑ d ∈ (Nat.card G).divisors, Nat.totient d = Nat.card G ∧
    (∀ d, d ∣ Nat.card G → ∀ x : G, orderOf x = d →
      {y : G | y ^ d = 1} = (zpowers x : Set G) ∧
      Nat.card {y : zpowers x // orderOf y = d} = Nat.totient d) ∧
    (∀ d, d ∣ Nat.card G → Nat.card {x : G // orderOf x = d} = Nat.totient d) ∧
    (∃ x : G, orderOf x = Nat.card G) ∧ IsCyclic G := by
  classical
  have := Fintype.ofFinite G
  have hn : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G := by
    refine isCyclic_of_card_pow_eq_one_le fun m hm => ?_
    set d := Nat.gcd m (Nat.card G) with hd
    have e : (Finset.univ.filter fun a : G => a ^ m = 1)
        = Finset.univ.filter fun a : G => a ^ d = 1 := by
      refine Finset.filter_congr fun a _ => ?_
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, hd, Nat.dvd_gcd_iff]
      exact ⟨fun h => ⟨h, orderOf_dvd_natCard a⟩, And.left⟩
    rw [e, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (h d (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_le_left _ hm)
  have tot : ∀ d, d ∣ Nat.card G → Nat.card {x : G // orderOf x = d} = Nat.totient d := by
    intro d hd
    rw [Nat.card_eq_fintype_card] at hd ⊢
    rw [Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient hd
  refine ⟨?_, Nat.sum_totient _, ?_, tot, ?_, cyc⟩
  · rw [Finset.sum_congr rfl (fun d hd => tot d (Nat.dvd_of_mem_divisors hd)), Nat.sum_totient]
  · intro d hd x hx
    have hsub : (zpowers x : Set G) ⊆ {y : G | y ^ d = 1} := by
      intro y hy
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hy
      change (x ^ k) ^ d = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx,
        pow_orderOf_eq_one, one_zpow]
    have c1 : (zpowers x : Set G).ncard = d := by
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_zpowers x).trans hx
    refine ⟨(Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm, ?_⟩
    · rw [c1, ← Nat.card_coe_set_eq]; exact h d hd
    · have c2 : Fintype.card (zpowers x) = d := by
        rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_orderOf_eq_totient (dvd_of_eq c2.symm)
  · obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    exact ⟨x, hx⟩

/-! ### Subgroups of order p and of index p in an elementary abelian group -/

section E

open Arche.Lessons.PGroups.ElementaryAbelianClassification

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

local notation "C" => Multiplicative (ZMod p)

theorem pow_p (x : Power p n) : x ^ p = 1 := by
  funext i
  apply Multiplicative.toAdd.injective
  simp

def homEquiv : (Power p n →* C) ≃ (Fin n → ZMod p) where
  toFun f i := Multiplicative.toAdd (f (Pi.mulSingle i (Multiplicative.ofAdd 1)))
  invFun c :=
    { toFun := fun x => Multiplicative.ofAdd (∑ i, Multiplicative.toAdd (x i) * c i)
      map_one' := by simp
      map_mul' := fun x y => by
        simp [add_mul, Finset.sum_add_distrib] }
  left_inv f := by
    refine MonoidHom.ext fun x => ?_
    have hx : x = ∏ i : Fin n, (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p)) : Power p n)
        ^ (Multiplicative.toAdd (x i)).val := by
      conv_lhs => rw [← Finset.univ_prod_mulSingle x]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Pi.mulSingle_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
    change Multiplicative.ofAdd _ = f x
    conv_rhs => rw [hx]
    rw [map_prod, ← ofAdd_toAdd (∏ i, _), toAdd_prod]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  right_inv c := by
    funext i
    change (∑ j, Multiplicative.toAdd ((Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p))
      : Power p n) j) * c j) = c i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj]; simp
    · simp

theorem card_C : Nat.card C = p := by
  change Nat.card (ZMod p) = p
  simp

theorem card_homs_ker (H : Subgroup (Power p n)) (hH : H.index = p) :
    Nat.card {f : Power p n →* C // f.ker = H} = p - 1 := by
  have hp : p.Prime := Fact.out
  have hq : Nat.card (Power p n ⧸ H) = p := by rw [← Subgroup.index_eq_card]; exact hH
  let e : Power p n ⧸ H ≃* C := mulEquivOfPrimeCardEq hq (card_C p)
  have kere : ∀ α : MulAut C,
      ((α.toMonoidHom.comp e.toMonoidHom).comp (QuotientGroup.mk' H)).ker = H := by
    intro α
    ext x
    rw [MonoidHom.mem_ker]
    change α (e (QuotientGroup.mk' H x)) = 1 ↔ _
    rw [map_eq_one_iff α α.injective, map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff x
  let F : MulAut C → {f : Power p n →* C // f.ker = H} := fun α => ⟨_, kere α⟩
  have bij : Function.Bijective F := by
    constructor
    · intro α β h
      ext c
      obtain ⟨y, rfl⟩ := e.surjective c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    · rintro ⟨f, hf⟩
      let g : Power p n ⧸ H →* C := QuotientGroup.lift H f hf.ge
      have inj : Function.Injective g := by
        rw [injective_iff_map_eq_one]
        intro y hy
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
        have : x ∈ f.ker := hy
        rw [hf] at this
        exact (QuotientGroup.eq_one_iff x).2 this
      have : Finite (Power p n ⧸ H) := Nat.finite_of_card_ne_zero (by rw [hq]; exact hp.ne_zero)
      have : Finite C := inferInstanceAs (Finite (ZMod p))
      have bg : Function.Bijective g :=
        inj.bijective_of_nat_card_le (by rw [card_C, hq])
      refine ⟨e.symm.trans (MulEquiv.ofBijective g bg), Subtype.ext (MonoidHom.ext fun x => ?_)⟩
      change g (e.symm (e (QuotientGroup.mk' H x))) = f x
      rw [e.symm_apply_apply]
      rfl
  rw [← Nat.card_congr (Equiv.ofBijective F bij)]
  have : IsCyclic C := inferInstance
  rw [IsCyclic.card_mulAut, card_C, Nat.totient_prime hp]

/-- x.tech.count-two-ways.15.solution -/
theorem subgroups_order_p_and_index_p (hn : 1 ≤ n) :
    -- the number
    Nat.card {H : Subgroup (Power p n) // Nat.card H = p ^ (n - 1)}
      = Nat.card {H : Subgroup (Power p n) // Nat.card H = p} ∧
    (Nat.card {H : Subgroup (Power p n) // Nat.card H = p} : ℚ) = ((p : ℚ) ^ n - 1) / (p - 1) ∧
    Nat.card {H : Subgroup (Power p n) // Nat.card H = p} = ∑ i ∈ Finset.range n, p ^ i ∧
    -- subgroups of order p: the two counts
    (∀ x : Power p n, x ≠ 1 → ∀ L : Subgroup (Power p n), Nat.card L = p → x ∈ L →
      L = zpowers x) ∧
    (∀ x : Power p n, x ≠ 1 → Nat.card (zpowers x) = p) ∧
    p ^ n - 1 = Nat.card {H : Subgroup (Power p n) // Nat.card H = p} * (p - 1) ∧
    -- subgroups of index p: order and index, homomorphisms, the two counts
    (∀ H : Subgroup (Power p n), H.index = p ↔ Nat.card H = p ^ (n - 1)) ∧
    Nat.card (Power p n →* C) = p ^ n ∧
    (∀ f : Power p n →* C, f ≠ 1 → Function.Surjective f ∧ f.ker.index = p) ∧
    (∀ H : Subgroup (Power p n), H.index = p →
      Nat.card {f : Power p n →* C // f.ker = H} = p - 1) ∧
    p ^ n - 1 = Nat.card {H : Subgroup (Power p n) // Nat.card H = p ^ (n - 1)} * (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have total : Nat.card (Power p n) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    simp
  have iff (H : Subgroup (Power p n)) : H.index = p ↔ Nat.card H = p ^ (n - 1) := by
    have h := H.index_mul_card
    rw [total] at h
    have e : p ^ n = p * p ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [e] at h
    constructor
    · intro hi
      rw [hi] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro hc
      rw [hc] at h
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h
  have B := Arche.Lessons.Sol.L8.B23.index_p_count (p := p) n hn
  have eqv : Nat.card {H : Subgroup (Power p n) // H.index = p}
      = Nat.card {H : Subgroup (Power p n) // Nat.card H = p ^ (n - 1)} :=
    Nat.card_congr (Equiv.subtypeEquivRight iff)
  rw [eqv] at B
  obtain ⟨B1, B2⟩ := B
  set N := Nat.card {H : Subgroup (Power p n) // Nat.card H = p} with hN
  have q : (N : ℚ) = ((p : ℚ) ^ n - 1) / (p - 1) := by rw [← B2]; exact B1
  have pq : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp1
    linarith
  have geo : N = ∑ i ∈ Finset.range n, p ^ i := by
    have : (N : ℚ) = ∑ i ∈ Finset.range n, (p : ℚ) ^ i := by
      rw [q, geom_sum_eq (by intro h; exact pq (by rw [h]; ring))]
    exact_mod_cast this
  have prod : p ^ n - 1 = N * (p - 1) := by
    have : ((p ^ n - 1 : ℕ) : ℚ) = ((N * (p - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_sub hp1.le, q]
      push_cast
      rw [div_mul_cancel₀ _ pq]
    exact_mod_cast this
  have ord : ∀ x : Power p n, x ≠ 1 → Nat.card (zpowers x) = p := by
    intro x hx
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (pow_p p n x) hx
  refine ⟨B2, q, geo, ?_, ord, prod, iff, ?_, ?_, card_homs_ker p n, by rw [B2]; exact prod⟩
  · intro x hx L hL hxL
    have : Finite L := inferInstance
    exact (Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hxL) (by rw [ord x hx, hL])).symm
  · rw [Nat.card_congr (homEquiv p n), Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  · intro f hf
    have hr : f.range = ⊤ := by
      have : Fact (Nat.card C).Prime := ⟨by rw [card_C]; exact hp⟩
      rcases f.range.eq_bot_or_eq_top_of_prime_card with h | h
      · exact absurd (MonoidHom.range_eq_bot_iff.1 h) hf
      · exact h
    have surj := MonoidHom.range_eq_top.1 hr
    refine ⟨surj, ?_⟩
    rw [Subgroup.index_ker, hr, Subgroup.card_top, card_C]

/-- x.tech.count-two-ways.15.solution (the case n = 3, p = 2) -/
theorem seven_of_each :
    Nat.card {H : Subgroup (Power 2 3) // Nat.card H = 2} = 7 ∧
    Nat.card {H : Subgroup (Power 2 3) // Nat.card H = 2 ^ (3 - 1)} = 7 := by
  have h := subgroups_order_p_and_index_p 2 3 (by norm_num)
  have h7 : Nat.card {H : Subgroup (Power 2 3) // Nat.card H = 2} = 7 := by
    rw [h.2.2.1]; decide
  exact ⟨h7, h.1.trans h7⟩

end E

/-! ### Homomorphisms from dihedral groups to the signs -/

section Signs

variable (n : ℕ) [NeZero n]

theorem pow_val_add (x : ℤˣ) (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

theorem pow_val_sub (x : ℤˣ) (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a - b).val = x ^ a.val * x ^ b.val := by
  have h := pow_val_add n x hx (a - b) b
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, Int.units_mul_self, mul_one]

def signHom (x y : ℤˣ) (hx : x ^ n = 1) : DihedralGroup n →* ℤˣ :=
  MonoidHom.mk' (fun g => match g with
    | .r i => x ^ i.val
    | .sr i => y * x ^ i.val) (by
    rintro (a | a) (b | b)
    · exact pow_val_add n x hx a b
    · change y * x ^ (b - a).val = x ^ a.val * (y * x ^ b.val)
      rw [pow_val_sub n x hx]; ac_rfl
    · change y * x ^ (a + b).val = y * x ^ a.val * x ^ b.val
      rw [pow_val_add n x hx, mul_assoc]
    · change x ^ (b - a).val = y * x ^ a.val * (y * x ^ b.val)
      rw [pow_val_sub n x hx, mul_mul_mul_comm, Int.units_mul_self y, one_mul, mul_comm])

theorem r_val (a : ZMod n) : (r a : DihedralGroup n) = r 1 ^ a.val := by
  rw [r_one_pow, ZMod.natCast_zmod_val]

theorem sr_val (a : ZMod n) : (sr a : DihedralGroup n) = sr 0 * r 1 ^ a.val := by
  rw [← r_val, sr_mul_r, zero_add]

def signEquiv (hn : 1 < n) :
    (DihedralGroup n →* ℤˣ) ≃ {q : ℤˣ × ℤˣ // q.1 ^ n = 1} where
  toFun f := ⟨(f (r 1), f (sr 0)), by
    change f (r 1) ^ n = 1
    rw [← map_pow, r_one_pow_n, map_one]⟩
  invFun q := signHom n q.1.1 q.1.2 q.2
  left_inv f := by
    ext g : 1
    cases g with
    | r a =>
      change f (r 1) ^ a.val = f (r a)
      rw [← map_pow, ← r_val]
    | sr a =>
      change f (sr 0) * f (r 1) ^ a.val = f (sr a)
      rw [← map_pow, ← map_mul, ← sr_val]
  right_inv q := by
    obtain ⟨⟨x, y⟩, hx⟩ := q
    have : Fact (1 < n) := ⟨hn⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change x ^ (1 : ZMod n).val = x
      rw [ZMod.val_one, pow_one]
    · change y * x ^ (0 : ZMod n).val = y
      rw [ZMod.val_zero, pow_zero, mul_one]

end Signs

/-- x.tech.define-on-generators-and-check-relations.01.solution -/
theorem signs_of_dihedral :
    Nat.card (DihedralGroup 5 →* ℤˣ) = 2 ∧ Nat.card (DihedralGroup 6 →* ℤˣ) = 4 ∧
    (∀ n : ℕ, 1 < n → ∀ x y : ℤˣ,
      (∃ f : DihedralGroup n →* ℤˣ, f (r 1) = x ∧ f (sr 0) = y) ↔
        x ^ n = 1 ∧ y ^ 2 = 1 ∧ y * x * y * x = 1) ∧
    (∀ n : ℕ, 1 < n → ∀ f g : DihedralGroup n →* ℤˣ,
      f (r 1) = g (r 1) → f (sr 0) = g (sr 0) → f = g) := by
  have key : ∀ n : ℕ, 1 < n → Nat.card (DihedralGroup n →* ℤˣ)
      = Nat.card {q : ℤˣ × ℤˣ // q.1 ^ n = 1} := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    exact Nat.card_congr (signEquiv n hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key 5 (by norm_num), Nat.card_eq_fintype_card]; decide
  · rw [key 6 (by norm_num), Nat.card_eq_fintype_card]; decide
  · intro n hn x y
    have : NeZero n := ⟨by omega⟩
    constructor
    · rintro ⟨f, rfl, rfl⟩
      refine ⟨((signEquiv n hn) f).2, Int.units_sq _, ?_⟩
      rw [← map_mul, ← map_mul, ← map_mul]
      have : (sr 0 : DihedralGroup n) * r 1 * sr 0 * r 1 = 1 := by
        rw [sr_mul_r, sr_mul_sr, r_mul_r, one_def, r.injEq]; ring
      rw [this, map_one]
    · rintro ⟨hx, -, -⟩
      have h := (signEquiv n hn).apply_symm_apply ⟨(x, y), hx⟩
      have h' := congrArg Subtype.val h
      exact ⟨_, congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · intro n hn f g h1 h2
    have : NeZero n := ⟨by omega⟩
    exact (signEquiv n hn).injective (Subtype.ext (Prod.ext h1 h2))

/-! ### Normal subgroups of index n factorial in the free group -/

/-- x.tech.define-on-generators-and-check-relations.02.solution -/
theorem free_normal_index_factorial (n : ℕ) (hn : 2 ≤ n) :
    ∃ φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin n),
      φ (FreeGroup.of 0) = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      φ (FreeGroup.of 1) = finRotate n ∧
      Function.Surjective φ ∧ φ.ker.Normal ∧
      Nonempty (FreeGroup (Fin 2) ⧸ φ.ker ≃* Equiv.Perm (Fin n)) ∧
      φ.ker.index = n.factorial := by
  set s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hs
  set g : Fin 2 → Equiv.Perm (Fin n) := ![s, finRotate n] with hg
  have rot : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact finRotate_of_lt (k := 0) (by omega)
  have gen : closure ({finRotate n, s} : Set (Equiv.Perm (Fin n))) = ⊤ := by
    have h1 := isCycle_finRotate_of_le hn
    have h2 : (finRotate n).supportFinset = Finset.univ := supportFinset_finRotate_of_le hn
    have := Equiv.Perm.closure_cycle_adjacent_swap h1 h2 ⟨0, by omega⟩
    rwa [rot] at this
  have surj : Function.Surjective (FreeGroup.lift g) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← gen, closure_le]
    rintro x (rfl | rfl)
    · exact ⟨FreeGroup.of 1, by simp [hg]⟩
    · exact ⟨FreeGroup.of 0, by simp [hg]⟩
  refine ⟨FreeGroup.lift g, by simp [hg], by simp [hg], surj, inferInstance,
    ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩, ?_⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ### Homomorphisms from C_4 to the automorphisms of Z/13 -/

def mu (u : (ZMod 13)ˣ) : MulAut (Multiplicative (ZMod 13)) :=
  AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod 13) u)

theorem mu_apply (u : (ZMod 13)ˣ) (x : ZMod 13) :
    mu u (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((u : ZMod 13) * x) := rfl

theorem mu_pow (u : (ZMod 13)ˣ) (k : ℕ) (x : ZMod 13) :
    (mu u ^ k) (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((u : ZMod 13) ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, mu_apply, pow_succ', mul_assoc]

theorem mu_pow_four (u : (ZMod 13)ˣ) : mu u ^ 4 = 1 ↔ (u : ZMod 13) ^ 4 = 1 := by
  constructor
  · intro h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    rw [mu_pow, mul_one] at this
    exact Multiplicative.ofAdd.injective this
  · intro h
    refine MulEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [mu_pow, h, one_mul]
    rfl

abbrev b : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1

/-- The homomorphisms asked for: they send b to multiplication by t. -/
def Sends (t : ℕ) (φ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 13))) : Prop :=
  ∀ x : ZMod 13, φ b (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((t : ZMod 13) * x)

theorem b_pow (c : Multiplicative (ZMod 4)) : b ^ (Multiplicative.toAdd c).val = c := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem exists_iff (t : ℕ) (u : (ZMod 13)ˣ) (hu : (u : ZMod 13) = t) :
    (∃ φ, Sends t φ) ↔ (t : ZMod 13) ^ 4 = 1 := by
  constructor
  · rintro ⟨φ, h⟩
    have e : φ b = mu u := by
      refine MulEquiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
      rw [h, mu_apply, hu]
    rw [← hu, ← mu_pow_four, ← e, ← map_pow]
    have : b ^ 4 = 1 := by decide
    rw [this, map_one]
  · intro h
    have h4 : mu u ^ 4 = 1 := (mu_pow_four u).2 (by rw [hu]; exact h)
    have add : ∀ a c : ZMod 4, mu u ^ (a + c).val = mu u ^ a.val * mu u ^ c.val := by
      intro a c
      rw [ZMod.val_add, ← pow_eq_pow_mod _ h4, pow_add]
    refine ⟨MonoidHom.mk' (fun c => mu u ^ (Multiplicative.toAdd c).val)
      (fun c d => add _ _), fun x => ?_⟩
    change (mu u ^ (1 : ZMod 4).val) (Multiplicative.ofAdd x) = _
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one, mu_apply, hu]

theorem noncomm_iff (t : ℕ) (φ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 13)))
    (h : Sends t φ) :
    (∀ p q : Multiplicative (ZMod 13) ⋊[φ] Multiplicative (ZMod 4), p * q = q * p)
      ↔ (t : ZMod 13) = 1 := by
  constructor
  · intro c
    have := congrArg SemidirectProduct.left
      (c (SemidirectProduct.inr b) (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at this
    simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one, mul_one] at this
    rw [h, mul_one] at this
    exact Multiplicative.ofAdd.injective this
  · intro ht
    have triv : φ = 1 := by
      have hb : φ b = 1 := by
        refine MulEquiv.ext fun x => ?_
        obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
        rw [h, ht, one_mul]; rfl
      refine MonoidHom.ext fun c => ?_
      rw [← b_pow c, map_pow, hb, one_pow, MonoidHom.one_apply]
    subst triv
    intro p q
    ext1
    · simp [SemidirectProduct.mul_left, mul_comm]
    · simp [SemidirectProduct.mul_right, mul_comm]

theorem fourth_roots : ∀ t ∈ (Finset.Icc 1 12 : Finset ℕ),
    ((t : ZMod 13) ^ 4 = 1 ↔ t ∈ ({1, 5, 8, 12} : Finset ℕ)) := by decide

theorem cast_one : ∀ t ∈ ({1, 5, 8, 12} : Finset ℕ), ((t : ZMod 13) = 1 ↔ t = 1) := by decide

/-- x.tech.define-on-generators-and-check-relations.03.solution -/
theorem homs_c4_aut_z13 :
    (∀ t ∈ Finset.Icc 1 12, (∃ φ, Sends t φ) ↔ t ∈ ({1, 5, 8, 12} : Finset ℕ)) ∧
    (∀ t ∈ ({1, 5, 8, 12} : Finset ℕ), ∀ φ, Sends t φ →
      ((∀ p q : Multiplicative (ZMod 13) ⋊[φ] Multiplicative (ZMod 4), p * q = q * p)
        ↔ t = 1)) ∧
    {t : ℕ | t ∈ Finset.Icc 1 12 ∧ ∃ φ, Sends t φ ∧
      ¬ ∀ p q : Multiplicative (ZMod 13) ⋊[φ] Multiplicative (ZMod 4), p * q = q * p}
        = {5, 8, 12} ∧
    ({5, 8, 12} : Set ℕ).ncard = 3 ∧
    -- the fourth powers modulo 13
    ((1 : ZMod 13) ^ 4 = 1 ∧ (2 : ZMod 13) ^ 4 = 3 ∧ (3 : ZMod 13) ^ 4 = 3 ∧
      (4 : ZMod 13) ^ 4 = 9 ∧ (5 : ZMod 13) ^ 4 = 1 ∧ (6 : ZMod 13) ^ 4 = 9 ∧
      ∀ t : ZMod 13, (-t) ^ 4 = t ^ 4) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have ex : ∀ t ∈ Finset.Icc 1 12, (∃ φ, Sends t φ) ↔ t ∈ ({1, 5, 8, 12} : Finset ℕ) := by
    intro t ht
    have h0 : (t : ZMod 13) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      rw [Finset.mem_Icc] at ht
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [exists_iff t (Units.mk0 _ h0) rfl]
    exact fourth_roots t ht
  have mem : ∀ t ∈ ({1, 5, 8, 12} : Finset ℕ), t ∈ Finset.Icc 1 12 := by decide
  have nc : ∀ t ∈ ({1, 5, 8, 12} : Finset ℕ), ∀ φ, Sends t φ →
      ((∀ p q : Multiplicative (ZMod 13) ⋊[φ] Multiplicative (ZMod 4), p * q = q * p)
        ↔ t = 1) := by
    intro t ht φ h
    rw [noncomm_iff t φ h, cast_one t ht]
  refine ⟨ex, nc, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    fun t => by ring⟩
  · ext t
    constructor
    · rintro ⟨ht, φ, h, hn⟩
      have m := (ex t ht).1 ⟨φ, h⟩
      rw [nc t m φ h] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro ht
      have m : t ∈ ({1, 5, 8, 12} : Finset ℕ) ∧ t ≠ 1 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl <;> decide
      obtain ⟨φ, h⟩ := (ex t (mem t m.1)).2 m.1
      exact ⟨mem t m.1, φ, h, fun c => m.2 ((nc t m.1 φ h).1 c)⟩
  · rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by norm_num)]

/-! ### No homomorphism from S_4 onto C_4 -/

abbrev S4 := Equiv.Perm (Fin 4)

def signC4 : S4 →* Multiplicative (ZMod 4) :=
  MonoidHom.mk' (fun g => if Equiv.Perm.sign g = 1 then 1 else Multiplicative.ofAdd 2) (by
    intro g h
    have two : (Multiplicative.ofAdd (2 : ZMod 4)) * Multiplicative.ofAdd 2 = 1 := by decide
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with hh | hh <;>
    simp [map_mul, hg, hh, two])

/-- x.tech.define-on-generators-and-check-relations.04.solution -/
theorem no_surjection_s4_c4 :
    (¬ ∃ f : S4 →* Multiplicative (ZMod 4), Function.Surjective f) ∧
    (∀ f : S4 →* Multiplicative (ZMod 4), f = 1 ∨ f = signC4) ∧
    (signC4 ≠ 1) ∧ orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 ∧
    (∀ g : S4, signC4 g = if Equiv.Perm.sign g = 1 then 1 else Multiplicative.ofAdd 2) ∧
    Nat.card (S4 →* Multiplicative (ZMod 4)) = 2 := by
  have all : ∀ f : S4 →* Multiplicative (ZMod 4), f = 1 ∨ f = signC4 := by
    intro f
    set c := f (Equiv.swap 0 1) with hc
    have sw : ∀ x y : Fin 4, x ≠ y → f (Equiv.swap x y) = c := by
      intro x y h
      obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap (α := Fin 4)
        (w := 0) (x := 1) (y := x) (z := y) (by decide) h)
      rw [← hg, map_mul, map_mul, map_inv, mul_comm (f g), mul_inv_cancel_right]
    have c2 : c * c = 1 := by
      rw [hc, ← map_mul, Equiv.swap_mul_self, map_one]
    have val : c = 1 ∨ c = Multiplicative.ofAdd 2 := by
      have : ∀ d : Multiplicative (ZMod 4), d * d = 1 → d = 1 ∨ d = Multiplicative.ofAdd 2 := by
        decide
      exact this c c2
    rcases val with h | h
    · left
      ext1 g
      induction g using Equiv.Perm.swap_induction_on with
      | one => simp
      | swap_mul g x y hxy ih => rw [map_mul, sw x y hxy, ih, h]; simp
    · right
      ext1 g
      induction g using Equiv.Perm.swap_induction_on with
      | one => simp
      | swap_mul g x y hxy ih =>
        have : signC4 (Equiv.swap x y) = Multiplicative.ofAdd 2 := by
          change (if Equiv.Perm.sign (Equiv.swap x y) = 1 then _ else _) = _
          rw [Equiv.Perm.sign_swap hxy, ite_eq_right (by decide)]
        rw [map_mul, map_mul, sw x y hxy, ih, h, this]
  have ne : signC4 ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h (Equiv.swap 0 1)
    revert this
    change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = 1 then
      (1 : Multiplicative (ZMod 4)) else Multiplicative.ofAdd 2) = 1 → False
    rw [Equiv.Perm.sign_swap (by decide), ite_eq_right (by decide)]
    decide
  refine ⟨?_, all, ne, ?_, fun g => rfl, ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd 1)
    rcases all f with rfl | rfl
    · exact absurd hg (by rw [MonoidHom.one_apply]; decide)
    · change (if Equiv.Perm.sign g = 1 then _ else _) = _ at hg
      split at hg <;> exact absurd hg (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)
  · rw [Nat.card_eq_two_iff]
    refine ⟨1, signC4, ne.symm, ?_⟩
    ext f
    simpa using all f

/-! ### The flawed step for A_4 -/

abbrev A4 := alternatingGroup (Fin 4)

def a4a : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

/-- the 3-cycle (1 2 3), written on 0, 1, 2 -/
def a4b : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

theorem a4_card : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem a4_gen : closure ({a4a, a4b} : Set A4) = ⊤ := by
  have h : ∀ g : A4, ∃ i j : Fin 3, ∃ k : Fin 2,
      g = a4b ^ i.val * a4a ^ k.val * a4b ^ j.val ∨
      g = a4b ^ i.val * (a4a * a4b * a4a) * a4b ^ j.val := by decide
  have ha : a4a ∈ closure ({a4a, a4b} : Set A4) := subset_closure (Or.inl rfl)
  have hb : a4b ∈ closure ({a4a, a4b} : Set A4) := subset_closure (Or.inr rfl)
  rw [eq_top_iff]
  intro g _
  obtain ⟨i, j, k, rfl | rfl⟩ := h g
  · exact mul_mem (mul_mem (pow_mem hb _) (pow_mem ha _)) (pow_mem hb _)
  · exact mul_mem (mul_mem (pow_mem hb _) (mul_mem (mul_mem ha hb) ha)) (pow_mem hb _)

def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 3, (FreeGroup.of 0 * FreeGroup.of 1) ^ 3}

theorem a4_presentation :
    ∃ e : PresentedGroup rels ≃* A4,
      e (PresentedGroup.of 0) = a4a ∧ e (PresentedGroup.of 1) = a4b := by
  set x : PresentedGroup rels := PresentedGroup.of 0 with hx
  set y : PresentedGroup rels := PresentedGroup.of 1 with hy
  have r1 : x ^ 2 = 1 := PresentedGroup.one_of_mem (rels := rels) (Or.inl rfl)
  have r2 : y ^ 3 = 1 := PresentedGroup.one_of_mem (rels := rels) (Or.inr (Or.inl rfl))
  have r3 : (x * y) ^ 3 = 1 := PresentedGroup.one_of_mem (rels := rels) (Or.inr (Or.inr rfl))
  have hrel : ∀ w ∈ rels, FreeGroup.lift ![a4a, a4b] w = 1 := by
    rintro w (rfl | rfl | rfl)
    all_goals
      simp only [map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      decide
  let f : PresentedGroup rels →* A4 := PresentedGroup.toGroup hrel
  have fx : f x = a4a := PresentedGroup.toGroup.of hrel
  have fy : f y = a4b := PresentedGroup.toGroup.of hrel
  have fsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← a4_gen, closure_le]
    rintro g (rfl | rfl)
    · exact ⟨x, fx⟩
    · exact ⟨y, fy⟩
  have xx : x * x = 1 := by rw [← pow_two]; exact r1
  have yyy : y * y * y = 1 := by rw [← r2, pow_succ, pow_two]
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_right xx
  have yi : y⁻¹ = y * y := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact yyy)
  have xyx : x * y * x = y * y * x * (y * y) := by
    have h : (x * y * x) * (y * x * y) = 1 := by rw [← r3]; simp only [pow_succ, pow_zero]; group
    rw [eq_inv_of_mul_eq_one_left h]
    simp only [mul_inv_rev, xi, yi]
    simp only [mul_assoc]
  have yyx : y * y * x = x * y * x * y := by
    have h : (y * y * x) = y * y * x := rfl
    have h' : (x * y * x * y) * (x * y) = 1 := by rw [← r3]; simp only [pow_succ, pow_zero]; group
    rw [eq_inv_of_mul_eq_one_left h']
    simp only [mul_inv_rev, xi, yi]
  have xyyx : x * (y * y * x) = y * x * y := by
    rw [yyx]
    simp only [← mul_assoc]
    rw [xx, one_mul]
  let rep : Fin 4 → PresentedGroup rels := ![1, x, y * x, y * y * x]
  let S : Set (PresentedGroup rels) := Set.range fun q : Fin 4 × Fin 3 => rep q.1 * y ^ q.2.val
  have inS : ∀ (i : Fin 4) (m : ℕ), rep i * y ^ m ∈ S := by
    intro i m
    refine ⟨(i, ⟨m % 3, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    change rep i * y ^ (m % 3) = rep i * y ^ m
    rw [← pow_eq_pow_mod _ r2]
  have r0 : rep 0 = 1 := rfl
  have r1' : rep 1 = x := rfl
  have r2' : rep 2 = y * x := rfl
  have r3' : rep 3 = y * y * x := rfl
  have stepy : ∀ (i : Fin 4) (m : ℕ), y * (rep i * y ^ m) ∈ S := by
    intro i m
    fin_cases i
    · change y * (rep 0 * y ^ m) ∈ S
      rw [r0, one_mul, ← pow_succ', ← one_mul (y ^ _), ← r0]; exact inS _ _
    · change y * (rep 1 * y ^ m) ∈ S
      rw [r1', ← mul_assoc, ← r2']; exact inS _ _
    · change y * (rep 2 * y ^ m) ∈ S
      rw [r2', ← mul_assoc, ← mul_assoc, ← r3']; exact inS _ _
    · change y * (rep 3 * y ^ m) ∈ S
      have : y * (y * y * x) = x := by
        simp only [← mul_assoc]; rw [yyy, one_mul]
      rw [r3', ← mul_assoc, this, ← r1']; exact inS _ _
  have stepx : ∀ (i : Fin 4) (m : ℕ), x * (rep i * y ^ m) ∈ S := by
    intro i m
    fin_cases i
    · change x * (rep 0 * y ^ m) ∈ S
      rw [r0, one_mul, ← r1']; exact inS _ _
    · change x * (rep 1 * y ^ m) ∈ S
      rw [r1', ← mul_assoc, xx, ← r0]; exact inS _ _
    · change x * (rep 2 * y ^ m) ∈ S
      have : x * (y * x) * y ^ m = rep 3 * y ^ (2 + m) := by
        rw [r3', ← mul_assoc x, xyx, pow_add, pow_two, mul_assoc]
      rw [r2', ← mul_assoc, this]; exact inS _ _
    · change x * (rep 3 * y ^ m) ∈ S
      have : x * (y * y * x) * y ^ m = rep 2 * y ^ (1 + m) := by
        rw [r2', xyyx, pow_add, pow_one, mul_assoc]
      rw [r3', ← mul_assoc, this]; exact inS _ _
  have gens : closure ({x, y} : Set (PresentedGroup rels)) = ⊤ := by
    have e : Set.range (PresentedGroup.of : Fin 2 → PresentedGroup rels) = {x, y} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    rw [← e]
    exact PresentedGroup.closure_range_of rels
  have full : ∀ g : PresentedGroup rels, g ∈ S := by
    intro g
    have hg : g ∈ closure ({x, y} : Set (PresentedGroup rels)) := gens ▸ Subgroup.mem_top g
    have one : (1 : PresentedGroup rels) ∈ S := by
      have := inS 0 0
      rwa [r0, pow_zero, mul_one] at this
    have left : ∀ s ∈ ({x, y} : Set (PresentedGroup rels)), ∀ z ∈ S, s * z ∈ S := by
      rintro s hs z ⟨⟨i, m⟩, rfl⟩
      rcases hs with h | h
      · rw [h]; exact stepx _ _
      · rw [Set.mem_singleton_iff.1 h]; exact stepy _ _
    induction hg using closure_induction_left with
    | one => exact one
    | mul_left s hs z _ ih => exact left s hs z ih
    | inv_mul_cancel s hs z _ ih =>
      rcases hs with h | h
      · rw [h, xi]; exact left x (Or.inl rfl) z ih
      · rw [Set.mem_singleton_iff.1 h, yi, mul_assoc]
        exact left y (Or.inr rfl) _ (left y (Or.inr rfl) z ih)
  have univ : S = Set.univ := Set.eq_univ_of_forall full
  have fin : Finite (PresentedGroup rels) :=
    Set.finite_univ_iff.1 (univ ▸ Set.finite_range _)
  have le : Nat.card (PresentedGroup rels) ≤ Nat.card A4 := by
    have h1 : Nat.card S ≤ Nat.card (Fin 4 × Fin 3) := Finite.card_range_le _
    rw [univ, Nat.card_univ] at h1
    rw [a4_card]
    exact h1.trans (by simp)
  have bij : Function.Bijective f := fsurj.bijective_of_nat_card_le le
  exact ⟨MulEquiv.ofBijective f bij, fx, fy⟩

/-- x.tech.define-on-generators-and-check-relations.05.solution -/
theorem a4_flawed_step :
    -- step 1
    closure ({a4a, a4b} : Set A4) = ⊤ ∧
    -- step 2
    (a4a ^ 2 = 1 ∧ a4b ^ 3 = 1) ∧
    -- step 3
    ((-1 : ℤˣ) ^ 2 = 1 ∧ (1 : ℤˣ) ^ 3 = 1) ∧
    -- step 4 is false
    (¬ ∃ φ : A4 →* ℤˣ, φ a4a = -1 ∧ φ a4b = 1) ∧
    -- step 5 would follow
    (∀ (G : Type*) [Group G] (φ : G →* ℤˣ) (g : G), φ g = -1 → Function.Surjective φ) ∧
    -- the further relation
    ((a4a * a4b : A4).1 1 = 3 ∧ (a4a * a4b : A4).1 3 = 2 ∧ (a4a * a4b : A4).1 2 = 1 ∧
      (a4a * a4b : A4).1 0 = 0) ∧
    (a4a * a4b) ^ 3 = 1 ∧ ((-1 : ℤˣ) * 1) ^ 3 = -1 ∧ (-1 : ℤˣ) ≠ 1 ∧
    -- the presentation and the pairs that give homomorphisms
    (∃ e : PresentedGroup rels ≃* A4,
      e (PresentedGroup.of 0) = a4a ∧ e (PresentedGroup.of 1) = a4b) ∧
    (∀ x y : ℤˣ, (∃ φ : A4 →* ℤˣ, φ a4a = x ∧ φ a4b = y) ↔
      x ^ 2 = 1 ∧ y ^ 3 = 1 ∧ (x * y) ^ 3 = 1) ∧
    (∀ φ : A4 →* ℤˣ, φ = 1) := by
  have triv : ∀ φ : A4 →* ℤˣ, φ a4a = 1 ∧ φ a4b = 1 := by
    intro φ
    have h2 : φ a4a ^ 2 = 1 := Int.units_sq _
    have h3 : φ a4b ^ 3 = 1 := by
      rw [← map_pow, show a4b ^ 3 = 1 by decide, map_one]
    have h6 : (φ a4a * φ a4b) ^ 3 = 1 := by
      rw [← map_mul, ← map_pow, show (a4a * a4b) ^ 3 = 1 by decide, map_one]
    have hb : φ a4b = 1 := by
      rw [pow_succ, Int.units_sq, one_mul] at h3; exact h3
    rw [hb, mul_one, pow_succ, h2, one_mul] at h6
    exact ⟨h6, hb⟩
  have one : ∀ φ : A4 →* ℤˣ, φ = 1 := by
    intro φ
    refine MonoidHom.eq_of_eqOn_dense a4_gen ?_
    rintro g (rfl | rfl)
    · exact (triv φ).1
    · exact (triv φ).2
  have m1 : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨a4_gen, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_,
    by decide, by decide, by decide, m1, a4_presentation, ?_, one⟩
  · rintro ⟨φ, h, -⟩
    exact m1 (h.symm.trans (triv φ).1)
  · intro G _ φ g h u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨g, h⟩
  · intro x y
    constructor
    · rintro ⟨φ, rfl, rfl⟩
      rw [(triv φ).1, (triv φ).2]
      simp
    · rintro ⟨h2, h3, h6⟩
      have hy : y = 1 := by
        rw [pow_succ, Int.units_sq, one_mul] at h3; exact h3
      have hx : x = 1 := by
        rw [hy, mul_one, pow_succ, h2, one_mul] at h6; exact h6
      exact ⟨1, by simp [hx], by simp [hy]⟩

end Arche.Lessons.Sol.L8.B65
