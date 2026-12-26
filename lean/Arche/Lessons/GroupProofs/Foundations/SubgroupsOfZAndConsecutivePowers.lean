import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Subgroups of the integers, and three consecutive exponents

Two arguments that every subgroup of `ℤ` consists of the multiples of one integer: division by the
least positive member, and the least greatest common divisor of a list of members. A third section
proves that the law `(ab)^k = a^k b^k` at three consecutive exponents makes `a` and `b` commute.
-/

namespace Arche.Lessons.GroupProofs.Foundations.SubgroupsOfZAndConsecutivePowers

/-- The set `nℤ` of the multiples of `n`. -/
def nZ (n : ℤ) : Set ℤ := {x | ∃ k : ℤ, x = n * k}

/-- `nℤ` is a subgroup, by the one-step test on differences. -/
theorem exists_subgroup_nZ (n : ℤ) : ∃ A : AddSubgroup ℤ, (A : Set ℤ) = nZ n :=
  ⟨AddSubgroup.ofSub (nZ n) ⟨0, 0, by ring⟩ (by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨k - l, by ring⟩), rfl⟩

theorem nZ_subset_neg (n : ℤ) : nZ n ⊆ nZ (-n) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨-k, by ring⟩

theorem nZ_neg (n : ℤ) : nZ n = nZ (-n) :=
  Set.Subset.antisymm (nZ_subset_neg n) (by simpa using nZ_subset_neg (-n))

/-- For `n ≥ 1` the least positive element of `nℤ` is `n`. -/
theorem isLeast_nZ {n : ℤ} (hn : 0 < n) : IsLeast {x | x ∈ nZ n ∧ 0 < x} n := by
  refine ⟨⟨⟨1, by ring⟩, hn⟩, ?_⟩
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  have : 0 < k := pos_of_mul_pos_right hk hn.le
  nlinarith

theorem nZ_zero : nZ 0 = {0} := by
  ext x
  simp [nZ]

/-- What `n` is, read off from `nℤ`. -/
theorem generator_of_eq {H : AddSubgroup ℤ} {n : ℤ} (hn : 0 ≤ n) (h : (H : Set ℤ) = nZ n) :
    (H = ⊥ → n = 0) ∧ (H ≠ ⊥ → IsLeast {x | x ∈ H ∧ 0 < x} n) := by
  have mem : ∀ x, x ∈ H ↔ x ∈ nZ n := fun x => by rw [← h]; rfl
  constructor
  · rintro rfl
    simpa using (mem n).mpr ⟨1, by ring⟩
  · intro hH
    have pos : 0 < n := by
      refine lt_of_le_of_ne hn fun h0 => hH ?_
      rw [← h0, nZ_zero] at h
      exact SetLike.coe_injective (by simpa using h)
    simpa only [mem] using isLeast_nZ pos

/-- Uniqueness of the non-negative `n`. -/
theorem generator_unique {H : AddSubgroup ℤ} {n n' : ℤ} (hn : 0 ≤ n) (h : (H : Set ℤ) = nZ n)
    (hn' : 0 ≤ n') (h' : (H : Set ℤ) = nZ n') : n = n' := by
  by_cases hH : H = ⊥
  · rw [(generator_of_eq hn h).1 hH, (generator_of_eq hn' h').1 hH]
  · exact ((generator_of_eq hn h).2 hH).unique ((generator_of_eq hn' h').2 hH)

/-- Multiples of a member are members: induction for `k ≥ 0`, negatives for `k < 0`. -/
theorem mul_mem_of_mem {H : AddSubgroup ℤ} {n : ℤ} (hn : n ∈ H) (k : ℤ) : n * k ∈ H := by
  have nonneg : ∀ k : ℕ, n * (k : ℤ) ∈ H := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := H.add_mem ih hn
      rwa [show n * ((k + 1 : ℕ) : ℤ) = n * k + n by push_cast; ring]
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact nonneg m
  · have := H.neg_mem (nonneg m)
    rwa [show n * -(m : ℤ) = -(n * m) by ring]

/-- A subgroup other than `{0}` has a nonzero member. -/
theorem exists_ne_zero {H : AddSubgroup ℤ} (hH : H ≠ ⊥) : ∃ m : ℤ, m ∈ H ∧ m ≠ 0 := by
  by_contra h
  push Not at h
  exact hH ((AddSubgroup.eq_bot_iff_forall H).mpr h)

/-- Existence, by division with remainder by the least positive member. -/
theorem exists_generator_by_division (H : AddSubgroup ℤ) :
    ∃ n : ℤ, 0 ≤ n ∧ (H : Set ℤ) = nZ n := by
  by_cases hH : H = ⊥
  · exact ⟨0, le_rfl, by rw [hH, nZ_zero]; simp⟩
  obtain ⟨m, hm, m0⟩ := exists_ne_zero hH
  have ex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ H := by
    refine ⟨m.natAbs, Int.natAbs_pos.mpr m0, ?_⟩
    rcases Int.natAbs_eq m with h | h
    · rw [← h]; exact hm
    · have := H.neg_mem hm
      rwa [show ((m.natAbs : ℕ) : ℤ) = -m by omega]
  classical
  obtain ⟨npos, nmem⟩ := Nat.find_spec ex
  have least : ∀ r : ℕ, 0 < r → (r : ℤ) ∈ H → Nat.find ex ≤ r :=
    fun r h h' => Nat.find_min' ex ⟨h, h'⟩
  generalize Nat.find ex = n at npos nmem least
  refine ⟨n, by omega, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · have hnz : (n : ℤ) ≠ 0 := by omega
    have r0 := Int.emod_nonneg x hnz
    have r1 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n)
    have dm := Int.mul_ediv_add_emod x n
    have rmem : x % n ∈ H := by
      have := H.sub_mem hx (mul_mem_of_mem nmem (x / n))
      rwa [show x - n * (x / n) = x % n by linarith] at this
    have : x % n = 0 := by
      by_contra hr
      have := least (x % n).toNat (by omega) (by rwa [Int.toNat_of_nonneg r0])
      omega
    exact ⟨x / n, by linarith⟩
  · rintro _ ⟨k, rfl⟩
    exact mul_mem_of_mem nmem k

/-- Atom `grp.foundations.subgroups-of-z.proof-least-positive-element`.
The one-step test gives part 1. In part 2 the remainder of a member on division by the least positive
member is a member, hence zero; uniqueness reads `n` off as the least positive element of `nℤ`. The last
clause is the remark that the rationals have a subgroup which is not the set of multiples of one number. -/
theorem subgroups_by_least_positive :
    (∀ n : ℤ, (∃ A : AddSubgroup ℤ, (A : Set ℤ) = nZ n) ∧ nZ n = nZ (-n)) ∧
    (∀ H : AddSubgroup ℤ, ∃! n : ℤ, 0 ≤ n ∧ (H : Set ℤ) = nZ n) ∧
    (∀ (H : AddSubgroup ℤ) (n : ℤ), 0 ≤ n → (H : Set ℤ) = nZ n →
      (H = ⊥ → n = 0) ∧ (H ≠ ⊥ → IsLeast {x | x ∈ H ∧ 0 < x} n)) ∧
    ∃ H : AddSubgroup ℚ, ∀ q : ℚ, (H : Set ℚ) ≠ {x | ∃ k : ℤ, x = q * k} := by
  refine ⟨fun n => ⟨exists_subgroup_nZ n, nZ_neg n⟩, fun H => ?_, fun H n => generator_of_eq,
    ⊤, fun q hq => ?_⟩
  · obtain ⟨n, hn, h⟩ := exists_generator_by_division H
    exact ⟨n, ⟨hn, h⟩, fun n' h' => generator_unique h'.1 h'.2 hn h⟩
  · have all : ∀ x : ℚ, ∃ k : ℤ, x = q * k := fun x =>
      (Set.ext_iff.mp hq x).mp (AddSubgroup.mem_top x)
    obtain ⟨k, hk⟩ := all 1
    have q0 : q ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨l, hl⟩ := all (q / 2)
    have : (2 : ℚ) * l = 1 := by
      apply mul_left_cancel₀ q0
      linear_combination -2 * hl
    have : (2 : ℤ) * l = 1 := by exact_mod_cast this
    omega

/-! ### The greatest common divisor of a list of members -/

/-- The greatest common divisor of a finite list of integers. -/
def listGcd : List ℤ → ℕ
  | [] => 0
  | m :: l => Int.gcd m (listGcd l)

theorem listGcd_dvd {l : List ℤ} : ∀ m ∈ l, (listGcd l : ℤ) ∣ m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (ih m hm)

theorem dvd_listGcd {l : List ℤ} {c : ℤ} (h : ∀ m ∈ l, c ∣ m) : c ∣ listGcd l := by
  induction l with
  | nil => simp [listGcd]
  | cons a l ih =>
    exact Int.dvd_coe_gcd (h a (by simp)) (ih fun m hm => h m (by simp [hm]))

theorem listGcd_pos {l : List ℤ} (hl : l ≠ []) (h0 : ∀ m ∈ l, m ≠ 0) : 0 < listGcd l := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil l hl
  refine Nat.pos_of_ne_zero fun h => h0 m hm ?_
  have := listGcd_dvd m hm
  rwa [h, Nat.cast_zero, zero_dvd_iff] at this

/-- Bézout's identity for a list, from the identity for two integers. -/
theorem bezout (l : List ℤ) : ∃ c : List ℤ, c.length = l.length ∧
    (listGcd l : ℤ) = (List.zipWith (· * ·) l c).sum := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons m l ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨Int.gcdA m (listGcd l) :: c.map (· * Int.gcdB m (listGcd l)), by simp [hc], ?_⟩
    have scale : ∀ (l c : List ℤ) (t : ℤ),
        (List.zipWith (· * ·) l (c.map (· * t))).sum = (List.zipWith (· * ·) l c).sum * t := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rintro (_ | ⟨b, c⟩) t
        · simp
        · simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
          ring
    rw [List.zipWith_cons_cons, List.sum_cons, scale, ← e]
    exact Int.gcd_eq_gcd_ab m (listGcd l)

/-- Integer combinations of members are members. -/
theorem combination_mem {H : AddSubgroup ℤ} (l : List ℤ) : ∀ c : List ℤ, (∀ m ∈ l, m ∈ H) →
    (List.zipWith (· * ·) l c).sum ∈ H := by
  induction l with
  | nil => intro c _; simp
  | cons m l ih =>
    rintro (_ | ⟨b, c⟩) h
    · simp
    · rw [List.zipWith_cons_cons, List.sum_cons]
      exact H.add_mem (mul_mem_of_mem (h m (by simp)) b) (ih c fun x hx => h x (by simp [hx]))

/-- Existence, by a list of nonzero members with the least greatest common divisor. -/
theorem exists_generator_by_gcd (H : AddSubgroup ℤ) :
    ∃ n : ℤ, 0 ≤ n ∧ (H : Set ℤ) = nZ n := by
  by_cases hH : H = ⊥
  · exact ⟨0, le_rfl, by rw [hH, nZ_zero]; simp⟩
  obtain ⟨m, hm, m0⟩ := exists_ne_zero hH
  have ex : ∃ g : ℕ, ∃ l : List ℤ, l ≠ [] ∧ (∀ x ∈ l, x ∈ H ∧ x ≠ 0) ∧ listGcd l = g :=
    ⟨_, [m], by simp, by simpa using ⟨hm, m0⟩, rfl⟩
  classical
  obtain ⟨l, hl, members, hg⟩ := Nat.find_spec ex
  have least : ∀ l' : List ℤ, l' ≠ [] → (∀ x ∈ l', x ∈ H ∧ x ≠ 0) → Nat.find ex ≤ listGcd l' :=
    fun l' h h' => Nat.find_min' ex ⟨l', h, h', rfl⟩
  rw [← hg] at least
  have gmem : (listGcd l : ℤ) ∈ H := by
    obtain ⟨c, -, e⟩ := bezout l
    rw [e]
    exact combination_mem l c fun x hx => (members x hx).1
  refine ⟨listGcd l, by omega, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
  · change (listGcd l : ℤ) ∣ x
    by_cases x0 : x = 0
    · rw [x0]; exact dvd_zero _
    -- the list with `x` added
    have ge := least (x :: l) (by simp) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [⟨hx, x0⟩, members y hy])
    have dvd : listGcd (x :: l) ∣ listGcd l := by
      have : (listGcd (x :: l) : ℤ) ∣ listGcd l :=
        dvd_listGcd fun y hy => listGcd_dvd y (by simp [hy])
      exact_mod_cast this
    have le := Nat.le_of_dvd (listGcd_pos hl fun y hy => (members y hy).2) dvd
    rw [le_antisymm ge le]
    exact listGcd_dvd x (by simp)
  · rintro _ ⟨k, rfl⟩
    exact mul_mem_of_mem gmem k

/-- Atom `grp.foundations.subgroups-of-z.proof-gcd-of-the-members`.
By Bézout's identity the greatest common divisor of a list of members is a member; a list for which it
is least gives a member that divides every other, as one sees by adding that other member to the list. -/
theorem subgroups_by_gcd :
    (∀ H : AddSubgroup ℤ, ∃! n : ℤ, 0 ≤ n ∧ (H : Set ℤ) = nZ n) ∧
    ∀ (H : AddSubgroup ℤ) (n : ℤ), 0 ≤ n → (H : Set ℤ) = nZ n →
      (H = ⊥ → n = 0) ∧ (H ≠ ⊥ → IsLeast {x | x ∈ H ∧ 0 < x} n) := by
  refine ⟨fun H => ?_, fun H n => generator_of_eq⟩
  obtain ⟨n, hn, h⟩ := exists_generator_by_gcd H
  exact ⟨n, ⟨hn, h⟩, fun n' h' => generator_unique h'.1 h'.2 hn h⟩

/-! ### Three consecutive exponents -/

/-- The laws at `n` and `n + 1` give `b ^ n * a = a * b ^ n`. -/
theorem compare_consecutive {G : Type*} [Group G] {a b : G} {n : ℤ}
    (h : (a * b) ^ n = a ^ n * b ^ n) (h' : (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1)) :
    b ^ n * a = a * b ^ n := by
  have e : a ^ n * (b ^ n * a) * b = a ^ n * (a * b ^ n) * b := by
    calc a ^ n * (b ^ n * a) * b = a ^ n * b ^ n * (a * b) := by simp only [mul_assoc]
      _ = (a * b) ^ n * (a * b) := by rw [h]
      _ = (a * b) ^ (n + 1) := (zpow_add_one _ _).symm
      _ = a ^ (n + 1) * b ^ (n + 1) := h'
      _ = a ^ n * (a * b ^ n) * b := by
        rw [zpow_add_one, zpow_add_one]; simp only [mul_assoc]
  exact mul_left_cancel (mul_right_cancel e)

/-- The theorem for one pair. -/
theorem commute_of_three {G : Type*} [Group G] {a b : G} {n : ℤ}
    (h0 : (a * b) ^ n = a ^ n * b ^ n) (h1 : (a * b) ^ (n + 1) = a ^ (n + 1) * b ^ (n + 1))
    (h2 : (a * b) ^ (n + 2) = a ^ (n + 2) * b ^ (n + 2)) : a * b = b * a := by
  have e1 := compare_consecutive h0 h1
  have e2 : b ^ (n + 1) * a = a * b ^ (n + 1) :=
    compare_consecutive h1 (by rwa [add_assoc, one_add_one_eq_two])
  have e : b ^ n * (b * a) = b ^ n * (a * b) := by
    calc b ^ n * (b * a) = b ^ (n + 1) * a := by rw [zpow_add_one, mul_assoc]
      _ = a * b ^ (n + 1) := e2
      _ = a * b ^ n * b := by rw [zpow_add_one, mul_assoc]
      _ = b ^ n * a * b := by rw [e1]
      _ = b ^ n * (a * b) := mul_assoc _ _ _
  exact (mul_left_cancel e).symm

/-- Atom `grp.foundations.three-consecutive-powers.proof-compare-consecutive-identities`.
`(ab)^(n+1)` is evaluated with the law at `n` and at `n + 1`, and cancelling gives
`b^n a = a b^n`; the same at `n + 1` and one more cancellation give `ba = ab`. -/
theorem three_consecutive_powers :
    (∀ (G : Type*) [Group G] (a b : G) (n : ℤ),
      (∀ k : ℤ, k = n ∨ k = n + 1 ∨ k = n + 2 → (a * b) ^ k = a ^ k * b ^ k) → a * b = b * a) ∧
    (∀ (G : Type*) [Group G], (∃ n : ℤ, ∀ a b : G, ∀ k : ℤ, k = n ∨ k = n + 1 ∨ k = n + 2 →
      (a * b) ^ k = a ^ k * b ^ k) → ∀ a b : G, a * b = b * a) ∧
    ∃ (a b : Equiv.Perm (Fin 3)) (n : ℤ), (∀ k : ℤ, k = n ∨ k = n + 1 →
      (a * b) ^ k = a ^ k * b ^ k) ∧ a * b ≠ b * a := by
  refine ⟨fun G _ a b n h => ?_, fun G _ ⟨n, h⟩ a b => ?_, ?_⟩
  · exact commute_of_three (h _ (.inl rfl)) (h _ (.inr (.inl rfl))) (h _ (.inr (.inr rfl)))
  · exact commute_of_three (h a b _ (.inl rfl)) (h a b _ (.inr (.inl rfl)))
      (h a b _ (.inr (.inr rfl)))
  · refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, 0, ?_, by decide⟩
    rintro k (rfl | rfl) <;> simp

end Arche.Lessons.GroupProofs.Foundations.SubgroupsOfZAndConsecutivePowers
