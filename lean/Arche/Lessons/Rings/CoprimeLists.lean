import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Rings.CoprimeLists

variable {m : ℕ}

/-- ring.coprime.lists, positive divisors common to all positions. -/
def CommonDivisor (a : Fin m → ℤ) (d : ℤ) : Prop := 0 < d ∧ ∀ i, d ∣ a i

/-- ring.coprime.lists, the test on the whole list. -/
def RelPrime (a : Fin m → ℤ) : Prop := ∀ d, CommonDivisor a d → d = 1

/-- ring.coprime.lists, the test on distinct positions. -/
def PairwiseRelPrime (a : Fin m → ℤ) : Prop :=
  ∀ i j, i ≠ j → RelPrime ![a i, a j]

/-- ring.coprime.lists, greatest common divisor formulation. -/
theorem gcd_form (a : Fin m → ℤ) :
    RelPrime a ↔ IsGreatest {d | CommonDivisor a d} 1 := by
  have one : CommonDivisor a 1 := ⟨one_pos, fun _ => one_dvd _⟩
  constructor
  · exact fun h => ⟨one, fun d hd => (h d hd).le⟩
  · intro h d hd
    have low := hd.1
    have high : d ≤ 1 := h.2 hd
    omega

/-- ring.coprime.lists, all-zero lists including length zero. -/
theorem zeros (a : Fin m → ℤ) (ha : ∀ i, a i = 0) :
    (∀ d, 0 < d → CommonDivisor a d) ∧
    (¬ ∃ g, IsGreatest {d | CommonDivisor a d} g) ∧ ¬ RelPrime a := by
  have all : ∀ d, 0 < d → CommonDivisor a d :=
    fun d hd => ⟨hd, fun i => by rw [ha i]; exact dvd_zero d⟩
  refine ⟨all, ?_, fun h => (by decide : (2 : ℤ) ≠ 1) (h 2 (all 2 (by decide)))⟩
  rintro ⟨g, hg⟩
  have pos : 0 < g := hg.1.1
  have : g + 1 ≤ g := hg.2 (all (g + 1) (by omega))
  omega

/-- ring.coprime.lists, repeated values still occupy distinct positions. -/
theorem repeated : ¬ PairwiseRelPrime ![2, 2] := by
  intro h
  have eq := h 0 1 (by decide) 2 ⟨by decide, by intro i; fin_cases i <;> exact dvd_refl 2⟩
  exact (by decide : (2 : ℤ) ≠ 1) eq

/-- ring.coprime.lists, positive divisor of one in the gcd formulation. -/
private theorem divisor_one {d : ℤ} (pos : 0 < d) (hd : d ∣ 1) : d = 1 := by
  have := Int.le_of_dvd one_pos hd
  omega

/-- ring.coprime.lists, agreement with the ordinary two-integer gcd. -/
theorem two_integers (a b : ℤ) : RelPrime ![a, b] ↔ Int.gcd a b = 1 := by
  constructor
  · intro h
    by_cases hz : Int.gcd a b = 0
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hz
      exact ((zeros ![0, 0] (by intro i; fin_cases i <;> rfl)).2.2 h).elim
    have eq := h (Int.gcd a b) ⟨by omega, by
      intro i
      fin_cases i
      · exact Int.gcd_dvd_left a b
      · exact Int.gcd_dvd_right a b⟩
    omega
  · intro h d hd
    have pos := hd.1
    have cast : (d.toNat : ℤ) = d := by omega
    have dv : d.toNat ∣ Int.gcd a b :=
      Int.dvd_gcd (by rw [cast]; exact hd.2 0) (by rw [cast]; exact hd.2 1)
    rw [h] at dv
    have := Nat.eq_one_of_dvd_one dv
    omega

/-- ring.coprime.lists, all four consequences of the definitions. -/
theorem lists :
    (∀ n (a : Fin n → ℤ), RelPrime a ↔ IsGreatest {d | CommonDivisor a d} 1) ∧
    (∀ n (a : Fin n → ℤ), (∀ i, a i = 0) →
      (∀ d, 0 < d → CommonDivisor a d) ∧
      (¬ ∃ g, IsGreatest {d | CommonDivisor a d} g) ∧ ¬ RelPrime a) ∧
    ¬ PairwiseRelPrime ![2, 2] ∧ (∀ a b : ℤ, RelPrime ![a, b] ↔ Int.gcd a b = 1) :=
  ⟨fun _ => gcd_form, fun _ => zeros, repeated, two_integers⟩

/-- ring.coprime.pairwise.proof step 1. Select the first two positions. -/
theorem pair (a : Fin m → ℤ) (hm : 2 ≤ m) (h : PairwiseRelPrime a) :
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    i ≠ j ∧ RelPrime ![a i, a j] := by
  intro i j
  have ne : i ≠ j := by simp [i, j]
  exact ⟨ne, h i j ne⟩

/-- ring.coprime.pairwise.proof step 2. Restrict a divisor to any two entries. -/
theorem restrict {a : Fin m → ℤ} (i j : Fin m) {d : ℤ} (hd : CommonDivisor a d) :
    CommonDivisor ![a i, a j] d := by
  refine ⟨hd.1, ?_⟩
  intro k
  fin_cases k
  · exact hd.2 i
  · exact hd.2 j

/-- ring.coprime.pairwise.proof steps 2–3 and closing observation. One pair suffices. -/
theorem of_pair {a : Fin m → ℤ} {i j : Fin m} (_hne : i ≠ j)
    (h : RelPrime ![a i, a j]) : RelPrime a :=
  fun d hd => h d (restrict i j hd)

/-- ring.coprime.pairwise.proof step 3. Apply the conclusion to the selected pair. -/
theorem pairwise (a : Fin m → ℤ) (hm : 2 ≤ m) (h : PairwiseRelPrime a) : RelPrime a :=
  of_pair (a := a) (pair a hm h).1 (pair a hm h).2

/-- ring.coprime.false-converse.witness step 1. Subtract the multiples of d. -/
theorem whole : RelPrime ![2, 3, 4] := by
  intro d hd
  obtain ⟨k, hk⟩ := (show d ∣ 2 from hd.2 0)
  obtain ⟨l, hl⟩ := (show d ∣ 3 from hd.2 1)
  apply divisor_one hd.1
  refine ⟨l - k, ?_⟩
  rw [mul_sub, ← hl, ← hk]
  norm_num

/-- ring.coprime.false-converse.witness step 2. Test the first and third entries. -/
theorem bad_pair :
    (let a : Fin 3 → ℤ := ![2, 3, 4]
     CommonDivisor ![a 0, a 2] 2) ∧ ¬ PairwiseRelPrime ![2, 3, 4] := by
  have hd : CommonDivisor ![2, 4] 2 := by
    refine ⟨by decide, ?_⟩
    intro i
    fin_cases i
    · exact dvd_refl 2
    · exact ⟨2, by norm_num⟩
  exact ⟨hd, fun h => (by decide : (2 : ℤ) ≠ 1) (h 0 2 (by decide) 2 hd)⟩

/-- ring.coprime.false-converse.witness, shortest step at length two. -/
theorem two_agree (a : Fin 2 → ℤ) :
    (∀ i j, i ≠ j → ∀ d, CommonDivisor a d ↔ CommonDivisor ![a i, a j] d) ∧
    (RelPrime a ↔ PairwiseRelPrime a) := by
  have same : ∀ i j, i ≠ j → ∀ d, CommonDivisor a d ↔ CommonDivisor ![a i, a j] d := by
    intro i j ne d
    refine ⟨restrict i j, fun hd => ⟨hd.1, ?_⟩⟩
    intro k
    have cases : k = i ∨ k = j := by omega
    rcases cases with rfl | rfl
    · exact hd.2 0
    · exact hd.2 1
  exact ⟨same, fun h i j ne d hd => h d ((same i j ne d).mpr hd),
    fun h d hd => h 0 1 (by decide) d ((same 0 1 (by decide) d).mp hd)⟩

/-- ring.coprime.false-converse.witness, shortest step below length two. -/
theorem vacuous (a : Fin m → ℤ) (hm : m ≤ 1) : PairwiseRelPrime a := by
  intro i j ne
  exact (ne (by omega)).elim

/-- ring.coprime.false-converse.witness, shortest step for every smaller length. -/
theorem shortest (a : Fin m → ℤ) (hm : m < 3) (h : RelPrime a) : PairwiseRelPrime a := by
  by_cases he : m = 2
  · subst m
    exact (two_agree a).2.mp h
  exact vacuous a (by omega)

/-- ring.coprime.false-converse, claim tested by the witness. -/
def ConverseClaim : Prop :=
  ∀ n (a : Fin n → ℤ), 2 ≤ n → RelPrime a → PairwiseRelPrime a

/-- ring.coprime.false-converse.witness, steps 1–2 and minimality. -/
theorem converse_fails :
    RelPrime ![2, 3, 4] ∧ ¬ PairwiseRelPrime ![2, 3, 4] ∧ ¬ ConverseClaim ∧
    (∀ a : Fin 2 → ℤ,
      (∀ i j, i ≠ j → ∀ d, CommonDivisor a d ↔ CommonDivisor ![a i, a j] d) ∧
      (RelPrime a ↔ PairwiseRelPrime a)) ∧
    (∀ n (a : Fin n → ℤ), n ≤ 1 → PairwiseRelPrime a) ∧
    (∀ n (a : Fin n → ℤ), n < 3 → RelPrime a → PairwiseRelPrime a) :=
  ⟨whole, bad_pair.2, fun h => bad_pair.2 (h 3 ![2, 3, 4] (by decide) whole),
    two_agree, fun _ => vacuous, fun _ => shortest⟩

/-- ring.coprime.false-any-length.witness step 1. No singleton has a pair. -/
theorem single_pairs (a : ℤ) : PairwiseRelPrime ![a] :=
  vacuous _ (by decide)

/-- ring.coprime.false-any-length.witness step 2. Test the divisor two. -/
theorem single_divisor : CommonDivisor ![2] 2 ∧ ¬ RelPrime ![2] := by
  have hd : CommonDivisor ![2] 2 :=
    ⟨by decide, by intro i; fin_cases i; exact dvd_refl 2⟩
  exact ⟨hd, fun h => (by decide : (2 : ℤ) ≠ 1) (h 2 hd)⟩

/-- ring.coprime.false-any-length.witness, other short lists. Classify singletons. -/
theorem single (a : ℤ) : RelPrime ![a] ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro h
    by_cases ha : a ≠ 0
    · have eq := h |a| ⟨abs_pos.mpr ha, by intro i; fin_cases i; exact abs_dvd_self a⟩
      rcases le_total 0 a with hp | hn
      · exact Or.inl ((abs_of_nonneg hp).symm.trans eq)
      · rw [abs_of_nonpos hn] at eq
        exact Or.inr (by omega)
    · have hz : a = 0 := by omega
      subst a
      have eq := h 2 ⟨by decide, by intro i; fin_cases i; exact dvd_zero 2⟩
      omega
  · intro ha d hd
    have dv : d ∣ a := hd.2 0
    apply divisor_one hd.1
    rcases ha with rfl | rfl
    · exact dv
    · simpa using dv

/-- ring.coprime.false-any-length.witness, other short lists. Empty list. -/
theorem empty (a : Fin 0 → ℤ) : PairwiseRelPrime a ∧ CommonDivisor a 2 ∧ ¬ RelPrime a := by
  have hd : CommonDivisor a 2 := ⟨by decide, fun i => Fin.elim0 i⟩
  exact ⟨vacuous a (by decide), hd, fun h => (by decide : (2 : ℤ) ≠ 1) (h 2 hd)⟩

/-- ring.coprime.false-any-length, claim tested by the witness. -/
def AnyLengthClaim : Prop :=
  ∀ n (a : Fin n → ℤ), PairwiseRelPrime a → RelPrime a

/-- ring.coprime.false-any-length.witness, steps 1–2 and other short lists. -/
theorem any_length_fails :
    PairwiseRelPrime ![2] ∧ ¬ RelPrime ![2] ∧ ¬ AnyLengthClaim ∧
    (∀ a : ℤ, PairwiseRelPrime ![a]) ∧ (∀ a : ℤ, RelPrime ![a] ↔ a = 1 ∨ a = -1) ∧
    (∀ a : Fin 0 → ℤ, PairwiseRelPrime a ∧ CommonDivisor a 2 ∧ ¬ RelPrime a) :=
  ⟨single_pairs 2, single_divisor.2, fun h => single_divisor.2 (h 1 ![2] (single_pairs 2)),
    single_pairs, single, empty⟩

end Arche.Lessons.Rings.CoprimeLists
