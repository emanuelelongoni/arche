import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic

/-! `set.order.eg-numbers-to-100`: the numbers from 1 to 100 can be divided into seven groups in
which no number divides another one, and not into fewer. -/

namespace Arche.Lessons.Next.N8Order.SevenGroups

open Finset ArithmeticFunction

/-- The numbers from `1` to `100` are divided into the `k` non-empty groups `A 0, …, A (k-1)`, and
no number divides another one in its group. -/
structure Division (k : ℕ) (A : Fin k → Finset ℕ) : Prop where
  nonempty : ∀ i, (A i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  cover : ∀ x, x ∈ Icc 1 100 ↔ ∃ i, x ∈ A i
  free : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, x ∣ y → x = y

/-! ### Seven are enough -/

/-- The groups `{1}`, `{2,3}`, `{4,…,7}`, `{8,…,15}`, `{16,…,31}`, `{32,…,63}`, `{64,…,100}`. -/
def byDoubling : Fin 7 → Finset ℕ :=
  ![{1}, {2, 3}, Icc 4 7, Icc 8 15, Icc 16 31, Icc 32 63, Icc 64 100]

/-- A number and a proper multiple of it are never so close that the larger one is less than twice
the smaller one. -/
lemma twice_le {x y : ℕ} (hy : 0 < y) (h : x ∣ y) (hne : x ≠ y) : 2 * x ≤ y := by
  obtain ⟨q, rfl⟩ := h
  have h0 : q ≠ 0 := by rintro rfl; simp at hy
  have h1 : q ≠ 1 := by rintro rfl; simp at hne
  have : 2 ≤ q := by omega
  nlinarith

/-- In each group the largest number is less than twice the smallest. -/
lemma close : ∀ i, ∀ x ∈ byDoubling i, ∀ y ∈ byDoubling i, 0 < y ∧ y < 2 * x := by
  intro i x hx y hy
  fin_cases i <;> simp [byDoubling] at hx hy <;> omega

lemma division_byDoubling : Division 7 byDoubling where
  nonempty i := by fin_cases i <;> simp [byDoubling]
  disjoint i j hij := by
    rw [Finset.disjoint_left]
    intro x hx hy
    fin_cases i <;> fin_cases j <;> simp [byDoubling] at hx hy hij <;> omega
  cover x := by
    simp only [Fin.exists_fin_succ, byDoubling]
    simp
    omega
  free i x hx y hy h := by
    by_contra hne
    obtain ⟨h0, h1⟩ := close i x hx y hy
    exact absurd (twice_le h0 h hne) (not_le.2 h1)

/-! ### Six are not enough -/

/-- Of the numbers `1, 2, 4, 8, 16, 32, 64` no two can be in one group. -/
lemma seven_le {k : ℕ} {A : Fin k → Finset ℕ} (hA : Division k A) : 7 ≤ k := by
  have mem : ∀ a : Fin 7, ∃ i, 2 ^ (a : ℕ) ∈ A i := fun a =>
    (hA.cover _).1 (by fin_cases a <;> simp)
  choose g hg using mem
  have inj : Function.Injective g := by
    intro a b hab
    have ha := hg a
    rw [hab] at ha
    have : (2 : ℕ) ^ (a : ℕ) = 2 ^ (b : ℕ) := by
      rcases le_total (a : ℕ) b with h | h
      · exact hA.free _ _ ha _ (hg b) (pow_dvd_pow 2 h)
      · exact (hA.free _ _ (hg b) _ ha (pow_dvd_pow 2 h)).symm
    exact Fin.ext (Nat.pow_right_injective le_rfl this)
  simpa using Fintype.card_le_of_injective g inj

/-! ### Another way -/

/-- The groups of the numbers with `0, 1, …, 6` prime factors, counted with repetition. -/
def byFactors (i : Fin 7) : Finset ℕ := (Icc 1 100).filter fun x => cardFactors x = i

/-- A proper multiple has more prime factors. -/
lemma more_factors {x y : ℕ} (hy : 0 < y) (h : x ∣ y) (hne : x ≠ y) :
    cardFactors x < cardFactors y := by
  obtain ⟨q, rfl⟩ := h
  have h0 : q ≠ 0 := by rintro rfl; simp at hy
  have hx : x ≠ 0 := by rintro rfl; simp at hy
  have h1 : q ≠ 1 := by rintro rfl; simp at hne
  have := cardFactors_eq_zero_iff_eq_zero_or_one (n := q)
  rw [cardFactors_mul hx h0]
  omega

/-- A number with `k` prime factors is at least `2 ^ k`. -/
lemma two_pow_le {x : ℕ} (hx : x ≠ 0) : 2 ^ cardFactors x ≤ x := by
  rw [cardFactors_apply]
  calc 2 ^ x.primeFactorsList.length ≤ x.primeFactorsList.prod :=
        List.pow_length_le_prod _ _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
    _ = x := Nat.prod_primeFactorsList hx

/-- The number of prime factors is at most `6`, since `2 ^ 7 > 100`. -/
lemma factors_le {x : ℕ} (hx : x ∈ Icc 1 100) : cardFactors x ≤ 6 := by
  rw [mem_Icc] at hx
  by_contra h
  have h1 := two_pow_le (x := x) (by omega)
  have h2 : 2 ^ 7 ≤ 2 ^ cardFactors x := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma factors_two_pow (i : ℕ) : cardFactors (2 ^ i) = i :=
  cardFactors_apply_prime_pow Nat.prime_two

lemma division_byFactors : Division 7 byFactors where
  nonempty i := ⟨2 ^ (i : ℕ), by
    refine mem_filter.2 ⟨?_, factors_two_pow i⟩
    fin_cases i <;> simp⟩
  disjoint i j hij := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hij (Fin.ext ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2))
  cover x := ⟨fun hx => ⟨⟨cardFactors x, Nat.lt_succ_of_le (factors_le hx)⟩,
    mem_filter.2 ⟨hx, rfl⟩⟩, fun ⟨_, h⟩ => (mem_filter.1 h).1⟩
  free i x hx y hy h := by
    by_contra hne
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    have := more_factors (mem_Icc.1 hy1).1 h hne
    rw [(mem_filter.1 hx).2, hy2] at this
    exact lt_irrefl _ this

/-- `C` is a chain of numbers from `1` to `100` with the greatest element `x`, for divisibility. -/
def ChainTo (x : ℕ) (C : Finset ℕ) : Prop :=
  C ⊆ Icc 1 100 ∧ IsChain (· ∣ ·) (C : Set ℕ) ∧ x ∈ C ∧ ∀ c ∈ C, c ∣ x

/-- There is a chain of `Ω(x) + 1` numbers up to `x`: strike out one prime factor after another. -/
lemma chain_exists : ∀ k x : ℕ, x ∈ Icc 1 100 → cardFactors x = k →
    ∃ C, ChainTo x C ∧ C.card = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    exact ⟨{x}, ⟨by simpa using hx, by simp, by simp, by simp⟩, by simp⟩
  | succ k ih =>
    intro x hx hk
    have hx' := mem_Icc.1 hx
    have hx1 : x ≠ 1 := by rintro rfl; simp at hk
    have hp := Nat.minFac_prime hx1
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; omega
    have hyx : y ∣ x := ⟨_, by rw [mul_comm]; exact hy⟩
    have hyk : cardFactors y = k := by
      have := cardFactors_mul hp.ne_zero hy0
      rw [← hy, cardFactors_apply_prime hp] at this
      omega
    have hlt : y < x := by
      have := hp.two_le
      have : 0 < y := Nat.pos_of_ne_zero hy0
      calc y < 2 * y := by omega
        _ ≤ x.minFac * y := Nat.mul_le_mul_right y hp.two_le
        _ = x := hy.symm
    obtain ⟨C, ⟨h1, h2, h3, h4⟩, h5⟩ := ih y (mem_Icc.2 ⟨by omega, by omega⟩) hyk
    have hxC : x ∉ C := fun h => by
      have := Nat.dvd_antisymm hyx (h4 x h)
      omega
    refine ⟨insert x C, ⟨insert_subset hx h1, ?_, mem_insert_self _ _, ?_⟩, ?_⟩
    · rw [coe_insert]
      exact h2.insert fun c hc _ => Or.inr ((h4 c hc).trans hyx)
    · intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact dvd_rfl
      · exact (h4 c hc).trans hyx
    · rw [card_insert_of_notMem hxC, h5]

/-- The number of prime factors of `x` is the height of `x`: the greatest length (number of
elements less one) of a chain with the greatest element `x`. -/
lemma factors_height {x : ℕ} (hx : x ∈ Icc 1 100) :
    IsGreatest {k | ∃ C, ChainTo x C ∧ C.card = k + 1} (cardFactors x) := by
  refine ⟨chain_exists _ x hx rfl, ?_⟩
  rintro k ⟨C, ⟨h1, h2, -, h4⟩, h5⟩
  have pos : ∀ c ∈ C, 0 < c := fun c hc => (mem_Icc.1 (h1 hc)).1
  have h := card_le_card_of_injOn (s := C) (t := range (cardFactors x + 1)) (fun c => cardFactors c)
    (fun c hc => by
      refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ?_))
      rcases eq_or_ne c x with rfl | hne
      · exact le_rfl
      · exact (more_factors (mem_Icc.1 hx).1 (h4 c hc) hne).le)
    (fun a ha b hb hab => by
      by_contra hne
      rcases h2 ha hb hne with h | h
      · exact (more_factors (pos b hb) h hne).ne hab
      · exact (more_factors (pos a ha) h (Ne.symm hne)).ne hab.symm)
  rw [h5, card_range] at h
  omega

lemma factors_values : cardFactors 4 = 2 ∧ cardFactors 5 = 1 ∧ cardFactors 6 = 2 := by
  refine ⟨factors_two_pow 2, cardFactors_apply_prime (by norm_num), ?_⟩
  rw [show 6 = 2 * 3 from rfl, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

/-- `set.order.eg-numbers-to-100`. The seven groups between the powers of `2` are a division, and
in each the largest number is less than twice the smallest; no division has fewer groups, so seven
is the least number; the groups by the number of prime factors are a division too, and they are the
levels of the order by divisibility; `4` and `6` are in one group in both divisions, `4` and `5`
only in the first. -/
theorem seven_groups :
    Division 7 byDoubling ∧
    (∀ i, ∀ x ∈ byDoubling i, ∀ y ∈ byDoubling i, y < 2 * x) ∧
    IsLeast {k | ∃ A, Division k A} 7 ∧
    Division 7 byFactors ∧
    (∀ x ∈ Icc 1 100, IsGreatest {k | ∃ C, ChainTo x C ∧ C.card = k + 1} (cardFactors x)) ∧
    (∃ i, 4 ∈ byDoubling i ∧ 6 ∈ byDoubling i) ∧ (∃ i, 4 ∈ byFactors i ∧ 6 ∈ byFactors i) ∧
    (∃ i, 4 ∈ byDoubling i ∧ 5 ∈ byDoubling i) ∧ ¬ ∃ i, 4 ∈ byFactors i ∧ 5 ∈ byFactors i := by
  obtain ⟨h4, h5, h6⟩ := factors_values
  refine ⟨division_byDoubling, fun i x hx y hy => (close i x hx y hy).2,
    ⟨⟨_, division_byDoubling⟩, fun _ ⟨_, h⟩ => seven_le h⟩, division_byFactors,
    fun x hx => factors_height hx, ⟨2, by simp [byDoubling]⟩, ⟨2, ?_⟩, ⟨2, by simp [byDoubling]⟩, ?_⟩
  · simp [byFactors, h4, h6]
  · rintro ⟨i, h, h'⟩
    have a := (mem_filter.1 h).2
    have b := (mem_filter.1 h').2
    omega

end Arche.Lessons.Next.N8Order.SevenGroups
