import Arche.Lessons.First.W8Division.Factorisation

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim1

open Arche.Lessons.First.W8Division.Factorisation
  (Indecomposable M M_system indecomposable_of_divisors nine_indecomposable twentyone_indecomposable
    fortynine_indecomposable)

/-!
Certificate for the claim `m1` of `dev.nt.division.exponents.one-factorisation`, stated in the
opening and in the section "What each of them uses".

`M` is the set of positive integers with remainder 1 on division by 4 (`n % 4 = 1`, which excludes
0). `Indecomposable M m` says that `m` is a member other than 1 and not a product of two members
other than 1: it "cannot be split". A way to write a number as a product is a list, and "up to
order" is `List.Perm`.
-/

theorem mem_M {n : ℕ} : n ∈ M ↔ n % 4 = 1 := Iff.rfl

theorem five_indecomposable : Indecomposable M 5 := by
  refine indecomposable_of_divisors (by simp [mem_M]) (by norm_num) fun a ha _ => ?_
  rw [show Nat.divisors 5 = {1, 5} by decide] at ha
  simpa using ha

/-- A member that cannot be split and divides 441 is 9, 21 or 49. -/
theorem factor_of_441 {a : ℕ} (ha : Indecomposable M a) (h : a ∣ 441) :
    a = 9 ∨ a = 21 ∨ a = 49 := by
  obtain ⟨hM, h1, hsplit⟩ := ha
  have hmem : a ∈ ({1, 3, 7, 9, 21, 49, 63, 147, 441} : Finset ℕ) := by
    rw [← show Nat.divisors 441 = {1, 3, 7, 9, 21, 49, 63, 147, 441} by decide +kernel]
    exact Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  rw [mem_M] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have h441 : a ≠ 441 := by
    rintro rfl
    exact hsplit ⟨9, by simp [mem_M], 49, by simp [mem_M], by norm_num, by norm_num, by norm_num⟩
  omega

/-- The two ways to write 441. -/
theorem ways_441 (l : List ℕ) (hl : ∀ a ∈ l, Indecomposable M a) (h : l.prod = 441) :
    l.Perm [9, 49] ∨ l.Perm [21, 21] := by
  have hf : ∀ a ∈ l, a = 9 ∨ a = 21 ∨ a = 49 := fun a ha =>
    factor_of_441 (hl a ha) (h ▸ List.dvd_prod ha)
  match l, hf, h with
  | [], _, h => simp at h
  | [a], hf, h =>
      have := hf a (by simp)
      simp only [List.prod_cons, List.prod_nil] at h
      omega
  | [a, b], hf, h =>
      have ha := hf a (by simp)
      have hb := hf b (by simp)
      simp only [List.prod_cons, List.prod_nil] at h
      rcases ha with rfl | rfl | rfl
      · obtain rfl : b = 49 := by omega
        exact Or.inl (List.Perm.refl _)
      · obtain rfl : b = 21 := by omega
        exact Or.inr (List.Perm.refl _)
      · obtain rfl : b = 9 := by omega
        exact Or.inl (List.Perm.swap _ _ _)
  | a :: b :: c :: t, hf, h =>
      -- three factors are too many: each is at least 9
      exfalso
      have ha := hf a (by simp)
      have hb := hf b (by simp)
      have hc := hf c (by simp)
      have ht : 0 < t.prod := List.prod_pos fun x hx => by
        have := hf x (by simp [hx])
        omega
      simp only [List.prod_cons] at h
      have h1 : 9 ≤ c * t.prod := by nlinarith [show 9 ≤ c by omega]
      have h2 : 81 ≤ b * (c * t.prod) := Nat.mul_le_mul (show 9 ≤ b by omega) h1
      have h3 : 9 * 81 ≤ a * (b * (c * t.prod)) := Nat.mul_le_mul (show 9 ≤ a by omega) h2
      omega

/-- The claim `m1`. -/
theorem certificate :
    -- `M` consists of the positive integers with remainder 1 on division by 4
    (∀ n : ℕ, n ∈ M ↔ 0 < n ∧ n % 4 = 1) ∧
    -- `M` contains 1 and all products of its members
    (1 ∈ M ∧ ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) ∧
    -- 45 = 5 * 9 with members 5 and 9, and 5, 9, 21, 49 cannot be split
    (45 = 5 * 9 ∧ Indecomposable M 5 ∧ Indecomposable M 9 ∧ Indecomposable M 21 ∧
      Indecomposable M 49) ∧
    -- the ways to write 441 as a product of members that cannot be split are exactly 9 * 49 and
    -- 21 * 21, up to order, and these two are different
    ((∀ l : List ℕ, ((∀ a ∈ l, Indecomposable M a) ∧ l.prod = 441) ↔
        (l.Perm [9, 49] ∨ l.Perm [21, 21])) ∧ ¬ [9, 49].Perm [21, 21]) ∧
    -- there are no integers x, y with 9x + 21y = 1
    (¬ ∃ x y : ℤ, 9 * x + 21 * y = 1) ∧
    -- but 1 is the only member that divides both 9 and 21 with quotients in `M`
    (∀ d ∈ M, ((∃ k ∈ M, 9 = d * k) ∧ (∃ k ∈ M, 21 = d * k)) ↔ d = 1) ∧
    -- the difference of two members is a multiple of 4 and not a member
    (∀ a ∈ M, ∀ b ∈ M, (4 : ℤ) ∣ (a : ℤ) - b ∧ ¬ ∃ c ∈ M, (c : ℤ) = (a : ℤ) - b) := by
  refine ⟨fun n => by rw [mem_M]; omega, ⟨M_system.one, M_system.mul⟩,
    ⟨by norm_num, five_indecomposable, nine_indecomposable, twentyone_indecomposable,
      fortynine_indecomposable⟩, ⟨fun l => ⟨fun h => ways_441 l h.1 h.2, ?_⟩, by decide⟩,
    by omega, fun d hd => ⟨?_, ?_⟩, fun a ha b hb => ?_⟩
  · rintro (h | h)
    · refine ⟨fun a ha => ?_, by rw [h.prod_eq]; norm_num⟩
      have := h.subset ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      exacts [nine_indecomposable, fortynine_indecomposable]
    · refine ⟨fun a ha => ?_, by rw [h.prod_eq]; norm_num⟩
      have := h.subset ha
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
      exact this ▸ twentyone_indecomposable
  · rintro ⟨⟨k, -, hk⟩, ⟨k', -, hk'⟩⟩
    have h3 : d ∣ 3 := (Nat.dvd_sub (Dvd.intro k' hk'.symm : d ∣ 21) (dvd_mul_of_dvd_right (Dvd.intro k hk.symm : d ∣ 9) 2))
    rw [mem_M] at hd
    rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h | h <;> omega
  · rintro rfl
    exact ⟨⟨9, by simp [mem_M], by norm_num⟩, ⟨21, by simp [mem_M], by norm_num⟩⟩
  · rw [mem_M] at ha hb
    refine ⟨by omega, ?_⟩
    rintro ⟨c, hc, h⟩
    rw [mem_M] at hc
    omega

end Arche.Developments.OneFactorisation.Claim1
