import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace Arche.Lessons.Next.N5Equations.MarkovThree

/-- Positive integers with `x² + y² + z² = kxyz`. -/
def Sol (k x y z : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = k * x * y * z

lemma Sol.swap {k x y z : ℤ} (h : Sol k x y z) : Sol k y x z :=
  ⟨h.2.1, h.1, h.2.2.1, by linear_combination h.2.2.2⟩

lemma Sol.rot {k x y z : ℤ} (h : Sol k x y z) : Sol k y z x :=
  ⟨h.2.1, h.2.2.1, h.1, by linear_combination h.2.2.2⟩

/-- A solution can be put in order. -/
lemma Sol.order {k x y z : ℤ} (h : Sol k x y z) :
    ∃ a b c, Sol k a b c ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = x + y + z := by
  rcases le_total x y with p | p <;> rcases le_total y z with q | q <;>
    rcases le_total x z with s | s
  · exact ⟨x, y, z, h, p, q, rfl⟩
  · exact ⟨x, y, z, h, p, q, rfl⟩
  · exact ⟨x, z, y, h.swap.rot, s, q, by ring⟩
  · exact ⟨z, x, y, h.rot.rot, s, p, by ring⟩
  · exact ⟨y, x, z, h.swap, p, s, by ring⟩
  · exact ⟨y, z, x, h.rot, q, s, by ring⟩
  · exact ⟨z, y, x, h.rot.swap, q, p, by ring⟩
  · exact ⟨z, y, x, h.rot.swap, q, p, by ring⟩

/-- The other root `z' = kxy - z = (x² + y²) / z` gives a solution. -/
lemma Sol.last {k x y z : ℤ} (h : Sol k x y z) : Sol k x y (k * x * y - z) := by
  obtain ⟨hx, hy, hz, e⟩ := h
  have p : z * (k * x * y - z) = x ^ 2 + y ^ 2 := by linear_combination -e
  exact ⟨hx, hy, (mul_pos_iff_of_pos_left hz).mp (by rw [p]; positivity), by linear_combination e⟩

/-- Step 1: in a solution with the least sum, put in order, `kx ≤ 3`. -/
lemma step1 {k : ℤ} (h : ∃ x y z, Sol k x y z) :
    ∃ x y z, Sol k x y z ∧ x ≤ y ∧ y ≤ z ∧ k * x ≤ 3 := by
  classical
  have ex : ∃ n : ℕ, ∃ x y z, Sol k x y z ∧ (x + y + z).toNat = n := by
    obtain ⟨x, y, z, h⟩ := h
    exact ⟨_, x, y, z, h, rfl⟩
  obtain ⟨x₀, y₀, z₀, h₀, hn⟩ := Nat.find_spec ex
  obtain ⟨x, y, z, s, xy, yz, sum⟩ := h₀.order
  refine ⟨x, y, z, s, xy, yz, ?_⟩
  have s' := s.last
  have least := Nat.find_min' ex ⟨_, _, _, s', rfl⟩
  have zz' : z ≤ k * x * y - z := by
    have := s'.1; have := s'.2.1; have := s'.2.2.1
    have := s.2.2.1
    omega
  have f : 0 ≤ 2 * y ^ 2 + x ^ 2 - k * x * y ^ 2 := by
    have : (y - z) * (y - (k * x * y - z)) = 2 * y ^ 2 + x ^ 2 - k * x * y ^ 2 := by
      linear_combination -s.2.2.2
    rw [← this]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have x2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ s.1.le xy 2
  have y2 : 0 < y ^ 2 := pow_pos s.2.1 2
  exact le_of_mul_le_mul_right (by linarith : k * x * y ^ 2 ≤ 3 * y ^ 2) y2

/-- Step 2. -/
lemma step2 {k x y z : ℤ} (h : Sol k x y z) : ¬ k * x ≤ 2 := by
  obtain ⟨hx, hy, hz, e⟩ := h
  intro l
  have : k * x * (y * z) ≤ 2 * (y * z) := mul_le_mul_of_nonneg_right l (by positivity)
  have : x ^ 2 + (y - z) ^ 2 ≤ 0 := by linarith
  have := pow_pos hx 2
  have := sq_nonneg (y - z)
  linarith

/-- Step 3. -/
lemma step3 {k : ℤ} (hk : 1 ≤ k) (h : ∃ x y z, Sol k x y z) : k = 1 ∨ k = 3 := by
  obtain ⟨x, y, z, s, -, -, l⟩ := step1 h
  have := step2 s
  have e : k * x = 3 := by omega
  have d : k ∣ 3 := ⟨x, e.symm⟩
  have := Int.le_of_dvd (by norm_num) d
  interval_cases k
  · exact .inl rfl
  · omega
  · exact .inr rfl

lemma sq_mod (a : ℤ) : 3 ∣ a ∨ a ^ 2 % 3 = 1 := by
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h
  · exact .inl (Int.dvd_of_emod_eq_zero h)
  · right; rw [pow_two, Int.mul_emod, h]; rfl
  · right; rw [pow_two, Int.mul_emod, h]; rfl

/-- If `3` divides one of the numbers, then it divides the two others. -/
lemma others {x y z : ℤ} (e : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) (h : 3 ∣ x) : 3 ∣ y ∧ 3 ∣ z := by
  have d : 3 ∣ y ^ 2 + z ^ 2 := by
    rw [show y ^ 2 + z ^ 2 = x * (y * z - x) by linear_combination e]; exact h.mul_right _
  have sq {a : ℤ} (h : 3 ∣ a) : 3 ∣ a ^ 2 := dvd_pow h (by norm_num)
  rcases sq_mod y with p | p <;> rcases sq_mod z with q | q
  · exact ⟨p, q⟩
  · have := sq p; omega
  · have := sq q; omega
  · omega

/-- Step 4: `3` divides the three numbers of a solution for `k = 1`. -/
lemma three_dvd {x y z : ℤ} (e : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) : 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z := by
  have one : 3 ∣ x ∨ 3 ∣ y ∨ 3 ∣ z := by
    by_contra k
    have k : ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧ ¬ 3 ∣ z := by tauto
    have a := (sq_mod x).resolve_left k.1
    have b := (sq_mod y).resolve_left k.2.1
    have c := (sq_mod z).resolve_left k.2.2
    have : 3 ∣ x * y * z := by rw [← e]; omega
    rcases Int.prime_three.dvd_or_dvd this with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact k.1 h
      · exact k.2.1 h
    · exact k.2.2 h
  rcases one with h | h | h
  · exact ⟨h, others e h⟩
  · obtain ⟨p, q⟩ := others (x := y) (y := x) (z := z) (by linear_combination e) h
    exact ⟨p, h, q⟩
  · obtain ⟨p, q⟩ := others (x := z) (y := x) (z := y) (by linear_combination e) h
    exact ⟨p, q, h⟩

/-- Step 4. -/
lemma step4 (a b c : ℤ) :
    Sol 1 a b c ↔ ∃ x y z, Sol 3 x y z ∧ a = 3 * x ∧ b = 3 * y ∧ c = 3 * z := by
  constructor
  · rintro ⟨ha, hb, hc, e⟩
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := three_dvd (by linear_combination e : _ = a * b * c)
    exact ⟨x, y, z, ⟨by omega, by omega, by omega, by linarith⟩, rfl, rfl, rfl⟩
  · rintro ⟨x, y, z, ⟨hx, hy, hz, e⟩, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by linear_combination 9 * e⟩

/-- nt.equations.markov-only-three.proof. The last two parts are the remark on the least
solutions. -/
theorem onlyThree :
    (∀ k : ℤ, 1 ≤ k → (∃ x y z, Sol k x y z) → k = 1 ∨ k = 3) ∧
    (∀ a b c, Sol 1 a b c ↔ ∃ x y z, Sol 3 x y z ∧ a = 3 * x ∧ b = 3 * y ∧ c = 3 * z) ∧
    (Sol 3 1 1 1 ∧ ∀ x y z, Sol 3 x y z → 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z) ∧
    (Sol 1 3 3 3 ∧ ∀ x y z, Sol 1 x y z → 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z) := by
  refine ⟨fun k => step3, step4, ⟨by norm_num [Sol], fun x y z h => ⟨h.1, h.2.1, h.2.2.1⟩⟩,
    by norm_num [Sol], fun x y z h => ?_⟩
  obtain ⟨a, b, c, ⟨ha, hb, hc, -⟩, rfl, rfl, rfl⟩ := (step4 x y z).mp h
  omega

end Arche.Lessons.Next.N5Equations.MarkovThree
