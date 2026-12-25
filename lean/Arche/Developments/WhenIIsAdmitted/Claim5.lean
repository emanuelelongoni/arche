import Arche.Lessons.First.W8Whole.GaussianExamples

set_option autoImplicit false

namespace Arche.Developments.WhenIIsAdmitted.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.whole.gaussian-table.when-i-is-admitted`, stated in the
section "The whole table" and in a note to "Two kinds of reasons".

`G` is the ring of the Gaussian integers, `N` the norm `x² + y²`, and `Prime` is the property of the
page: not `0`, not a unit, and a divisor of a product only if it divides one of the factors.
-/

open Arche.Gauss Zsqrtd Arche.Lessons.First.W8Whole.GaussianTable

/-- The Gaussian integers `x + yi` with `x` and `y` from `-7` to `7`. -/
def box : Finset G :=
  (Finset.Icc (-7 : ℤ) 7 ×ˢ Finset.Icc (-7 : ℤ) 7).map
    ⟨fun q => ⟨q.1, q.2⟩, fun _ _ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)⟩

/-- A Gaussian integer with a norm up to `49` is in the box. -/
theorem mem_box {z : G} (h : N z ≤ 49) : z ∈ box := by
  rw [normFormula] at h
  have hx : z.re.natAbs ≤ 7 := by nlinarith [Nat.zero_le (z.im.natAbs ^ 2)]
  have hy : z.im.natAbs ≤ 7 := by nlinarith [Nat.zero_le (z.re.natAbs ^ 2)]
  exact Finset.mem_map.mpr ⟨(z.re, z.im), by simp only [Finset.mem_product, Finset.mem_Icc]; omega,
    rfl⟩

/-- If all numbers with the norm `n ≤ 49` are Gaussian primes, one counts them in the box. -/
theorem count {n : ℕ} (hn : n ≤ 49) (h : ∀ z : G, N z = n → Prime z) :
    {z : G | Prime z ∧ N z = n}.ncard = {z ∈ box | N z = n}.card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun a => ⟨mem_box (a.2.trans_le hn), a.2⟩, fun a => ⟨h z a.2, a.2⟩⟩

/-- For `q = 3` and `q = 7` the numbers with the norm `q²` are the four numbers associated to `q`. -/
theorem inert {q : ℕ} (hq : q = 3 ∨ q = 7) (z : G) (h : N z = q ^ 2) : Prime z := by
  have pr : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  have ax : ∀ z ∈ box, N z = q ^ 2 → z = ⟨q, 0⟩ ∨ z = ⟨-(q : ℤ), 0⟩ ∨ z = ⟨0, q⟩ ∨
      z = ⟨0, -(q : ℤ)⟩ := by
    rcases hq with rfl | rfl <;> decide +kernel
  exact ((onAxis q z).mpr (ax z (mem_box (by rw [h]; rcases hq with rfl | rfl <;> norm_num)) h)).prime
    (step1 pr (by rcases hq with rfl | rfl <;> rfl))

/-- The claim `m5`. -/
theorem certificate :
    -- if `x - yi` is a unit times `x + yi`, the point lies on an axis or on a diagonal
    (∀ x y : ℤ, (∃ u : G, IsUnit u ∧ (⟨x, -y⟩ : G) = u * ⟨x, y⟩) →
      x = 0 ∨ y = 0 ∨ x = y ∨ x = -y) ∧
    -- a Gaussian prime divides exactly one prime number
    (∀ ρ : G, Prime ρ → ∃! p : ℕ, p.Prime ∧ ρ ∣ (p : G)) ∧
    -- the factorisation of `11 + 7i`, with the quotients as complex numbers
    ((11 + 7 * i : G) = (1 + i) * (2 - i) * (4 + i) ∧
      (11 + 7 * Complex.I) / (1 + Complex.I) = 9 - 2 * Complex.I ∧
      ¬ (2 + i : G) ∣ 9 - 2 * i ∧
      (9 - 2 * Complex.I) / (2 - Complex.I) = 4 + Complex.I) ∧
    -- the numbers of Gaussian primes with a given norm
    ({z : G | Prime z ∧ N z = 5}.ncard = 8 ∧ {z : G | Prime z ∧ N z = 13}.ncard = 8 ∧
      {z : G | Prime z ∧ N z = 17}.ncard = 8 ∧ {z : G | Prime z ∧ N z = 2}.ncard = 4 ∧
      {z : G | Prime z ∧ N z = 9}.ncard = 4 ∧ {z : G | Prime z ∧ N z = 49}.ncard = 4) ∧
    -- if `a² ≡ -1` modulo `p`, then `p` divides `(i - a)(i + a)` and neither factor
    (∀ p : ℕ, p.Prime → ∀ a : ℤ, a ^ 2 ≡ -1 [ZMOD p] →
      (p : G) ∣ (i - a) * (i + a) ∧ ¬ (p : G) ∣ i - a ∧ ¬ (p : G) ∣ i + a) := by
  obtain ⟨-, ⟨-, q1, q2, -⟩, ⟨-, -, nd, q3, q4, -⟩, ⟨-, -, -, -, e⟩, -⟩ :=
    Arche.Lessons.First.W8Whole.GaussianExamples.gaussian_factor
  have pn {n : ℕ} (hn : n.Prime) (z : G) (h : N z = n) : Prime z := normPrime (h ▸ hn)
  refine ⟨?_, fun ρ => onePrime, ⟨e, q1.trans q2, nd, q3.trans q4⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun p hp a ha => ?_⟩
  · rintro x y ⟨u, hu, h⟩
    have as : Associated (⟨x, y⟩ : G) (star ⟨x, y⟩) := by
      rw [show star (⟨x, y⟩ : G) = u * ⟨x, y⟩ from h]
      exact associated_unit_mul_right _ _ hu
    have := (diagonals _).mp as
    simp only [Axis] at this
    omega
  · rw [count (by norm_num) (pn (by norm_num))]; decide +kernel
  · rw [count (by norm_num) (pn (by norm_num))]; decide +kernel
  · rw [count (by norm_num) (pn (by norm_num))]; decide +kernel
  · rw [count (by norm_num) (pn (by norm_num))]; decide +kernel
  · have pr : ∀ z : G, N z = 9 → Prime z := inert (q := 3) (.inl rfl)
    rw [count (by norm_num) pr]; decide +kernel
  · have pr : ∀ z : G, N z = 49 → Prime z := inert (q := 7) (.inr rfl)
    rw [count (by norm_num) pr]; decide +kernel
  · have no (z : G) (hz : z.im = 1) : ¬ (p : G) ∣ z := by
      rintro ⟨w, rfl⟩
      have : (p : ℤ) ∣ 1 := ⟨w.im, by simpa [Zsqrtd.im_mul] using hz.symm⟩
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
    obtain ⟨s, hs⟩ := ha.dvd
    refine ⟨⟨(s : G), ?_⟩, no _ (by simp [i]), no _ (by simp [i])⟩
    have sq : (i : G) ^ 2 = -1 := by decide
    have := congrArg (Int.cast : ℤ → G) hs
    push_cast at this
    linear_combination sq + this

end Arche.Developments.WhenIIsAdmitted.Claim5
