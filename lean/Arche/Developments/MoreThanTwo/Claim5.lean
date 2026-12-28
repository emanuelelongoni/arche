import Mathlib.RingTheory.ZMod.UnitsCyclic

set_option autoImplicit false

namespace Arche.Developments.MoreThanTwo.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.square-roots.more-than-two`, stated in the
answer to "What is the answer for these three?".
-/

/-- The solutions of `x² = 1` on the clock with `n` hours. -/
abbrev roots (n : ℕ) [NeZero n] : Finset (ZMod n) := Finset.univ.filter fun x => x ^ 2 = 1

/-- `n` is `1`, `2`, `4`, a power of an odd prime, or twice such a power. -/
def InList (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)

/-- If the units form a cyclic group, at most two hours have the square `1`. -/
theorem card_le_of_isCyclic (n : ℕ) [NeZero n] (h : IsCyclic (ZMod n)ˣ) :
    (roots n).card ≤ 2 := by
  classical
  refine le_trans ?_ (IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (n := 2) two_pos)
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
    fun u : (ZMod n)ˣ => u ^ 2 = 1).image Units.val) fun x hx => ?_) Finset.card_image_le
  have hx1 : x ^ 2 = 1 := (Finset.mem_filter.1 hx).2
  have hx2 : x * x = 1 := by rw [← sq, hx1]
  exact Finset.mem_image.2 ⟨⟨x, x, hx2, hx2⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Units.ext hx1⟩, rfl⟩

/-- Three different solutions are more than two. -/
theorem two_lt_card (n : ℕ) [NeZero n] (x : ZMod n) (h : x ^ 2 = 1) (h1 : x ≠ 1) (h2 : x ≠ -1)
    (h3 : (1 : ZMod n) ≠ -1) : 2 < (roots n).card :=
  Finset.two_lt_card.2 ⟨x, by simp [h], 1, by simp, -1, by simp, h1, h2, h3⟩

/-- On a clock with more than two hours `1` is not `-1`. -/
theorem one_ne_neg_one (n : ℕ) (h : 2 < n) : (1 : ZMod n) ≠ -1 := by
  have : Fact (2 < n) := ⟨h⟩
  exact (ZMod.neg_one_ne_one (n := n)).symm

/-- If `n` is a product of two numbers without a common prime factor, both larger than `2`, then
more than two hours have the square `1`: take the hour that is `1` at the one and `-1` at the
other. -/
theorem of_coprime (a b : ℕ) [NeZero (a * b)] (hab : a.Coprime b) (ha : 2 < a) (hb : 2 < b) :
    2 < (roots (a * b)).card := by
  let e := ZMod.chineseRemainder hab
  have e1 := one_ne_neg_one a ha
  have e2 := one_ne_neg_one b hb
  refine two_lt_card _ (e.symm (1, -1)) ?_ ?_ ?_ (one_ne_neg_one _ (by nlinarith))
  · rw [← map_pow, ← map_one e.symm]
    exact congrArg _ (Prod.ext (one_pow 2) (neg_one_sq))
  · intro h
    have := congrArg e h
    rw [e.apply_symm_apply, map_one] at this
    exact e2 (congrArg Prod.snd this).symm
  · intro h
    have := congrArg e h
    rw [e.apply_symm_apply, map_neg, map_one] at this
    exact e1 (congrArg Prod.fst this)

/-- On the clock with `2^k` hours, `k ≥ 3`, also `2^(k-1) + 1` has the square `1`. -/
theorem of_two_pow (k : ℕ) (hk : 3 ≤ k) : 2 < (roots (2 ^ k)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hp : 0 < 2 ^ m := by positivity
  have hz : ((2 ^ (m + 3) : ℕ) : ZMod (2 ^ (m + 3))) = 0 := ZMod.natCast_self _
  refine two_lt_card _ ((2 ^ (m + 2) + 1 : ℕ) : ZMod (2 ^ (m + 3))) ?_ ?_ ?_
    (one_ne_neg_one _ (by rw [pow_add]; omega))
  · have : (((2 ^ (m + 2) + 1 : ℕ) : ZMod (2 ^ (m + 3)))) ^ 2 =
        ((2 ^ (m + 3) : ℕ) : ZMod (2 ^ (m + 3))) * (2 ^ (m + 1) + 1) + 1 := by
      push_cast; ring
    rw [this, hz, zero_mul, zero_add]
  · intro h
    have h' : ((2 ^ (m + 2) : ℕ) : ZMod (2 ^ (m + 3))) = 0 := by
      push_cast at h ⊢
      exact add_eq_right.1 h
    have := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    rw [pow_add, pow_add] at this
    omega
  · intro h
    have h' : ((2 ^ (m + 2) + 2 : ℕ) : ZMod (2 ^ (m + 3))) = 0 := by
      push_cast at h ⊢
      linear_combination h
    have := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    rw [pow_add, pow_add] at this
    omega

/-- If `n` is not in the list, more than two hours have the square `1`. -/
theorem of_not_inList (n : ℕ) [NeZero n] (h : ¬ InList n) : 2 < (roots n).card := by
  by_cases hodd : ∃ p, p.Prime ∧ Odd p ∧ p ∣ n
  · obtain ⟨p, hp, ho, hd⟩ := hodd
    obtain ⟨k, r, hr, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp.ne_one
    have hk : 1 ≤ k := by
      by_contra hk
      obtain rfl : k = 0 := by omega
      rw [pow_zero, one_mul] at hn
      exact hr (hn ▸ hd)
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hr (dvd_zero p)
    have hr1 : r ≠ 1 := by
      rintro rfl
      exact h (Or.inr (Or.inr (Or.inr ⟨p, k, hp, ho, hk, Or.inl (by rw [hn, mul_one])⟩)))
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact h (Or.inr (Or.inr (Or.inr ⟨p, k, hp, ho, hk, Or.inr (by rw [hn, mul_comm])⟩)))
    have hp3 : 2 < p := by
      have := hp.two_le
      rcases ho with ⟨j, rfl⟩
      omega
    subst hn
    exact of_coprime _ _ (((Nat.Prime.coprime_iff_not_dvd hp).2 hr).pow_left k)
      (lt_of_lt_of_le hp3 (Nat.le_self_pow (by omega) p)) (by omega)
  · have h2 : ∀ {q}, q.Prime → q ∣ n → q = 2 := fun {q} hq hd =>
      (hq.eq_two_or_odd').resolve_right fun ho => hodd ⟨q, hq, ho, hd⟩
    obtain ⟨k, hk⟩ : ∃ k, n = 2 ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne n) h2⟩
    subst hk
    refine of_two_pow k ?_
    by_contra hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h (Or.inl rfl)
    · exact h (Or.inr (Or.inl rfl))
    · exact h (Or.inr (Or.inr (Or.inl rfl)))

/-- The claim `m5`. The hour of the integer `x` on the clock with `n` hours is `(x : ZMod n)`.
The last part is for every `n ≥ 1`, which is what `NeZero n` says. -/
theorem certificate :
    (Finset.univ.filter fun x : ZMod 27 => x ^ 2 = 1).card = 2 ∧
    (Finset.univ.filter fun x : ZMod 33 => x ^ 2 = 1).card = 4 ∧
    (Finset.univ.filter fun x : ZMod 24 => x ^ 2 = 1).card = 8 ∧
    (∀ x : ZMod 27, x ^ 2 = 1 ↔ x = 1 ∨ x = 26) ∧
    (∀ x : ℤ, (x : ZMod 24) ^ 2 = 1 ↔ (x : ZMod 8) ^ 2 = 1 ∧ (x : ZMod 3) ^ 2 = 1) ∧
    (∀ (n : ℕ) [NeZero n], (Finset.univ.filter fun x : ZMod n => x ^ 2 = 1).card ≤ 2 ↔
      n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)) := by
  refine ⟨by decide, by decide, by decide, by decide, fun x => ?_, fun n _ => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have h : ∀ n : ℕ, (x : ZMod n) ^ 2 = 1 ↔ (n : ℤ) ∣ x ^ 2 - 1 := fun n => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.symm
    rw [h, h, h]
    push_cast
    omega
  · by_contra hn
    exact absurd h (not_le.2 (of_not_inList n hn))
  · exact card_le_of_isCyclic n ((ZMod.isCyclic_units_iff n).2 (Or.inr h))

end Arche.Developments.MoreThanTwo.Claim5
