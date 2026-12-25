import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
problem "Twelve notes".

`k * x % n` is the remainder of `kx` modulo `n`, the name of the note after `x` steps of `k` keys.
-/

/-- The remainders of `kx` modulo `n` for all `x ≥ 0`. -/
def names (n k : ℕ) : Set ℕ := Set.range fun x => k * x % n

/-- Two remainders are equal exactly if `x` and `x'` have the same remainder modulo `n / d`. -/
theorem same_name {n k : ℕ} (hn : 1 ≤ n) (x x' : ℕ) :
    k * x % n = k * x' % n ↔ x % (n / n.gcd k) = x' % (n / n.gcd k) := by
  constructor
  · exact fun h => Nat.ModEq.cancel_left_div_gcd hn h
  · intro h
    have h1 : n ∣ k * (n / n.gcd k) := by
      obtain ⟨j, hj⟩ := Nat.gcd_dvd_right n k
      refine ⟨j, ?_⟩
      calc k * (n / n.gcd k) = n.gcd k * j * (n / n.gcd k) := by rw [← hj]
        _ = n.gcd k * (n / n.gcd k) * j := by ring
        _ = n * j := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)]
    exact Nat.ModEq.of_dvd h1 (Nat.ModEq.mul_left' k h)

theorem quotient_pos {n k : ℕ} (hn : 1 ≤ n) : 0 < n / n.gcd k :=
  Nat.div_pos (Nat.gcd_le_left k hn) (Nat.gcd_pos_of_pos_left k hn)

theorem least {n k : ℕ} (hn : 1 ≤ n) : IsLeast {x : ℕ | 1 ≤ x ∧ n ∣ k * x} (n / n.gcd k) := by
  have key : ∀ x, n ∣ k * x ↔ n / n.gcd k ∣ x := fun x => by
    have := same_name (k := k) hn x 0
    simpa [Nat.dvd_iff_mod_eq_zero] using this
  refine ⟨⟨quotient_pos hn, (key _).mpr dvd_rfl⟩, fun x hx => ?_⟩
  exact Nat.le_of_dvd hx.1 ((key x).mp hx.2)

theorem different {n k : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (fun x => k * x % n) {x | x < n / n.gcd k} := by
  intro x hx x' hx' h
  have := (same_name hn x x').mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at this

theorem names_eq {n k : ℕ} (hn : 1 ≤ n) :
    names n k = (fun x => k * x % n) '' {x | x < n / n.gcd k} := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x % (n / n.gcd k), Nat.mod_lt _ (quotient_pos hn),
      (same_name hn _ _).mpr (Nat.mod_mod _ _)⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩

theorem names_card {n k : ℕ} (hn : 1 ≤ n) : (names n k).ncard = n / n.gcd k := by
  rw [names_eq hn, (different hn).ncard_image]
  have : {x | x < n / n.gcd k} = ((Finset.range (n / n.gcd k) : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_range]

/-- The claim `m6`. -/
theorem certificate :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      -- the least `x ≥ 1` for which `n` divides `kx` is `n / d`, where `d = gcd(n, k)`
      IsLeast {x : ℕ | 1 ≤ x ∧ n ∣ k * x} (n / n.gcd k) ∧
      -- the remainders of `kx` for `0 ≤ x < n / d` are different
      Set.InjOn (fun x => k * x % n) {x | x < n / n.gcd k} ∧
      -- the remainders of `kx` for all `x ≥ 0` are exactly `n / d` in number
      (names n k).ncard = n / n.gcd k ∧
      -- this number is `n` exactly if `n` and `k` are coprime
      (n / n.gcd k = n ↔ n.gcd k = 1)) ∧
    -- `n = 12`, `k = 7`: twelve names, and the first returns after twelve steps
    ((names 12 7).ncard = 12 ∧ IsLeast {x : ℕ | 1 ≤ x ∧ 12 ∣ 7 * x} 12) ∧
    -- `n = 12`, `k = 4`: three names, and the first returns after three steps
    ((names 12 4).ncard = 3 ∧ IsLeast {x : ℕ | 1 ≤ x ∧ 12 ∣ 4 * x} 3) := by
  refine ⟨fun n k hn _ => ⟨least hn, different hn, names_card hn, ?_⟩,
    ⟨names_card (by norm_num), least (by norm_num)⟩,
    ⟨names_card (by norm_num), least (by norm_num)⟩⟩
  constructor
  · intro h
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
    rw [h] at h1
    exact Nat.eq_of_mul_eq_mul_left hn (by rw [h1, mul_one])
  · intro h
    rw [h, Nat.div_one]

end Arche.Developments.ReachedFromTwo.Claim6
