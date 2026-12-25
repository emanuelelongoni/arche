import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FiveChairs.Claim3

/-!
Certificate for the claim `m3` of `dev.grp.permutations.transposition-graph.five-chairs`, stated in
the section "The four who sit opposite".

The `n` chairs are written `0, ..., n - 1`, the elements of `Fin n`, in place of `1, ..., n`. This
does not change the difference of two chairs.
-/

open Equiv

/-- Everybody moves on by one chair: `finRotate n` sends `i` to `i + 1` and the last chair to the
first. -/
abbrev moveOn (n : ℕ) : Perm (Fin n) := finRotate n

/-- The numbers of the chairs `x` and `y` differ by a multiple of `d`. -/
def Rel {n : ℕ} (d : ℕ) (x y : Fin n) : Prop := (d : ℤ) ∣ (y : ℤ) - (x : ℤ)

/-- Moving on adds 1 up to a multiple of `n`. -/
theorem moveOn_mod {n : ℕ} (x : Fin n) : (n : ℤ) ∣ (moveOn n x : ℤ) - (x + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.2; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · rw [h, Fin.val_last]
    exact ⟨-1, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

/-- Moving on by `k` chairs, forwards or backwards, adds `k` up to a multiple of `n`. -/
theorem zpow_mod {n : ℕ} (k : ℤ) (x : Fin n) :
    (n : ℤ) ∣ (((moveOn n) ^ k) x : ℤ) - (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := moveOn_mod (((moveOn n) ^ (k : ℤ)) x)
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
    have := dvd_add h ih
    ring_nf at this ⊢
    exact this
  | pred k ih =>
    have h := moveOn_mod (((moveOn n) ^ (-(k : ℤ) - 1)) x)
    rw [← Perm.mul_apply, ← zpow_one_add, show 1 + (-(k : ℤ) - 1) = -k by ring] at h
    have := dvd_sub ih h
    ring_nf at this ⊢
    exact this

/-- Two chairs whose numbers differ by a multiple of `n` are the same. -/
theorem eq_of_dvd {n : ℕ} {x y : Fin n} (h : (n : ℤ) ∣ (x : ℤ) - y) : x = y := by
  have h2 : (x : ℤ) % n = (y : ℤ) % n := Int.emod_eq_emod_iff_emod_sub_eq_zero.2
    (Int.emod_eq_zero_of_dvd h)
  rw [Int.emod_eq_of_lt (by omega) (by have := x.2; omega),
    Int.emod_eq_of_lt (by omega) (by have := y.2; omega)] at h2
  exact Fin.ext (by exact_mod_cast h2)

/-- `k` steps of length `l` lead from `x` to `y` exactly when `x + k l` and `y` differ by a multiple
of `n`. -/
theorem steps_iff {n : ℕ} (l : ℤ) (k : ℕ) (x y : Fin n) :
    ((moveOn n ^ l) ^ k) x = y ↔ (n : ℤ) ∣ (x : ℤ) + l * k - y := by
  rw [← zpow_natCast, ← zpow_mul]
  have h := zpow_mod (l * k) x
  constructor
  · intro e
    rw [e] at h
    have := (dvd_neg.2 h)
    ring_nf at this ⊢
    exact this
  · intro e
    refine eq_of_dvd ?_
    have := dvd_add h e
    ring_nf at this ⊢
    exact this

/-- `n` divides `l k` exactly when `n / gcd (l, n)` divides `k`. -/
theorem dvd_iff {n : ℕ} (hn : 1 ≤ n) (l : ℤ) (k : ℕ) :
    (n : ℤ) ∣ l * k ↔ n / Int.gcd l n ∣ k := by
  have hg : 0 < Int.gcd l n := Int.gcd_pos_of_ne_zero_right _ (by omega)
  obtain ⟨g, a, b, -, hab, ha, hb⟩ : ∃ g a b : ℕ, 0 < g ∧ Nat.Coprime a b ∧
      l.natAbs = a * g ∧ n = b * g :=
    ⟨_, _, _, hg, Nat.coprime_div_gcd_div_gcd hg,
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm,
      (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have e : Int.gcd l n = g := by
    change Nat.gcd l.natAbs n = g
    rw [ha, hb, Nat.gcd_mul_right, hab, one_mul]
  rw [e, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, ha, hb,
    Nat.mul_div_cancel _ hg0, mul_right_comm, Nat.mul_dvd_mul_iff_right hg0]
  exact ⟨(Nat.Coprime.symm hab).dvd_of_dvd_mul_left, fun h => h.mul_left _⟩

/-- The relation is symmetric. -/
theorem Rel.symm {n d : ℕ} {x y : Fin n} (h : Rel d x y) : Rel d y x := by
  have := dvd_neg.2 h
  rwa [neg_sub] at this

/-- The relation is transitive. -/
theorem Rel.trans {n d : ℕ} {x y z : Fin n} (h : Rel d x y) (h' : Rel d y z) : Rel d x z := by
  have := dvd_add h' h
  rwa [sub_add_sub_cancel] at this

/-- Moving on keeps the relation. -/
theorem moveOn_keeps {n d : ℕ} (hd : d ∣ n) (x y : Fin n) :
    Rel d (moveOn n x) (moveOn n y) ↔ Rel d x y := by
  have hd' : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 hd
  have h : (d : ℤ) ∣ ((moveOn n y : ℤ) - moveOn n x) - ((y : ℤ) - x) := by
    have := dvd_sub (hd'.trans (moveOn_mod y)) (hd'.trans (moveOn_mod x))
    ring_nf at this ⊢
    exact this
  exact (dvd_iff_dvd_of_dvd_sub h)

/-- The exchange of two chairs in the relation keeps the relation. -/
theorem swap_keeps {n d : ℕ} {a b : Fin n} (hab : Rel d a b) (x y : Fin n) :
    Rel d (swap a b x) (swap a b y) ↔ Rel d x y := by
  have h : ∀ z, Rel d z (swap a b z) := by
    intro z
    by_cases h1 : z = a
    · rwa [h1, swap_apply_left]
    by_cases h2 : z = b
    · rw [h2, swap_apply_right]
      exact hab.symm
    rw [swap_apply_of_ne_of_ne h1 h2]
    exact ⟨0, by ring⟩
  exact ⟨fun H => ((h x).trans H).trans (h y).symm, fun H => ((h x).symm.trans H).trans (h y)⟩

/-- Steps of length `l` meet all chairs exactly when `gcd (l, n) = 1`. -/
theorem meets_all_iff {n : ℕ} (l : ℤ) (x : Fin n) :
    (∀ y, ∃ k : ℕ, ((moveOn n ^ l) ^ k) x = y) ↔ Int.gcd l n = 1 := by
  simp only [steps_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h (moveOn n x)
    have h1 : (n : ℤ) ∣ l * k - 1 := by
      have := dvd_add hk (moveOn_mod x)
      ring_nf at this ⊢
      exact this
    have h2 : (Int.gcd l n : ℤ) ∣ l * k := (Int.gcd_dvd_left _ _).mul_right _
    have h3 := dvd_sub h2 ((Int.gcd_dvd_right l n).trans h1)
    rw [sub_sub_cancel] at h3
    exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h3)
  · intro h y
    have hn : (0 : ℤ) < n := by have := x.2; omega
    have hbez := Int.gcd_eq_gcd_ab l n
    rw [h, Nat.cast_one] at hbez
    set u := Int.gcdA l n
    set v := Int.gcdB l n
    refine ⟨(((y : ℤ) - x) * u % n).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), Int.emod_def]
    refine ⟨-(((y : ℤ) - x) * v) - l * (((y : ℤ) - x) * u / n), ?_⟩
    linear_combination ((x : ℤ) - y) * hbez

/-- The claim `m3`. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    -- for a divisor `d` of `n` both moves keep the relation "the chairs differ by a multiple of
    -- `d`"
    (∀ d : ℕ, d ∣ n → ∀ a b : Fin n, (d : ℤ) ∣ (b : ℤ) - a → ∀ x y : Fin n,
      (Rel d (moveOn n x) (moveOn n y) ↔ Rel d x y) ∧
      (Rel d (swap a b x) (swap a b y) ↔ Rel d x y)) ∧
    -- steps of length `l` (backwards for negative `l`) from any chair `x`
    (∀ (l : ℤ) (x : Fin n),
      -- they come back for the first time after `n / gcd (l, n)` steps
      0 < n / Int.gcd l n ∧ ((moveOn n ^ l) ^ (n / Int.gcd l n)) x = x ∧
      (∀ k : ℕ, 0 < k → k < n / Int.gcd l n → ((moveOn n ^ l) ^ k) x ≠ x) ∧
      -- and they meet all chairs exactly when `gcd (l, n) = 1`
      ((∀ y, ∃ k : ℕ, ((moveOn n ^ l) ^ k) x = y) ↔ Int.gcd l n = 1)) := by
  refine ⟨fun d hd a b hab x y => ⟨moveOn_keeps hd x y, swap_keeps hab x y⟩, fun l x => ?_⟩
  have key : ∀ k : ℕ, ((moveOn n ^ l) ^ k) x = x ↔ n / Int.gcd l n ∣ k := by
    intro k
    rw [steps_iff, add_sub_cancel_left, dvd_iff hn]
  refine ⟨?_, (key _).2 dvd_rfl, fun k hk hlt h => ?_, meets_all_iff l x⟩
  · exact Nat.div_pos (Nat.le_of_dvd hn (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)))
      (Int.gcd_pos_of_ne_zero_right _ (by omega))
  · exact absurd (Nat.le_of_dvd hk ((key k).1 h)) (by omega)

end Arche.Developments.FiveChairs.Claim3
