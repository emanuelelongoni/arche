import Arche.Developments.ManyEarlyStages.Claim1
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.top.filters.nets-suffice.many-early-stages`, stated in the
problem "A number, seen by its remainders".
-/

namespace Arche.Developments.ManyEarlyStages.Claim7

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.Nets (Converges)
open Arche.Lessons.First.W4Topology.NetsOfNumbers (converges_iff_eps)
open Claim1 (stages_pnat)

/-- The numbers `1, 2, 3, …` as stages of the new kind. -/
@[ext] structure Div where
  /-- the number -/
  num : ℕ+

/-- `n` is later than `m` if `m` divides `n`. -/
instance : Preorder Div where
  le m n := (m.num : ℕ) ∣ n.num
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans

/-- The family `y` as a net with the new stages. -/
def net (y : ℕ+ → ℝ) : Div → ℝ := fun n => y n.num

/-- A multiple of `m` is at least `m`. -/
theorem le_of_later {m n : Div} (h : m ≤ n) : m.num ≤ n.num :=
  PNat.coe_le_coe _ _ |>.1 (Nat.le_of_dvd n.num.pos h)

/-- The remainder `r` of `a` on division by `n`, `0 ≤ r < n`. -/
def remainder (a : ℤ) (n : ℕ+) : ℤ := a % ((n : ℕ) : ℤ)

theorem remainder_of_nonneg {a : ℤ} (ha : 0 ≤ a) {n : ℕ+} (hn : a < ((n : ℕ) : ℤ)) :
    remainder a n = a := Int.emod_eq_of_lt ha hn

theorem remainder_of_neg {a : ℤ} (ha : a < 0) {n : ℕ+} (hn : -a ≤ ((n : ℕ) : ℤ)) :
    remainder a n = n + a := by
  rw [remainder, ← Int.add_emod_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- `0` at the even numbers and `1` at the odd ones. -/
def parity (n : ℕ+) : ℝ := if Even (n : ℕ) then 0 else 1

/-- The claim `m7`. -/
theorem certificate :
    ((∀ m n : Div, m ≤ n ↔ (m.num : ℕ) ∣ n.num) ∧ Stages Div ∧
      ∀ m n : Div, m ≤ ⟨m.num * n.num⟩ ∧ n ≤ ⟨m.num * n.num⟩) ∧
    ({m : Div | m ≤ ⟨12⟩} = {⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨6⟩, ⟨12⟩} ∧ {m : Div | m ≤ ⟨12⟩}.ncard = 6) ∧
    -- the remainder
    (∀ (a : ℤ) (n : ℕ+) (r : ℤ),
      remainder a n = r ↔ 0 ≤ r ∧ r < ((n : ℕ) : ℤ) ∧ ((n : ℕ) : ℤ) ∣ a - r) ∧
    (∀ a : ℤ, ((∃ c, Converges (net fun n => (remainder a n : ℝ)) c) ↔ 0 ≤ a) ∧
      (0 ≤ a → Converges (net fun n => (remainder a n : ℝ)) a ∧
        ∀ n : ℕ+, a < ((n : ℕ) : ℤ) → remainder a n = a) ∧
      (a < 0 → ∀ n : ℕ+, -a ≤ ((n : ℕ) : ℤ) → remainder a n = n + a)) ∧
    -- a convergent sequence gives a convergent net
    (∀ (y : ℕ+ → ℝ) (c : ℝ), Converges y c → Converges (net y) c) ∧
    -- the converse is false
    Converges (net parity) 0 ∧ ¬ ∃ c, Converges parity c := by
  have product (m n : Div) : m ≤ ⟨m.num * n.num⟩ ∧ n ≤ ⟨m.num * n.num⟩ :=
    ⟨Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩
  have twelve : {m : Div | m ≤ ⟨12⟩} = {⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨6⟩, ⟨12⟩} := by
    ext ⟨m⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Div.mk.injEq]
    change (m : ℕ) ∣ 12 ↔ _
    constructor
    · intro h
      have key : ∀ k < 13, k ∣ 12 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 12 := by
        decide
      have := (key m (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h)) h).resolve_left m.ne_zero
      simpa only [← PNat.coe_inj, PNat.val_ofNat] using this
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  have pos (a : ℤ) (ha : 0 ≤ a) : Converges (net fun n => (remainder a n : ℝ)) a := by
    intro U _ hU
    refine ⟨⟨a.toNat.succPNat⟩, fun n hn => ?_⟩
    have h : a.toNat + 1 ≤ (n.num : ℕ) := le_of_later hn
    change ((remainder a n.num : ℤ) : ℝ) ∈ U
    rwa [remainder_of_nonneg ha (by omega)]
  refine ⟨⟨fun _ _ => Iff.rfl, ⟨⟨⟨1⟩⟩, fun m n => ⟨_, product m n⟩⟩, product⟩, ⟨twelve, ?_⟩,
    fun a n r => ?_, fun a => ⟨⟨fun ⟨c, hc⟩ => ?_, fun ha => ⟨a, pos a ha⟩⟩,
      fun ha => ⟨pos a ha, fun n => remainder_of_nonneg ha⟩, fun ha n => remainder_of_neg ha⟩,
    fun y c h U hU hc => ?_, fun U _ h0 => ⟨⟨2⟩, fun n hn => ?_⟩, fun ⟨c, hc⟩ => ?_⟩
  · have : ({⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨6⟩, ⟨12⟩} : Set Div) =
        Div.mk '' (({1, 2, 3, 4, 6, 12} : Finset ℕ+) : Set ℕ+) := by
      simp [image_insert_eq]
    rw [twelve, this, ncard_image_of_injective _ fun _ _ h => congrArg Div.num h,
      ncard_coe_finset]
    decide
  · have hn : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
    constructor
    · rintro rfl
      exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, Int.dvd_self_sub_emod⟩
    · rintro ⟨h0, h1, h2⟩
      rw [remainder, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h2)]
      exact Int.emod_eq_of_lt h0 h1
  · -- for negative `a` there are arbitrarily large values after each stage
    by_contra ha
    obtain ⟨k, hk⟩ := (converges_iff_eps _ _).1 hc 1 one_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (c + 1 - a)
    let n : ℕ+ := k.num * (M + a.natAbs).succPNat
    have hn : M + a.natAbs + 1 ≤ (n : ℕ) := Nat.le_mul_of_pos_left _ k.num.pos
    have h := (abs_lt.1 (hk ⟨n⟩ (Dvd.intro _ rfl))).2
    change ((remainder a n : ℤ) : ℝ) - c < 1 at h
    rw [remainder_of_neg (not_le.1 ha) (by omega)] at h
    have hn' : (M : ℝ) ≤ (n : ℕ) := by exact_mod_cast (by omega : M ≤ (n : ℕ))
    push_cast at h
    linarith
  · obtain ⟨N, hN⟩ := h U hU hc
    exact ⟨⟨N⟩, fun n hn => hN _ (le_of_later hn)⟩
  · change parity n.num ∈ U
    rwa [parity, ite_eq_left (even_iff_two_dvd.2 hn)]
  · obtain ⟨N, hN⟩ := (converges_iff_eps _ _).1 hc (1 / 2) (by norm_num)
    have h0 := hN (2 * N) (PNat.coe_le_coe _ _ |>.1 (by
      simp only [PNat.mul_coe, PNat.val_ofNat]; omega))
    have h1 := hN (2 * N + 1) (PNat.coe_le_coe _ _ |>.1 (by
      simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]; omega))
    have e0 : parity (2 * N) = 0 := by simp [parity]
    have e1 : parity (2 * N + 1) = 1 := by simp [parity]
    rw [e0] at h0
    rw [e1] at h1
    linarith [(abs_lt.1 h0).1, (abs_lt.1 h1).2]

end Arche.Developments.ManyEarlyStages.Claim7
