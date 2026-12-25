import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim9

/-!
Certificate for the claim `m9` of `dev.logic.sentences.quantifiers.always-awake`, stated in the problem
"Everybody comes home". `f^[n]` is `f` applied `n` times. The circle with `k` elements is `ZMod k`, on
which one step forward is `a ↦ a + 1`.
-/

universe u

/-- If `f^n (x) = x`, the same holds for each multiple of `n`. -/
theorem home_of_dvd {X : Type u} {f : X → X} {x : X} {n m : ℕ} (h : f^[n] x = x) (hd : n ∣ m) :
    f^[m] x = x :=
  Function.IsPeriodicPt.trans_dvd (f := f) h hd

/-- One circle with `k` elements for each `k ≥ 1`. -/
abbrev Circles : Type := Σ k : ℕ+, ZMod k

/-- One step further on each circle. -/
def step (x : Circles) : Circles := ⟨x.1, x.2 + 1⟩

theorem step_iterate (n : ℕ) (k : ℕ+) (a : ZMod k) : step^[n] ⟨k, a⟩ = ⟨k, a + n⟩ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [step, add_assoc]

/-- After `n` steps one is at home on the circle with `k` elements exactly if `k` divides `n`. -/
theorem step_home (n : ℕ) (k : ℕ+) (a : ZMod k) :
    step^[n] ⟨k, a⟩ = ⟨k, a⟩ ↔ (k : ℕ) ∣ n := by
  rw [step_iterate, ← ZMod.natCast_eq_zero_iff]
  simp

theorem step_nobody (n : ℕ) (hn : 1 ≤ n) (a : ZMod (n.succPNat : ℕ+)) :
    step^[n] ⟨n.succPNat, a⟩ ≠ ⟨n.succPNat, a⟩ := by
  rw [Ne, step_home]
  exact Nat.not_dvd_of_pos_of_lt hn n.lt_succ_self

/-- The claim `m9`. -/
theorem certificate :
    -- 1. for a finite set the two sentences say the same
    (∀ (X : Type u) (_ : Finite X) (f : X → X),
      (∀ x, ∃ n ≥ 1, f^[n] x = x) ↔ ∃ n ≥ 1, ∀ x, f^[n] x = x) ∧
    -- the product of the numbers `n x` serves, and so does their least common multiple
    (∀ (X : Type u) (_ : Fintype X) (f : X → X) (n : X → ℕ), (∀ x, n x ≥ 1 ∧ f^[n x] x = x) →
      (∏ x, n x ≥ 1 ∧ ∀ x, f^[∏ x, n x] x = x) ∧
      (Finset.univ.lcm n ≥ 1 ∧ ∀ x, f^[Finset.univ.lcm n] x = x)) ∧
    -- 2. the circles: an infinite set, with `k` elements on the circle number `k`
    (Infinite Circles ∧ (∀ k : ℕ+, Nat.card (ZMod k) = k) ∧
      -- on the circle with `k` elements everybody comes home after `k` steps
      (∀ (k : ℕ+) (a : ZMod k), step^[k] ⟨k, a⟩ = ⟨k, a⟩) ∧
      (∀ x, ∃ n ≥ 1, step^[n] x = x) ∧
      -- on the circle with `n + 1` elements nobody is at home after `n` steps
      (∀ n ≥ 1, ∀ a : ZMod (n.succPNat : ℕ+), step^[n] ⟨n.succPNat, a⟩ ≠ ⟨n.succPNat, a⟩) ∧
      ¬ ∃ n ≥ 1, ∀ x, step^[n] x = x) ∧
    -- 3. a finite group
    ∀ (G : Type u) (_ : Group G) (_ : Finite G),
      (∀ g : G, ∃ n ≥ 1, g ^ n = 1) ∧ (∃ n ≥ 1, ∀ g : G, g ^ n = 1) ∧
      -- the product of the numbers of the elements serves
      (∀ (_ : Fintype G) (n : G → ℕ), (∀ g, n g ≥ 1 ∧ g ^ n g = 1) →
        ∏ g, n g ≥ 1 ∧ ∀ g : G, g ^ ∏ g, n g = 1) ∧
      -- and so does the number of the elements
      (Nat.card G ≥ 1 ∧ ∀ g : G, g ^ Nat.card G = 1) := by
  have prod : ∀ (X : Type u) (_ : Fintype X) (f : X → X) (n : X → ℕ),
      (∀ x, n x ≥ 1 ∧ f^[n x] x = x) → ∏ x, n x ≥ 1 ∧ ∀ x, f^[∏ x, n x] x = x :=
    fun X _ f n h => ⟨Nat.succ_le_of_lt (Finset.prod_pos fun x _ => (h x).1),
      fun x => home_of_dvd (h x).2 (Finset.dvd_prod_of_mem n (Finset.mem_univ x))⟩
  have circ : ∀ (k : ℕ+) (a : ZMod k), step^[k] ⟨k, a⟩ = ⟨k, a⟩ :=
    fun k a => (step_home k k a).2 dvd_rfl
  refine ⟨fun X _ f => ⟨fun h => ?_, fun ⟨n, hn, h⟩ x => ⟨n, hn, h x⟩⟩,
    fun X _ f n h => ⟨prod X _ f n h, ?_, fun x =>
      home_of_dvd (h x).2 (Finset.dvd_lcm (Finset.mem_univ x))⟩,
    ⟨?_, fun k => Nat.card_zmod k, circ, fun ⟨k, a⟩ => ⟨k, k.pos, circ k a⟩, step_nobody, ?_⟩,
    fun G _ _ => ?_⟩
  · obtain ⟨_⟩ := nonempty_fintype X
    choose n hn using h
    exact ⟨_, prod X ‹_› f n hn⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨x, -, hx⟩ := Finset.lcm_eq_zero_iff.1 h0
    exact absurd hx (Nat.one_le_iff_ne_zero.1 (h x).1)
  · exact Infinite.of_injective (fun k : ℕ+ => (⟨k, 0⟩ : Circles)) fun k l h => congrArg Sigma.fst h
  · rintro ⟨n, hn, h⟩
    exact step_nobody n hn 0 (h _)
  · have hc : Nat.card G ≥ 1 ∧ ∀ g : G, g ^ Nat.card G = 1 :=
      ⟨Nat.card_pos, fun g => pow_card_eq_one'⟩
    refine ⟨fun g => ⟨_, hc.1, hc.2 g⟩, ⟨_, hc⟩, fun _ n h => ⟨Nat.succ_le_of_lt (Finset.prod_pos fun g _ => (h g).1),
      fun g => ?_⟩, hc⟩
    obtain ⟨c, hd⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ g)
    rw [hd, pow_mul, (h g).2, one_pow]

end Arche.Developments.AlwaysAwake.Claim9
