import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Factors

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim6

/-!
Certificate for the claim `m6` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the problem "A friend goes
in first".

In a product the factor on the right acts first, so `s * swap a b` is the arrangement `s` after the
contents of the boxes `a` and `b` have been exchanged.
-/

open Equiv Finset Function

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc (s : Perm X) (x : X) : Finset X := {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles (s : Perm X) : Finset (Finset X) := univ.image (cyc s)

theorem mem_cyc (s : Perm X) (x y : X) : y ∈ cyc s x ↔ s.SameCycle x y := by simp [cyc]

omit [DecidableEq X] in
/-- The first return to `x` takes a positive number of steps. -/
theorem period_pos (s : Perm X) (x : X) : 0 < minimalPeriod s x :=
  minimalPeriod_pos_of_mem_periodicPts (s.injective.mem_periodicPts x)

/-- The points of the cycle through `x` are the first images of `x`. -/
theorem cyc_eq (s : Perm X) (x : X) :
    cyc s x = (range (minimalPeriod s x)).image fun i => s^[i] x := by
  ext y
  simp only [mem_cyc, mem_image, mem_range]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨i % minimalPeriod s x, Nat.mod_lt _ (period_pos s x), by
      rw [iterate_mod_minimalPeriod_eq, Perm.coe_pow]⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩

omit [Fintype X] [DecidableEq X] in
/-- Two of the first images of `x` are different. -/
theorem steps_inj (s : Perm X) (x : X) {i j : ℕ} (hi : i < minimalPeriod s x)
    (hj : j < minimalPeriod s x) (e : s^[i] x = s^[j] x) : i = j :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 e

/-- The length of the cycle through `x` is the number of steps until the first return to `x`. -/
theorem card_cyc (s : Perm X) (x : X) : #(cyc s x) = minimalPeriod s x := by
  rw [cyc_eq, card_image_of_injOn, card_range]
  exact fun i hi j hj e => steps_inj s x (mem_range.1 hi) (mem_range.1 hj) e

/-- If `t` does not lead out of the set `S`, a cycle that begins in `S` stays in `S`. -/
theorem card_cyc_le {t : Perm X} {S : Finset X} (hS : ∀ y ∈ S, t y ∈ S) {x : X} (hx : x ∈ S) :
    #(cyc t x) ≤ #S := by
  refine card_le_card ?_
  rw [cyc_eq]
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.1 hy
  exact Set.MapsTo.iterate (s := (S : Set X)) hS i hx

/-- A long cycle, of length `l` with `m < l`, is cut into two parts with `m` and `l - m` points. -/
theorem cut (s : Perm X) {m : ℕ} (hm : 1 ≤ m) (hX : Fintype.card X = 2 * m) (a : X)
    (ha : m < #(cyc s a)) (x : X) : #(cyc (s * swap a (s^[m] a)) x) ≤ m := by
  set b := s^[m] a with hb
  set t := s * swap a b with ht
  have hl : m < minimalPeriod s a := card_cyc s a ▸ ha
  have ta : t a = s b := by rw [ht, Perm.mul_apply, swap_apply_left]
  have tb : t b = s a := by rw [ht, Perm.mul_apply, swap_apply_right]
  have ty : ∀ y, y ≠ a → y ≠ b → t y = s y := fun y h1 h2 => by
    rw [ht, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hC : ∀ y, s y ∈ cyc s a ↔ y ∈ cyc s a := fun y => by
    rw [mem_cyc, mem_cyc, Perm.sameCycle_apply_right]
  have haC : a ∈ cyc s a := (mem_cyc _ _ _).2 (Perm.SameCycle.refl _ _)
  -- the part with `m` points: the points after `a`, up to `b`
  let A := (range m).image fun i => s^[i + 1] a
  have memA : ∀ y, y ∈ A ↔ ∃ i < m, s^[i + 1] a = y := fun y => by simp [A]
  have cardA : #A = m := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    have := steps_inj s a (by omega) (by omega) e
    omega
  have hAC : A ⊆ cyc s a := fun y hy => by
    obtain ⟨i, _, rfl⟩ := (memA y).1 hy
    exact (mem_cyc _ _ _).2 ⟨(i + 1 : ℕ), by rw [zpow_natCast, Perm.coe_pow]⟩
  have hbA : b ∈ A := (memA b).2 ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hm]⟩
  have back : ∀ y, s y ∈ A → y = a ∨ (y ∈ A ∧ y ≠ b) := fun y hy => by
    obtain ⟨i, hi, e⟩ := (memA _).1 hy
    rw [iterate_succ_apply'] at e
    have e := s.injective e
    cases i with
    | zero => exact Or.inl e.symm
    | succ i =>
      refine Or.inr ⟨(memA _).2 ⟨i, by omega, e⟩, fun h => ?_⟩
      have := steps_inj s a (by omega) hl (e.trans h)
      omega
  have haA : a ∉ A := fun h => by
    obtain ⟨i, hi, e⟩ := (memA _).1 h
    have := steps_inj s a (i := i + 1) (j := 0) (by omega) (by omega) e
    omega
  by_cases hx : x ∈ cyc s a
  · by_cases hxA : x ∈ A
    · refine (card_cyc_le (S := A) (fun y hy => ?_) hxA).trans cardA.le
      by_cases hyb : y = b
      · rw [hyb, tb]
        exact (memA _).2 ⟨0, by omega, rfl⟩
      · rw [ty y (fun h => haA (h ▸ hy)) hyb]
        obtain ⟨i, hi, rfl⟩ := (memA _).1 hy
        refine (memA _).2 ⟨i + 1, ?_, iterate_succ_apply' s _ _⟩
        by_contra h
        exact hyb (by rw [hb, show i + 1 = m by omega])
    · refine (card_cyc_le (S := cyc s a \ A) (fun y hy => ?_) (mem_sdiff.2 ⟨hx, hxA⟩)).trans ?_
      · obtain ⟨hy, hyA⟩ := mem_sdiff.1 hy
        rw [mem_sdiff]
        by_cases hya : y = a
        · rw [hya, ta, hC]
          refine ⟨hAC hbA, fun h => ?_⟩
          rcases back b h with h | h
          · exact haA (h ▸ hbA)
          · exact h.2 rfl
        · rw [ty y hya (fun h => hyA (h ▸ hbA)), hC]
          refine ⟨hy, fun h => ?_⟩
          rcases back y h with h | h
          · exact hya h
          · exact hyA h.1
      · rw [card_sdiff_of_subset hAC, cardA]
        have := card_le_univ (cyc s a)
        omega
  · refine (card_cyc_le (S := (cyc s a)ᶜ) (fun y hy => ?_) (mem_compl.2 hx)).trans ?_
    · have hy := mem_compl.1 hy
      rw [ty y (fun h => hy (h ▸ haC)) (fun h => hy (h ▸ hAC hbA)), mem_compl, hC]
      exact hy
    · rw [card_compl]
      omega

/-- The claim `m6`. -/
theorem certificate (m : ℕ) (hm : 1 ≤ m) (hX : Fintype.card X = 2 * m) (s : Perm X) :
    ∃ a b : X, ∀ C ∈ cycles (s * swap a b), #C ≤ m := by
  by_cases h : ∃ a, m < #(cyc s a)
  · obtain ⟨a, ha⟩ := h
    refine ⟨a, s^[m] a, fun C hC => ?_⟩
    obtain ⟨x, _, rfl⟩ := mem_image.1 hC
    exact cut s hm hX a ha x
  · obtain ⟨a⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
    refine ⟨a, a, fun C hC => ?_⟩
    obtain ⟨x, _, rfl⟩ := mem_image.1 hC
    rw [swap_self, ← Perm.one_def, mul_one]
    exact not_lt.1 fun hx => h ⟨x, hx⟩

end Arche.Developments.HundredBoxes.Claim6
