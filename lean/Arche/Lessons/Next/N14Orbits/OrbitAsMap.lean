import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Bounds.Basic
import Arche.Lessons.Next.N14Orbits.TailAndCycle

/-! An orbit is a map from the clock (`top.orbits.orbit-as-map`). -/

namespace Arche.Lessons.Next.N14Orbits.OrbitAsMap

open Function Arche.Lessons.Next.N14Orbits.Shared
  Arche.Lessons.Next.N14Orbits.TailAndCycle

variable {X : Type*} {T : X → X} {x : X} {p : ℕ}

/-- `p` is the least period of `x`: the least `n ≥ 1` with `T^n(x) = x`. -/
def LeastPeriod (T : X → X) (x : X) (p : ℕ) : Prop := IsLeast {n | 1 ≤ n ∧ T^[n] x = x} p

/-- What step 3 takes from `top.orbits.tail-and-cycle`: a point of least period `p` has no tail,
and its cycle has the length `p`. -/
theorem LeastPeriod.tailCycle (h : LeastPeriod T x p) : TailCycle T x 0 p := by
  obtain ⟨t, p', h'⟩ := exists_tailCycle ⟨0, p, h.1.1, h.1.2.symm⟩
  obtain rfl := ((return_iff h' h.1.1).1 h.1.2).1
  obtain rfl := (least_period h').unique h
  exact h'

/-- Step 1. The maps of systems out of counting are the orbits. -/
theorem step1 (T : X → X) (x : X) (h : ℕ → X) :
    (Semiconj h (· + 1) T ∧ h 0 = x) ↔ ∀ n, h n = T^[n] x := by
  constructor
  · rintro ⟨hs, h0⟩ n
    induction n with
    | zero => exact h0
    | succ n ih => rw [iterate_succ_apply', ← ih]; exact hs n
  · intro hf
    exact ⟨fun n => by change h (n + 1) = T (h n); rw [hf, hf, iterate_succ_apply'], hf 0⟩

/-- Step 2, first half. A map of systems out of the cycle is `n mod p ↦ T^n(x)`. -/
theorem step2_values {h : ZMod p → X} (hs : Semiconj h (· + 1) T) (h0 : h 0 = x) (n : ℕ) :
    h (n : ZMod p) = T^[n] x := by
  refine (step1 T x fun n => h (n : ZMod p)).1 ⟨fun n => ?_, by simpa using h0⟩ n
  change h ((n + 1 : ℕ) : ZMod p) = T (h n)
  rw [Nat.cast_succ]
  exact hs n

theorem step2_return {h : ZMod p → X} (hs : Semiconj h (· + 1) T) (h0 : h 0 = x) :
    T^[p] x = x := by
  rw [← step2_values hs h0 p, ZMod.natCast_self, h0]

/-- Step 2, second half. If `T^p(x) = x`, then `n mod p ↦ T^n(x)` is defined and respects the
steps. -/
theorem step2_exists (hp : 1 ≤ p) (hx : T^[p] x = x) :
    ∃ h : ZMod p → X, Semiconj h (· + 1) T ∧ h 0 = x := by
  have : NeZero p := ⟨by omega⟩
  have hwell : ∀ n : ℕ, T^[(n : ZMod p).val] x = T^[n] x := fun n => by
    rw [ZMod.val_natCast]; exact IsPeriodicPt.iterate_mod_apply (f := T) hx n
  refine ⟨fun k => T^[k.val] x, fun k => ?_, by simp⟩
  have h1 := hwell (k.val + 1)
  rw [Nat.cast_succ, ZMod.natCast_zmod_val, iterate_succ_apply'] at h1
  exact h1

theorem step2_unique (hp : 1 ≤ p) {h h' : ZMod p → X} (hs : Semiconj h (· + 1) T) (h0 : h 0 = x)
    (hs' : Semiconj h' (· + 1) T) (h0' : h' 0 = x) : h = h' := by
  have : NeZero p := ⟨by omega⟩
  funext k
  rw [← ZMod.natCast_zmod_val k, step2_values hs h0, step2_values hs' h0']

/-- Step 3. The map is injective exactly if `p` is the least period. -/
theorem step3 (hp : 1 ≤ p) {h : ZMod p → X} (hs : Semiconj h (· + 1) T) (h0 : h 0 = x) :
    Injective h ↔ LeastPeriod T x p := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · -- a smaller period `m` shows the point `x` twice
    refine fun hi => ⟨⟨hp, step2_return hs h0⟩, fun m hm => ?_⟩
    have h1 : h (m : ZMod p) = h 0 := by rw [step2_values hs h0, h0]; exact hm.2
    exact Nat.le_of_dvd hm.1 ((ZMod.natCast_eq_zero_iff m p).1 (hi h1))
  · intro hl
    have key : ∀ a b : ZMod p, a.val < b.val → h a ≠ h b := fun a b hab he => by
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, step2_values hs h0,
        step2_values hs h0] at he
      have h1 := Nat.le_of_dvd (by omega) ((hl.tailCycle.2 _ _ hab).1 he).2
      have := ZMod.val_lt b
      omega
    intro a b he
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · exact absurd he (key a b hab)
    · exact ZMod.val_injective p hab
    · exact absurd he.symm (key b a hab)

/-- `top.orbits.orbit-as-map.proof`: for each point there is exactly one map of systems out of
counting, and it is the orbit; the maps out of the cycle of length `p` belong to the points with
`T^p(x) = x`, one to one; such a map is injective exactly if `p` is the least period. -/
theorem orbit_as_map (T : X → X) :
    (∀ x, (∃! h : ℕ → X, Semiconj h (· + 1) T ∧ h 0 = x) ∧
      ∀ h : ℕ → X, Semiconj h (· + 1) T ∧ h 0 = x → ∀ n, h n = T^[n] x) ∧
    ∀ p : ℕ, 1 ≤ p →
      (∀ x, T^[p] x = x → ∃! h : ZMod p → X, Semiconj h (· + 1) T ∧ h 0 = x) ∧
      (∀ h : ZMod p → X, Semiconj h (· + 1) T → ∃! x, T^[p] x = x ∧ h 0 = x) ∧
      ∀ x, T^[p] x = x → ∀ h : ZMod p → X, Semiconj h (· + 1) T → h 0 = x →
        (Injective h ↔ LeastPeriod T x p) := by
  refine ⟨fun x => ⟨⟨fun n => T^[n] x, (step1 T x _).2 fun _ => rfl, fun h hh => ?_⟩,
    fun h hh => (step1 T x h).1 hh⟩, fun p hp => ⟨fun x hx => ?_, fun h hs => ?_, ?_⟩⟩
  · exact funext ((step1 T x h).1 hh)
  · obtain ⟨h, hs, h0⟩ := step2_exists hp hx
    exact ⟨h, ⟨hs, h0⟩, fun h' hh' => step2_unique hp hh'.1 hh'.2 hs h0⟩
  · exact ⟨h 0, ⟨step2_return hs rfl, rfl⟩, fun y hy => hy.2.symm⟩
  · exact fun x _ h hs h0 => step3 hp hs h0

end Arche.Lessons.Next.N14Orbits.OrbitAsMap
