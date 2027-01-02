import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.TailAndCycle

/-! When there are no tails (`top.orbits.no-tail`). -/

namespace Arche.Lessons.Next.N14Orbits.NoTail

open Arche.Lessons.Next.N14Orbits.TailAndCycle

variable {X : Type*} {T : X → X}

/-- Step 1: the common steps of an equation between two times can be cancelled. -/
theorem step1 (hT : Function.Injective T) {x : X} {i n : ℕ} (h : T^[i] x = T^[i + n] x) :
    x = T^[n] x := by
  have hi : Function.Injective T^[i] := by
    induction i with
    | zero => exact Function.injective_id
    | succ i ih =>
      rw [Function.iterate_succ']
      refine hT.comp (ih ?_)
      rw [Nat.add_right_comm, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact hT h
  rw [Function.iterate_add_apply] at h
  exact hi h

/-- Part (a). -/
theorem periodic_of_eventually (hT : Function.Injective T) {x : X}
    (h : EventuallyPeriodic T x) : Periodic T x := by
  obtain ⟨i, n, hn, e⟩ := h
  refine ⟨n, hn, (step1 hT (i := i) ?_).symm⟩
  rw [Nat.add_comm, Function.iterate_add_apply, e]

/-- If `n` steps lead back to `x`, so do `m * n` steps. -/
theorem return_mul {x : X} {n : ℕ} (h : T^[n] x = x) (m : ℕ) : T^[m * n] x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

/-- Step 2, part (b). -/
theorem step2 (h : ∀ x, Periodic T x) : Function.Bijective T := by
  constructor
  · intro x y hxy
    obtain ⟨m, hm, ex⟩ := h x
    obtain ⟨n, hn, ey⟩ := h y
    have hx : T^[m * n] x = x := by rw [Nat.mul_comm]; exact return_mul ex n
    have hy : T^[m * n] y = y := return_mul ey m
    have hpos : 1 ≤ m * n := Nat.mul_pos hm hn
    obtain ⟨l, hl⟩ : ∃ l, m * n = l + 1 := ⟨m * n - 1, by omega⟩
    have e : T^[m * n] x = T^[m * n] y := by
      rw [hl, Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]
    rw [← hx, e, hy]
  · intro x
    obtain ⟨n, hn, e⟩ := h x
    refine ⟨T^[n - 1] x, ?_⟩
    rw [← Function.iterate_succ_apply' T (n - 1) x, show (n - 1).succ = n by omega, e]

/-- Step 3, first half: on a finite set injective and surjective are the same, by counting the
points of the image. -/
theorem injective_iff_surjective [Finite X] : Function.Injective T ↔ Function.Surjective T := by
  constructor
  · intro hT
    have hcard : (T '' Set.univ).ncard = (Set.univ : Set X).ncard := hT.injOn.ncard_image
    have himg : T '' Set.univ = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hcard.ge Set.finite_univ
    intro y
    obtain ⟨x, -, e⟩ : y ∈ T '' Set.univ := by rw [himg]; exact Set.mem_univ y
    exact ⟨x, e⟩
  · intro hs
    by_contra hT
    have hlt : (T '' Set.univ).ncard < (Set.univ : Set X).ncard := by
      refine lt_of_le_of_ne (Set.ncard_image_le Set.finite_univ) fun e => hT ?_
      exact Set.injOn_univ.1 (Set.injOn_of_ncard_image_eq e Set.finite_univ)
    rw [Set.image_univ, hs.range_eq] at hlt
    exact lt_irrefl _ hlt

/-- `top.orbits.no-tail.proof`. (a) Under an injective map every eventually periodic point is
periodic. (b) If every point is periodic, the map is bijective. (c) On a finite set, injective,
surjective and "every point is periodic" are equivalent. -/
theorem no_tail (T : X → X) :
    (Function.Injective T → ∀ x, EventuallyPeriodic T x → Periodic T x) ∧
    ((∀ x, Periodic T x) → Function.Bijective T) ∧
    (Finite X → (Function.Injective T ↔ Function.Surjective T) ∧
      (Function.Injective T ↔ ∀ x, Periodic T x)) := by
  refine ⟨fun hT x => periodic_of_eventually hT, step2, fun _ => ⟨injective_iff_surjective, ?_⟩⟩
  refine ⟨fun hT x => periodic_of_eventually hT ?_, fun h => (step2 h).1⟩
  obtain ⟨t, p, h, -⟩ := (tail_and_cycle T).2.2.2 inferInstance x
  exact ((tail_and_cycle T).2.2.1 x).2 ⟨t, p, h⟩

/-- The first remark: `n ↦ n + 1` on the integers is bijective and has no periodic point. -/
theorem remark_int : Function.Bijective (fun n : ℤ => n + 1) ∧
    ∀ x, ¬ Periodic (fun n : ℤ => n + 1) x := by
  refine ⟨⟨fun a b h => by simpa using h, fun b => ⟨b - 1, by simp⟩⟩, ?_⟩
  rintro x ⟨n, hn, e⟩
  have key : ∀ n : ℕ, (fun n : ℤ => n + 1)^[n] x = x + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  rw [key] at e
  omega

/-- The second remark: `n ↦ n + 1` on the natural numbers is injective and not surjective. -/
theorem remark_nat : Function.Injective (fun n : ℕ => n + 1) ∧
    ¬ Function.Surjective (fun n : ℕ => n + 1) :=
  ⟨fun a b h => by simpa using h, fun h => by obtain ⟨a, ha⟩ := h 0; simp at ha⟩

end Arche.Lessons.Next.N14Orbits.NoTail
