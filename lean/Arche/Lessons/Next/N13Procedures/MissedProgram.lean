import Arche.Lessons.Next.N13Procedures.Scanner

/-! From a program that lists only safe programs, a safe one that is not on its list is computed. -/
namespace Arche.Lessons.Next.N13Procedures.MissedProgram
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Together
open Scanner (Safe)

/-- `D e` is the set of all `x` for which `φ e x` is defined. -/
def D (e : ℕ) : Set ℕ := {x | (φ e x).Dom}

/-- The sets `D e` are the listable sets. -/
theorem listable_iff (L : Set ℕ) : ListSet L ↔ ∃ e, D e = L := by
  refine (listable _).1.trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, H⟩
    obtain ⟨e, rfl⟩ := indexOfPart hg
    exact ⟨e, Set.ext fun x => (H x).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨φ e, universal.comp (Computable.const e) Computable.id, fun _ => Iff.rfl⟩

/-- Step 1, part (a): `h e = r (q e)`, where `r m` gives `0` when `φ m m` has stopped, and
`φ (q e) x = φ e (r x)`. -/
theorem missed : ∃ h : ℕ → ℕ, Computable h ∧
    ∀ e, D e ⊆ {n | Safe n} → Safe (h e) ∧ h e ∉ D e := by
  obtain ⟨r, hr, yes, no⟩ := Programs.completing 0
  obtain ⟨q, hq, Q⟩ := specializeInput (g := fun e x => φ e (r x))
    (universal.comp fst (hr.comp snd))
  refine ⟨fun e => r (q e), hr.comp hq, fun e sub => ?_⟩
  -- With `m = q e`: `φ m m` is defined if and only if `r m ∈ D e`.
  have asks : K (q e) ↔ r (q e) ∈ D e := by
    change (φ (q e) (q e)).Dom ↔ (φ e (r (q e))).Dom
    rw [Q]
  have undefined : ¬ K (q e) := fun hm => by
    have safe : Safe (r (q e)) := sub (asks.mp hm)
    exact safe ⟨0, yes _ hm 0⟩
  refine ⟨?_, mt asks.mpr undefined⟩
  rintro ⟨x, hx⟩
  rw [no _ undefined x] at hx
  exact Part.some_ne_none 0 hx.symm

/-- Step 2: a program that first tests whether its input is `n`, and otherwise does what the program
`e` does. -/
theorem one_more : ∃ u : ℕ → ℕ → ℕ, Computable₂ u ∧ ∀ e n, D (u e n) = D e ∪ {n} := by
  have test : Computable fun p : ℕ × ℕ => decide (p.2 = p.1.unpair.2) :=
    Primrec.eq.decide.to_comp.comp snd (snd.comp (unpair.comp fst))
  obtain ⟨s, hs, H⟩ := specializeInput
    (g := fun p x => cond (decide (x = p.unpair.2)) (Part.some 0) (φ p.unpair.1 x))
    (Partrec.cond test (Computable.const 0).partrec
      (universal.comp (fst.comp (unpair.comp fst)) snd))
  refine ⟨fun e n => s (Nat.pair e n), hs.comp Primrec₂.natPair.to_comp, fun e n => ?_⟩
  ext x
  change (φ (s (Nat.pair e n)) x).Dom ↔ (φ e x).Dom ∨ x = n
  rw [H, Nat.unpair_pair]
  by_cases hx : x = n <;> simp [hx]

/-- Step 2: the numbers `e₀ = e` and `eₖ₊₁ = u (eₖ, h eₖ)`. -/
def stage (h : ℕ → ℕ) (u : ℕ → ℕ → ℕ) (e : ℕ) : ℕ → ℕ
  | 0 => e
  | k + 1 => u (stage h u e k) (h (stage h u e k))

/-- The numbers `eₖ` are computed from `e` and `k`. -/
theorem stage_computable {h : ℕ → ℕ} {u : ℕ → ℕ → ℕ} (hh : Computable h) (hu : Computable₂ u) :
    Computable₂ (stage h u) := by
  have last : Computable fun p : (ℕ × ℕ) × ℕ × ℕ => p.2.2 := snd.comp snd
  have step : Computable₂ fun (_ : ℕ × ℕ) (p : ℕ × ℕ) => u p.2 (h p.2) :=
    Computable₂.comp hu last (hh.comp last)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun p : ℕ × ℕ => p.1)
    snd fst step).of_eq ?_
  rintro ⟨e, k⟩
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun i => u i (h i)) ih

section
variable {h : ℕ → ℕ} {u : ℕ → ℕ → ℕ} (H : ∀ e, D e ⊆ {n | Safe n} → Safe (h e) ∧ h e ∉ D e)
  (U : ∀ e n, D (u e n) = D e ∪ {n})
include U

/-- `D eₖ` consists of the members of `D e` and of `h₁, …, hₖ`, where `hⱼ₊₁ = h eⱼ`. -/
theorem stage_domain (e k : ℕ) :
    D (stage h u e k) = D e ∪ {n | ∃ j < k, h (stage h u e j) = n} := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    rw [stage, U]
    ext n
    simp only [ih, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ((hn | ⟨j, hj, hn⟩) | hn)
      · exact Or.inl hn
      · exact Or.inr ⟨j, Or.inl hj, hn⟩
      · exact Or.inr ⟨k, Or.inr rfl, hn.symm⟩
    · rintro (hn | ⟨j, hj | rfl, hn⟩)
      · exact Or.inl (Or.inl hn)
      · exact Or.inl (Or.inr ⟨j, hj, hn⟩)
      · exact Or.inr hn.symm

include H

/-- By induction `D eₖ` contains only safe numbers. -/
theorem stage_safe {e : ℕ} (sub : D e ⊆ {n | Safe n}) (k : ℕ) :
    D (stage h u e k) ⊆ {n | Safe n} := by
  induction k with
  | zero => exact sub
  | succ k ih =>
    rw [stage, U]
    rintro n (hn | rfl)
    · exact ih hn
    · exact (H _ ih).1

/-- Step 2, part (b): each `hₖ₊₁` is safe and lies neither in `D e` nor among `h₁, …, hₖ`. -/
theorem next_is_new {e : ℕ} (sub : D e ⊆ {n | Safe n}) (k : ℕ) :
    Safe (h (stage h u e k)) ∧ h (stage h u e k) ∉ D e ∧
      ∀ j < k, h (stage h u e j) ≠ h (stage h u e k) := by
  obtain ⟨safe, new⟩ := H _ (stage_safe H U sub k)
  rw [stage_domain U] at new
  exact ⟨safe, fun hn => new (Or.inl hn), fun j hj eq => new (Or.inr ⟨j, hj, eq⟩)⟩

end

/-- x.logic.procedures.missed-program.solution. The sets `D e` are the listable sets. There is a
total computable `h` as in (a). For (b), `h` and a computable `u` with `D (u e n) = D e ∪ {n}` give
the numbers `E e 0 = e` and `E e (k + 1) = u (E e k) (h (E e k))`, and `hₖ₊₁ = h (E e k)` is a
computable function of `e` and `k`. If `D e` contains only safe numbers, all `hₖ₊₁` are safe,
different, and outside `D e`. The last part is the remark: a listable set of safe numbers misses
infinitely many safe numbers. -/
theorem missed_program :
    (∀ L : Set ℕ, ListSet L ↔ ∃ e, {x | (φ e x).Dom} = L) ∧
    (∃ h : ℕ → ℕ, Computable h ∧
      (∀ e, (∀ n, (φ e n).Dom → Safe n) → Safe (h e) ∧ ¬ (φ e (h e)).Dom) ∧
      ∃ (u : ℕ → ℕ → ℕ) (E : ℕ → ℕ → ℕ), Computable₂ u ∧
        (∀ e n, {x | (φ (u e n) x).Dom} = {x | (φ e x).Dom} ∪ {n}) ∧
        (∀ e, E e 0 = e) ∧ (∀ e k, E e (k + 1) = u (E e k) (h (E e k))) ∧
        (Computable₂ fun e k => h (E e k)) ∧
        ∀ e, (∀ n, (φ e n).Dom → Safe n) →
          (∀ k, Safe (h (E e k)) ∧ ¬ (φ e (h (E e k))).Dom) ∧
          Function.Injective fun k => h (E e k)) ∧
    ∀ L : Set ℕ, ListSet L → L ⊆ {n | Safe n} → {n | Safe n ∧ n ∉ L}.Infinite := by
  obtain ⟨h, hh, H⟩ := missed
  obtain ⟨u, hu, U⟩ := one_more
  have different : ∀ e, D e ⊆ {n | Safe n} → Function.Injective fun k => h (stage h u e k) := by
    intro e sub i j eq
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact ((next_is_new H U sub j).2.2 i lt eq).elim
    · exact eq'
    · exact ((next_is_new H U sub i).2.2 j gt eq.symm).elim
  refine ⟨listable_iff, ⟨h, hh, H, u, stage h u, hu, U, fun _ => rfl, fun _ _ => rfl,
    hh.comp (stage_computable hh hu), fun e sub => ⟨fun k => ?_, different e sub⟩⟩, ?_⟩
  · exact ⟨(next_is_new H U sub k).1, (next_is_new H U sub k).2.1⟩
  · intro L hL sub
    obtain ⟨e, rfl⟩ := (listable_iff L).mp hL
    exact Set.infinite_of_injective_forall_mem (different e sub)
      fun k => ⟨(next_is_new H U sub k).1, (next_is_new H U sub k).2.1⟩

end Arche.Lessons.Next.N13Procedures.MissedProgram
