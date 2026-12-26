import Arche.Lessons.Next.N13Procedures.Exceptions

namespace Arche.Lessons.Next.N13Procedures.InOrder
open Arche.Lessons.Undecidable.Halting
open Reducible Exceptions

/-- The list of Step 1: go to `n+1` if it belongs to the set, and stay otherwise. -/
def walk (c : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => cond (c (n + 1)) (n + 1) (walk c a n)

theorem walk_computable {c : ℕ → Bool} (hc : Computable c) (a : ℕ) : Computable (walk c a) := by
  have hs : Computable fun p : ℕ × (ℕ × ℕ) => p.2.1 + 1 :=
    Computable.succ.comp (Computable.fst.comp Computable.snd)
  have h := Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ : ℕ => a)
    (h := fun _ p => cond (c (p.1 + 1)) (p.1 + 1) p.2) Computable.id (Computable.const a)
    ((hc.comp hs).cond hs (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk]; rw [← ih]

/-- Step 1: a decidable set with an element is listed in order. -/
theorem list_of_dec {S : Set ℕ} (hne : S.Nonempty) (h : DecSet S) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, f n ≤ f (n + 1)) ∧ Set.range f = S := by
  classical
  obtain ⟨c, hc, H⟩ := decSet_iff.mp h
  -- `a` is the least element
  obtain ⟨a, ha, hmin⟩ : ∃ a ∈ S, ∀ s ∈ S, a ≤ s :=
    ⟨Nat.find hne, Nat.find_spec hne, fun s hs => Nat.find_min' hne hs⟩
  have hin : ∀ n, n + 1 ∈ S → walk c a (n + 1) = n + 1 := fun n hn => by
    simp [walk, (H _).mp hn]
  have hout : ∀ n, n + 1 ∉ S → walk c a (n + 1) = walk c a n := fun n hn => by
    have : c (n + 1) = false := by simpa [H] using hn
    simp [walk, this]
  refine ⟨walk c a, walk_computable hc a, ?_, ?_⟩
  · have hmax : ∀ n, walk c a n ≤ max a n := by
      intro n
      induction n with
      | zero => exact le_max_left _ _
      | succ n ih =>
        by_cases hn : n + 1 ∈ S
        · rw [hin n hn]; exact le_max_right _ _
        · rw [hout n hn]; exact ih.trans (max_le_max le_rfl n.le_succ)
    intro n
    by_cases hn : n + 1 ∈ S
    · rw [hin n hn]
      exact (hmax n).trans (max_le (hmin _ hn) n.le_succ)
    · exact (hout n hn).ge
  · ext s
    constructor
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact ha
      | succ n ih =>
        by_cases hn : n + 1 ∈ S
        · rw [hin n hn]; exact hn
        · rw [hout n hn]; exact ih
    · intro hs
      cases s with
      | zero => exact ⟨0, Nat.le_zero.mp (hmin 0 hs)⟩
      | succ s => exact ⟨s + 1, hin s hs⟩

/-- Step 2: wait until the list has passed the number. -/
theorem dec_of_list {S : Set ℕ} {f : ℕ → ℕ} (hf : Computable f) (hstep : ∀ n, f n ≤ f (n + 1))
    (hr : Set.range f = S) : DecSet S := by
  by_cases hfin : S.Finite
  · exact finite_set hfin
  have ex : ∀ x, ∃ n, x ≤ f n := by
    intro x
    by_contra hno
    push Not at hno
    refine hfin ((Set.finite_Iio x).subset ?_)
    rw [← hr]
    rintro _ ⟨n, rfl⟩
    exact hno n
  have hP : ComputablePred fun p : ℕ × ℕ => p.1 ≤ f p.2 :=
    (Primrec.nat_le.decide.to_comp.comp Computable.fst (hf.comp Computable.snd)).computablePred
  have hfind : Computable fun x => Nat.find (ex x) := Computable.find (P := fun x n => x ≤ f n) hP ex
  refine decSet_iff.mpr ⟨fun x => decide (f (Nat.find (ex x)) = x),
    Primrec.eq.decide.to_comp.comp (hf.comp hfind) Computable.id, fun x => ?_⟩
  rw [decide_eq_true_iff]
  constructor
  · intro hx
    by_contra hne
    have hgt : x < f (Nat.find (ex x)) := lt_of_le_of_ne (Nat.find_spec (ex x)) (Ne.symm hne)
    rw [← hr] at hx
    obtain ⟨k, hk⟩ := hx
    rcases lt_or_ge k (Nat.find (ex x)) with hlt | hge
    · -- the earlier values are smaller than `x`
      exact Nat.find_min (ex x) hlt hk.ge
    · -- the later values are greater than `x`
      have : f (Nat.find (ex x)) ≤ f k := monotone_nat_of_le_succ hstep hge
      omega
  · intro hx
    rw [← hr]
    exact ⟨_, hx⟩

/-- logic.procedures.in-order.proof. A nonempty set is decidable exactly if it is the set of values
of a total computable function that never goes down. -/
theorem in_order (S : Set ℕ) (hne : S.Nonempty) :
    DecSet S ↔ ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, f n ≤ f (n + 1)) ∧ Set.range f = S :=
  ⟨list_of_dec hne, fun ⟨_, hf, hstep, hr⟩ => dec_of_list hf hstep hr⟩

end Arche.Lessons.Next.N13Procedures.InOrder
