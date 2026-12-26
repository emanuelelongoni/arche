import Arche.Lessons.Undecidable.Inseparable

namespace Arche.Lessons.Astra.LogicProceduresComputation1.Order

open Computable Arche.Lessons.Undecidable.Universal Arche.Lessons.Undecidable.Inseparable

private theorem finiteDecidable (S : Set ℕ) (h : S.Finite) : ComputablePred (· ∈ S) := by
  classical
  induction S, h using Set.Finite.induction_on with
  | empty => exact ComputablePred.computable_iff.mpr ⟨_, Computable.const false, by simp⟩
  | @insert a S _ _ ih =>
    apply Computable.computablePred
    exact (Primrec.or.to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const a)) ih.decide).of_eq
      fun n => by simp

/-- A nonempty set is decidable exactly when its elements can be listed in
nondecreasing order. For an infinite range the search stops at the first
entry that reaches or passes the input. -/
theorem in_order (S : Set ℕ) (hne : S.Nonempty) :
    ComputablePred (· ∈ S) ↔
      ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, f n ≤ f (n+1)) ∧ Set.range f = S := by
  classical
  constructor
  · intro h
    let a := Nat.find hne
    have ha : a ∈ S := Nat.find_spec hne
    have hmin (n : ℕ) (hn : n ∈ S) : a ≤ n := Nat.find_min' hne hn
    let f (n : ℕ) := Nat.rec (motive := fun _ => ℕ) a
      (fun i z => if i+1 ∈ S then i+1 else z) n
    have hf : Computable f := by
      apply Computable.nat_rec (h := fun _ p => if p.1+1 ∈ S then p.1+1 else p.2)
        Computable.id (Computable.const a)
      have hs : Computable (fun p : ℕ × ℕ × ℕ => p.2.1 + 1) :=
        Computable.succ.comp (fst.comp snd)
      exact (Computable.cond (h.decide.comp hs) hs (snd.comp snd)).of_eq
        fun p => by simp
    have hz : f 0 = a := rfl
    have hs (n : ℕ) : f (n+1) = if n+1 ∈ S then n+1 else f n := rfl
    have inv (n : ℕ) : f n ∈ S ∧ f n ≤ max a n := by
      induction n with
      | zero => rw [hz]; exact ⟨ha, le_max_left _ _⟩
      | succ n ih =>
        rw [hs]
        split
        · exact ⟨by assumption, le_max_right _ _⟩
        · exact ⟨ih.1, ih.2.trans (max_le_max_left _ (Nat.le_succ _))⟩
    refine ⟨f, hf, fun n => ?_, Set.Subset.antisymm ?_ ?_⟩
    · rw [hs]
      split
      · exact (inv n).2.trans (max_le (hmin _ (by assumption)) (Nat.le_succ _))
      · exact le_rfl
    · rintro _ ⟨n,rfl⟩
      exact (inv n).1
    · intro n hn
      refine ⟨n, ?_⟩
      cases n with
      | zero => rw [hz]; exact Nat.eq_zero_of_le_zero (hmin 0 hn)
      | succ n => rw [hs, ite_eq_left hn]
  · rintro ⟨f, hf, hm, rfl⟩
    rcases (Set.range f).finite_or_infinite with h | h
    · exact finiteDecidable _ h
    have ex (x : ℕ) : ∃ n, x ≤ f n := by
      obtain ⟨_, ⟨n,rfl⟩, hn⟩ := h.exists_gt x
      exact ⟨n, hn.le⟩
    have ht := Computable.find (P := fun x n => x ≤ f n)
      (Primrec.nat_le.decide.to_comp.comp fst (hf.comp snd)).computablePred ex
    have hc : ComputablePred (fun x => f (Nat.find (ex x)) = x) :=
      (Primrec.eq.decide.to_comp.comp (hf.comp ht) Computable.id).computablePred
    apply hc.of_eq
    intro x
    refine ⟨fun h => ⟨_, h⟩, ?_⟩
    rintro ⟨n,hn⟩
    have hle := Nat.find_min' (ex x) (show x ≤ f n from hn.ge)
    exact le_antisymm ((monotone_nat_of_le_succ hm hle).trans hn.le) (Nat.find_spec (ex x))

def psi (x : ℕ) : Part ℕ := (φ x x).map Nat.succ

def theta (x : ℕ) : Part ℕ := (φ x x).bind fun y =>
  cond (decide (y = 0)) (Part.some 1)
    (cond (decide (y = 1)) (Part.some 0) Part.none)

def completion (g : ℕ →. ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ x y, y ∈ g x → f x = y

/-- The diagonal successor has no total computable extension. Even a
partial Boolean-valued function can prevent every such extension. -/
theorem no_completion :
    (Partrec psi ∧ ¬ completion psi) ∧
    (Partrec theta ∧ (∀ x y, y ∈ theta x ↔
      (0 ∈ φ x x ∧ y = 1) ∨ (1 ∈ φ x x ∧ y = 0)) ∧ ¬ completion theta) := by
  have hd := universal.comp Computable.id Computable.id
  have spec (x y : ℕ) : y ∈ theta x ↔ (0 ∈ φ x x ∧ y = 1) ∨ (1 ∈ φ x x ∧ y = 0) := by
    rw [theta, Part.mem_bind_iff]
    constructor
    · rintro ⟨z, hz, hy⟩
      by_cases h0 : z = 0
      · subst z; exact Or.inl ⟨hz, by simpa using hy⟩
      by_cases h1 : z = 1
      · subst z; exact Or.inr ⟨hz, by simpa using hy⟩
      simp [h0,h1] at hy
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨0,h,by simp⟩
      · exact ⟨1,h,by simp⟩
  refine ⟨⟨hd.map (Computable.succ.comp snd).to₂, ?_⟩, ?_, spec, ?_⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨e,he⟩ := indexOfPart hf.partrec
    have hee : φ e e = Part.some (f e) := congrFun he e
    exact Nat.ne_of_lt (Nat.lt_succ_self (f e)) (h e _ (by simp [psi,hee]))
  · have hc : Partrec (fun y : ℕ => cond (decide (y = 0)) (Part.some 1)
        (cond (decide (y = 1)) (Part.some 0) Part.none)) :=
      Partrec.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0))
        (Computable.const 1).partrec
        (Partrec.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 1))
          (Computable.const 0).partrec Partrec.none)
    exact hd.bind (hc.comp snd).to₂
  · rintro ⟨f,hf,h⟩
    refine inseparable.2.2.2 ⟨{x | f x = 1},
      (Primrec.eq.decide.to_comp.comp hf (Computable.const 1)).computablePred,
      fun x hx => h x 1 ((spec x 1).mpr (Or.inl ⟨hx,rfl⟩)), Set.disjoint_left.mpr ?_⟩
    intro x hx h1
    exact Nat.zero_ne_one ((h x 0 ((spec x 0).mpr (Or.inr ⟨hx,rfl⟩))).symm.trans h1)

end Arche.Lessons.Astra.LogicProceduresComputation1.Order
