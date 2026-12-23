import Mathlib

namespace Arche.Lessons.Games.Undetermined

open Cardinal
abbrev Play := ℕ → Bool
abbrev Hist := Σ n : ℕ, Fin n → Bool
abbrev Strategy := Hist → Bool
abbrev Tagged := Bool × Strategy

-- false denotes the player at even indices, starting with index zero.
def turn (n : ℕ) := decide (n%2 = 1)
def follows (s : Tagged) (x : Play) :=
  ∀ n, turn n = s.1 → x n = s.2 ⟨n,fun i => x i.val⟩

def run (s : Tagged) (free : Play) : Play :=
  Nat.lt_wfRel.wf.fix fun n rec =>
    if turn n = s.1 then s.2 ⟨n,fun i => rec i.val i.isLt⟩ else free (n/2)

lemma run_eq (s : Tagged) (free : Play) (n : ℕ) :
    run s free n = if turn n = s.1 then
      s.2 ⟨n,fun i => run s free i.val⟩ else free (n/2) := by
  unfold run
  rw [WellFounded.fix_eq]

lemma legal (s : Tagged) (x : Play) : follows s (run s x) := by
  intro n h
  rw [run_eq,ite_eq_left h]

lemma many (s : Tagged) : Function.Injective (run s) := by
  intro x y e
  funext k
  let n := if s.1 then 2*k else 2*k+1
  have t : turn n ≠ s.1 := by
    unfold turn n
    cases s.1 <;> simp
  have d : n/2 = k := by unfold n; split <;> omega
  have a := congrFun e n
  rwa [run_eq,run_eq,ite_eq_right t,ite_eq_right t,d] at a

lemma size : #Tagged ≤ #Play := by
  classical
  obtain ⟨f,h⟩ := Countable.exists_injective_nat Hist
  let code := fun s : Tagged => fun n : ℕ =>
    if n = 0 then s.1 else Function.extend f s.2 (fun _ => false) (n-1)
  apply mk_le_of_injective (f := code)
  intro s t e
  apply Prod.ext
  · simpa [code] using congrFun e 0
  · funext i
    simpa [code,h.extend_apply] using congrFun e (f i+1)

lemma fresh {I : Type} (small : #I < #Play) (s : Tagged) (old : I → Play) :
    ∃ x, follows s x ∧ x ∉ Set.range old := by
  by_contra! h
  have sub : Set.range (run s) ⊆ Set.range old := by
    rintro _ ⟨x,rfl⟩
    exact h _ (legal s x)
  exact small.not_ge (calc
    #Play = #(Set.range (run s)) := (mk_range_eq _ (many s)).symm
    _ ≤ #(Set.range old) := mk_le_mk_of_subset sub
    _ ≤ #I := mk_range_le)

lemma diagonal {T : Type} (tag : T → Tagged) (bound : #T ≤ #Play) : ∃ f : T → Play, Function.Injective f ∧ ∀ s, follows (tag s) (f s) := by
  classical
  obtain ⟨ord,well,e⟩ := exists_ord_eq_type_lt T
  have small (s : T) : #(Set.Iio s) < #Play := (mk_Iio_lt s e).trans_le bound
  let step := fun (s : T) (rec : ∀ t : T, t < s → Play) =>
    (fresh (small s) (tag s) (fun t => rec t.val t.property)).choose
  let f : T → Play := wellFounded_lt.fix step
  have spec (s : T) : follows (tag s) (f s) ∧
      f s ∉ Set.range (fun t : Set.Iio s => f t.val) := by
    have eq : f s = step s (fun t _ => f t) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (fresh (small s) (tag s) (fun t => f t.val)).choose_spec
  refine ⟨f,?_,fun s => (spec s).1⟩
  intro s t h
  rcases lt_trichotomy s t with a|a|a
  · exact ((spec t).2 ⟨⟨s,a⟩,h⟩).elim
  · exact a
  · exact ((spec s).2 ⟨⟨t,a⟩,h.symm⟩).elim

/-- comb.games.false-determined.witness -/
theorem cert : ∃ W : Set Play,
    (∀ s : Strategy, ∃ x, follows (false,s) x ∧ x ∉ W) ∧
    (∀ s : Strategy, ∃ x, follows (true,s) x ∧ x ∈ W) := by
  obtain ⟨f,inj,h⟩ := diagonal id size
  refine ⟨Set.range (fun s => f (true,s)),?_,?_⟩
  · intro s
    refine ⟨_,h (false,s),?_⟩
    rintro ⟨t,e⟩
    have bad : true = false := congrArg Prod.fst (inj e)
    contradiction
  · exact fun s => ⟨_,h (true,s),s,rfl⟩

end Arche.Lessons.Games.Undetermined
