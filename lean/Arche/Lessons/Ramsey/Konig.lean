import Mathlib

namespace Arche.Lessons.Ramsey.Konig

open Relation Set

/-- comb.ramsey.konig.proof. Descendants include the vertex itself. -/
theorem path {V : Type*} [Infinite V] (E : V → V → Prop) (root : V)
    (reach : ∀ v, ReflTransGen E root v) (fin : ∀ v, {w | E v w}.Finite) :
    ∃ p : ℕ → V, p 0 = root ∧ ∀ i, E (p i) (p (i+1)) := by
  let D (v : V) := {w | ReflTransGen E v w}
  have rich : (D root).Infinite := infinite_univ.mono fun v _ => reach v
  have child (v : V) (hv : (D v).Infinite) : ∃ w, E v w ∧ (D w).Infinite := by
    by_contra! h
    apply hv
    refine ((finite_singleton v).union ((fin v).biUnion (t := D)
      fun w hw => h w hw)).subset ?_
    intro z hz
    rcases ReflTransGen.cases_head hz with e|⟨w,hw,hwz⟩
    · exact Or.inl e.symm
    exact Or.inr (mem_iUnion₂.mpr ⟨w,hw,hwz⟩)
  let A := {v // (D v).Infinite}
  let next (v : A) : A := ⟨(child v.val v.property).choose,
    (child v.val v.property).choose_spec.2⟩
  let q (i : ℕ) := next^[i] (⟨root,rich⟩ : A)
  refine ⟨fun i => (q i).val,rfl,fun i => ?_⟩
  have eq : q (i+1) = next (q i) := Function.iterate_succ_apply' ..
  dsimp only
  rw [eq]
  exact (child _ (q i).property).choose_spec.1

abbrev Comb := Option (Σ n : ℕ, Fin (n+1))

def tooth (n k : ℕ) (h : k ≤ n) : Comb := some ⟨n,⟨k,Nat.lt_succ_of_le h⟩⟩

inductive Edge : Comb → Comb → Prop
  | start (n : ℕ) : Edge none (tooth n 0 (Nat.zero_le n))
  | step (n k : ℕ) (h : k < n) :
      Edge (tooth n k h.le) (tooth n (k+1) h)

def depth : Comb → ℕ
  | none => 0
  | some ⟨_,i⟩ => i.val+1

lemma rises {a b} (e : Edge a b) : depth b = depth a + 1 := by cases e <;> rfl

lemma along (n k : ℕ) (h : k ≤ n) : ReflTransGen Edge none (tooth n k h) := by
  induction k with
  | zero => exact .single (.start n)
  | succ k ih => exact (ih (Nat.le_of_succ_le h)).tail (.step n k h)

def parent : Comb → Comb
  | none => none
  | some ⟨_,⟨0,_⟩⟩ => none
  | some ⟨n,⟨k+1,h⟩⟩ => tooth n k (by omega)

lemma uniqueParent {a b} (e : Edge a b) : parent b = a := by cases e <;> rfl

def branch : Comb → ℕ
  | none => 0
  | some ⟨n,_⟩ => n

lemma bound (v : Comb) : depth v ≤ branch v + 1 := by
  rcases v with _|⟨n,i⟩
  · exact Nat.zero_le _
  exact i.isLt

/-- comb.ramsey.false-konig.witness. Reachability and unit depth increments
give paths of the indicated lengths. -/
theorem comb :
    (∀ v, ReflTransGen Edge none v) ∧
    (∀ a b, Edge a b → depth b = depth a + 1 ∧ parent b = a) ∧
    {v | Edge none v}.Infinite ∧
    (∀ l, ∃ v, ReflTransGen Edge none v ∧ depth v = l) ∧
    ¬ ∃ p : ℕ → Comb, p 0 = none ∧ ∀ i, Edge (p i) (p (i+1)) := by
  refine ⟨?_,fun _ _ h => ⟨rises h,uniqueParent h⟩,?_,?_,?_⟩
  · rintro (_|⟨n,⟨k,h⟩⟩)
    · exact .refl
    exact along n k (Nat.le_of_lt_succ h)
  · let f (n : ℕ) := tooth n 0 (Nat.zero_le n)
    have inj : Function.Injective f := Function.LeftInverse.injective
      (show Function.LeftInverse branch f from fun _ => rfl)
    exact (infinite_range_of_injective inj).mono (by rintro _ ⟨n,rfl⟩; exact .start n)
  · rintro (_|l)
    · exact ⟨none,.refl,rfl⟩
    exact ⟨_,along l l le_rfl,rfl⟩
  rintro ⟨p,hp,e⟩
  have d (i : ℕ) : depth (p i) = i := by
    induction i with
    | zero => rw [hp]; rfl
    | succ i ih => rw [rises (e i),ih]
  have same {a b} (h : Edge a b) (ha : depth a ≠ 0) : branch b = branch a := by
    cases h with
    | start => exact (ha rfl).elim
    | step => rfl
  have fixed (i : ℕ) : branch (p (i+1)) = branch (p 1) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (same (e (i+1)) (by rw [d]; omega)).trans ih
  have bad := bound (p (branch (p 1)+1+1))
  rw [d,fixed (branch (p 1)+1)] at bad
  omega

end Arche.Lessons.Ramsey.Konig
