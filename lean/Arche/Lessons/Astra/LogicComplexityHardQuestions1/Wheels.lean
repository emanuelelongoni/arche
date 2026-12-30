import Arche.Lessons.Astra.LogicComplexityHardQuestions1.Matching
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace Arche.Lessons.Astra.LogicComplexityHardQuestions1.Wheels
noncomputable section
open Function
open Arche.Lessons.Complexity
open TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared
open Arche.Lessons.Astra.LogicComplexityHardQuestions1.Matching

/-- Indexing the chosen triples by their third coordinate gives two
    bijections. Conversely their graph uses each coordinate once. -/
lemma byThird {A B C : Type} (R : Set (A × B × C)) :
    Perfect Set.univ Set.univ Set.univ R ↔
      ∃ (p : C → A) (q : C → B), Bijective p ∧ Bijective q ∧ ∀ z, (p z, q z,z) ∈ R := by
  constructor
  · rintro ⟨M,sub,hx,hy,hz⟩
    choose t ht hu using fun z => (show ∃ u, (u ∈ M ∧ u.2.2 = z) ∧ ∀ v, v ∈ M ∧ v.2.2 = z → v = u from hz z (Set.mem_univ _))
    have hm (z) := (ht z).1
    have he (z) := (ht z).2
    have lift {u} (h : u ∈ M) : t u.2.2 = u := (hu _ u ⟨h,rfl⟩).symm
    refine ⟨fun z => (t z).1,fun z => (t z).2.1, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
    · intro z w e
      have eq := (hx (t w).1 (Set.mem_univ _)).unique
        (show t z ∈ M ∧ (t z).1 = (t w).1 from ⟨hm _,e⟩) ⟨hm w,rfl⟩
      exact (he z).symm.trans ((congrArg (fun u : A × B × C => u.2.2) eq).trans (he w))
    · intro x
      obtain ⟨u,⟨h,h'⟩,_⟩ := hx x (Set.mem_univ _)
      exact ⟨u.2.2,by dsimp only; rw [lift h]; exact h'⟩
    · intro z w e
      have eq := (hy (t w).2.1 (Set.mem_univ _)).unique
        (show t z ∈ M ∧ (t z).2.1 = (t w).2.1 from ⟨hm _,e⟩) ⟨hm w,rfl⟩
      exact (he z).symm.trans ((congrArg (fun u : A × B × C => u.2.2) eq).trans (he w))
    · intro y
      obtain ⟨u,⟨h,h'⟩,_⟩ := hy y (Set.mem_univ _)
      exact ⟨u.2.2,by dsimp only; rw [lift h]; exact h'⟩
    · intro z
      have h := sub (hm z)
      conv at h => arg 2; change ((t z).1,(t z).2.1,(t z).2.2); rw [he z]
      exact h
  · rintro ⟨p,q,hp,hq,h⟩
    refine ⟨Set.range (fun z => (p z,q z,z)),Set.range_subset_iff.mpr h,?_,?_,?_⟩
    · intro x _
      obtain ⟨z,rfl⟩ := hp.2 x
      refine ⟨_,⟨⟨z,rfl⟩,rfl⟩,?_⟩
      rintro _ ⟨⟨w,rfl⟩,e⟩
      rw [hp.1 (show p w = p z from e)]
    · intro y _
      obtain ⟨z,rfl⟩ := hq.2 y
      refine ⟨_,⟨⟨z,rfl⟩,rfl⟩,?_⟩
      rintro _ ⟨⟨w,rfl⟩,e⟩
      rw [hq.1 (show q w = q z from e)]
    · intro z _
      refine ⟨_,⟨⟨z,rfl⟩,rfl⟩,?_⟩
      rintro _ ⟨⟨w,rfl⟩,e⟩
      rw [show w = z from e]

variable {I : Type} [Fintype I] {m : ℕ}

abbrev Tip (I : Type) (m : ℕ) := I × Fin m × Bool
abbrev Core (I : Type) (m : ℕ) := (I × Fin m) ⊕ Fin m
abbrev Helper (I : Type) [Fintype I] (m : ℕ) := Fin ((Fintype.card I - 1) * m)
abbrev Site (I : Type) [Fintype I] (m : ℕ) := Core I m ⊕ Helper I m
abbrev Edge (I : Type) [Fintype I] (m : ℕ) := Tip I m × Site I m × Site I m

def axle (i : I) (j : Fin m) : Site I m := .inl (.inl (i,j))
def clause (j : Fin m) : Site I m := .inl (.inr j)
def help (l : Helper I m) : Site I m := .inr l
def spoke (i : I) (j : Fin m) (b : Bool) : Edge I m :=
  ((i,j,!b), axle i (if b then j else finRotate m j), axle i j)
def serve (i : I) (j : Fin m) (b : Bool) : Edge I m := ((i,j,b),clause j,clause j)
def clear (t : Tip I m) (l : Helper I m) : Edge I m := (t,help l,help l)

variable (C : I → Fin m → Bool → Prop)
def edges : Set (Edge I m) :=
  {t | (∃ i j b, t = spoke i j b) ∨ (∃ i j b, C i j b ∧ t = serve i j b) ∨
    (∃ x l, t = clear x l)}

lemma balance [Nonempty I] :
    Fintype.card (Site I m) = Fintype.card (Tip I m) := by
  have h := Fintype.card_pos (α := I)
  simp only [Tip, Site, Core, Helper, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.sub_mul, one_mul]
  have := Nat.mul_le_mul_right m (show 1 ≤ Fintype.card I from h)
  rw [one_mul] at this
  rw [← Nat.mul_assoc]
  omega

lemma axle_edges (x : Tip I m) (y : Site I m) (i : I) (j : Fin m)
    (ht : (x,y,axle i j) ∈ edges C) :
    ∃ b : Bool, x = (i,j,!b) ∧ y = axle i (if b then j else finRotate m j) := by
  rcases ht with ⟨u,v,b,h⟩ | ⟨u,v,b,_,h⟩ | ⟨t,l,h⟩
  · simp only [spoke, axle, Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨b,rfl,rfl⟩
  · simp [serve,clause,axle] at h
  · simp [clear,help,axle] at h

lemma clause_edges (x : Tip I m) (y : Site I m) (j : Fin m)
    (ht : (x,y,clause j) ∈ edges C) :
    ∃ i b, C i j b ∧ x = (i,j,b) := by
  rcases ht with ⟨u,v,b,h⟩ | ⟨u,v,b,hc,h⟩ | ⟨t,l,h⟩
  · simp [spoke,clause,axle] at h
  · simp only [serve, clause, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨u,b,hc,rfl⟩
  · simp [clear,help,clause] at h
/-- If one shifted edge is used, it blocks the unshifted edge at the next
    position. Iterating the rotation visits every position, even when m = 1. -/
lemma around (b : Fin m → Bool) (step : ∀ j, b j = false → b (finRotate m j) = false) :
    ∃ a : Bool, ∀ j, b j = a := by
  by_cases h : ∃ j, b j = false
  · obtain ⟨j,hj⟩ := h
    have hr (k : ℕ) : b ((finRotate m)^[k] j) = false := by
      induction k with
      | zero => exact hj
      | succ k ih => rw [iterate_succ_apply']; exact step _ ih
    refine ⟨false,fun i => ?_⟩
    have := NeZero.of_pos j.pos
    have he := hr (i - j).val
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at he
    exact he
  · exact ⟨true,fun j => Bool.eq_true_of_not_eq_false fun hj => h ⟨j,hj⟩⟩

lemma read_assignment (h : Perfect Set.univ Set.univ Set.univ (edges C)) :
    ∃ a : I → Bool, ∀ j, ∃ i, C i j (a i) := by
  obtain ⟨p,q,hp,hq,he⟩ := (byThird _).mp h
  choose b hb hy using fun i j => axle_edges C _ _ i j (he (axle i j))
  have same (i : I) : ∃ a : Bool, ∀ j, b i j = a := by
    apply around
    intro j hj
    by_contra! h'
    have hnext := Bool.eq_true_of_not_eq_false h'
    have eq : q (axle i j) = q (axle i (finRotate m j)) := by
      rw [hy, hy, hj, hnext]; rfl
    have hj' : j = finRotate m j := (Prod.mk.inj
      (Sum.inl.inj (Sum.inl.inj (hq.1 eq)))).2
    exact h' (congrArg (b i) hj'.symm |>.trans hj)
  choose a ha using same
  refine ⟨a,fun j => ?_⟩
  obtain ⟨i,u,hu,hp'⟩ := clause_edges C _ _ j (he (clause j))
  have e : u = a i := by
    by_contra hn
    have flip : u = !(a i) := by cases u <;> cases H : a i <;> simp_all
    have heq : p (clause j) = p (axle i j) := by
      rw [hp',hb,ha,flip]
    have := hp.1 heq
    simp [clause, axle] at this
  exact ⟨i,e ▸ hu⟩

/-- On the non-helper sites the chosen tips are already all distinct. -/
def chosen (a : I → Bool) (w : Fin m → I) : Core I m → Tip I m
  | .inl (i,j) => (i,j,!(a i))
  | .inr j => (w j,j,a (w j))

omit [Fintype I] in
lemma chosen_inj (a : I → Bool) (w : Fin m → I) : Injective (chosen a w) := by
  rintro (⟨i,j⟩|j) (⟨k,l⟩|l) h <;> simp [chosen] at h ⊢ <;> grind

/-- By the equal cardinalities, the remaining tips can be assigned arbitrarily
    to the (n-1)m helpers. -/
lemma distribute [Nonempty I] (a : I → Bool) (w : Fin m → I) :
    ∃ p : Site I m ≃ Tip I m, ∀ z, p (.inl z) = chosen a w z := by
  let e := Fintype.equivOfCardEq (balance (I := I) (m := m))
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair (fun z : Core I m => e (.inl z))
    (chosen a w) (fun _ _ h => Sum.inl.inj (e.injective h)) (chosen_inj a w)
  exact ⟨e.trans s,hs⟩

def turn (a : I → Bool) (z : Site I m) : Site I m :=
  match z with
  | .inl (.inl (i,j)) => axle i (if a i then j else finRotate m j)
  | .inl (.inr j) => clause j
  | .inr l => help l

lemma turn_bij (a : I → Bool) : Bijective (turn (m := m) a) := by
  apply Finite.injective_iff_bijective.mp
  rintro ((⟨i,j⟩|j)|j) ((⟨k,l⟩|l)|l) h <;> simp [turn,axle,clause,help] at h ⊢
  · obtain ⟨rfl,h⟩ := h
    exact ⟨rfl,by split at h <;> simpa using h⟩
  all_goals exact h

lemma build [Nonempty I] (a : I → Bool) (sat : ∀ j, ∃ i, C i j (a i)) :
    Perfect Set.univ Set.univ Set.univ (edges C) := by
  choose w hw using sat
  obtain ⟨p,hp⟩ := distribute a w
  apply (byThird _).mpr
  refine ⟨p,turn a,p.bijective,turn_bij a,?_⟩
  rintro ((⟨i,j⟩|j)|l)
  · rw [hp]
    exact .inl ⟨i,j,a i,rfl⟩
  · rw [hp]
    exact .inr (.inl ⟨w j,j,a (w j),hw j,rfl⟩)
  · exact .inr (.inr ⟨_,l,rfl⟩)

theorem iff_sat [Nonempty I] :
    Perfect Set.univ Set.univ Set.univ (edges C) ↔ ∃ a : I → Bool, ∀ j, ∃ i, C i j (a i) :=
  ⟨read_assignment C, fun ⟨a,h⟩ => build C a h⟩

end
end Arche.Lessons.Astra.LogicComplexityHardQuestions1.Wheels
