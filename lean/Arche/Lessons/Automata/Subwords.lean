import Mathlib

namespace Arche.Lessons.Automata.Subwords

variable {α : Type} [Finite α]

def minima (L : Language α) : Set (List α) :=
  {v | v ∈ L ∧ ∀ u ∈ L, List.Sublist u v → u = v}

omit [Finite α] in
lemma below {L : Language α} (v : List α) (hv : v ∈ L) :
    ∃ u ∈ minima L, List.Sublist u v := by
  classical
  have ex : ∃ n, ∃ u ∈ L, List.Sublist u v ∧ u.length = n :=
    ⟨_,v,hv,List.Sublist.refl _,rfl⟩
  obtain ⟨u,hu,sub,e⟩ := Nat.find_spec ex
  refine ⟨u,⟨hu,fun w hw h => h.eq_of_length_le ?_⟩,sub⟩
  rw [e]
  exact Nat.find_min' ex ⟨w,hw,h.trans sub,rfl⟩

-- Use the cited Higman lemma at equality on the alphabet.
lemma finiteMin (L : Language α) : (minima L).Finite := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  have hg := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (@Eq α) (Set.finite_univ.partiallyWellOrderedOn)
  obtain ⟨i,j,hij,s⟩ := (Set.partiallyWellOrderedOn_iff_exists_lt.mp hg) (fun n => (e n).val) (fun _ _ _ => trivial)
  have conv {x y : List α} (t : List.SublistForall₂ Eq x y) : List.Sublist x y := by
    induction t with
    | nil => simp
    | cons h _ ih => cases h; exact ih.cons_cons _
    | cons_right _ ih => exact ih.cons _
  exact hij.ne (e.injective (Subtype.ext ((e j).property.2 _ (e i).property.1 (conv s))))

def cone (u : List α) : Language α := {v | u.Sublist v}

-- Prepend the factor Σ*{a} by waiting for the first a.
def waitFor [DecidableEq α] {Q : Type} (a : α) (M : DFA α Q) : DFA α (Option Q) where
  start := none
  step q b := match q with
    | none => if a = b then some M.start else none
    | some p => some (M.step p b)
  accept := {q | ∃ p ∈ M.accept, q = some p}

omit [Finite α] in
lemma regularCone (u : List α) : (cone u).IsRegular := by
  classical
  induction u with
  | nil =>
    refine ⟨Unit,inferInstance,⟨fun _ _ => (),(),Set.univ⟩,?_⟩
    ext v
    exact iff_of_true trivial (List.nil_sublist _)
  | cons a u ih =>
    obtain ⟨Q,hQ,M,hM⟩ := ih
    let N := waitFor a M
    have run (v : List α) (q : Q) : N.evalFrom (some q) v = some (M.evalFrom q v) := by
      induction v generalizing q with
      | nil => rfl
      | cons b v ih => exact ih (M.step q b)
    refine ⟨Option Q,inferInstance,N,?_⟩
    ext v
    change N.evalFrom none v ∈ N.accept ↔ List.Sublist (a :: u) v
    induction v with
    | nil => simp [N,waitFor,DFA.evalFrom_nil]
    | cons b v ih =>
      rw [DFA.evalFrom_cons]
      by_cases h : a = b
      · subst b
        have step : N.step none a = some M.start := by simp [N,waitFor]
        rw [step,run,List.cons_sublist_cons]
        change (∃ p ∈ M.accept, some (M.eval v) = some p) ↔ v ∈ cone u
        rw [← hM,DFA.mem_accepts]
        simp
      · have step : N.step none b = none := by simp [N,waitFor,h]
        rw [step,ih,List.cons_sublist_cons']
        simp [h]

def cones (S : Set (List α)) : Language α := {v | ∃ u ∈ S, List.Sublist u v}

omit [Finite α] in
lemma unionRegular {S : Set (List α)} (h : S.Finite) : (cones S).IsRegular := by
  induction S,h using Set.Finite.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,⟨fun _ _ => (),(),∅⟩,?_⟩
    ext v
    exact iff_of_false (fun h => h) (fun ⟨_,h,_⟩ => h)
  | @insert a S _ _ ih =>
    have e : cones (insert a S) = cone a + cones S := by
      ext v
      change (∃ u ∈ insert a S, List.Sublist u v) ↔ a.Sublist v ∨ ∃ u ∈ S, List.Sublist u v
      simp
    rw [e]
    exact (regularCone a).add ih

lemma upward (L : Language α) (h : ∀ u ∈ L, ∀ v, List.Sublist u v → v ∈ L) :
    L.IsRegular := by
  have e : L = cones (minima L) := by
    ext v
    exact ⟨below v, fun ⟨u,hu,s⟩ => h u hu.1 v s⟩
  rw [e]
  exact unionRegular (finiteMin L)

/-- logic.automata.subwords.proof -/
theorem subwords (L : Language α) :
    ((∀ u ∈ L, ∀ v, List.Sublist u v → v ∈ L) → L.IsRegular) ∧
    ((∀ v ∈ L, ∀ u, List.Sublist u v → u ∈ L) → L.IsRegular) :=
  ⟨upward L, fun h => Language.IsRegular.of_compl
    (upward Lᶜ fun u hu v s hv => hu (h v hv u s))⟩

end Arche.Lessons.Automata.Subwords
