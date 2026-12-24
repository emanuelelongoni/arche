import Mathlib

namespace Arche.Lessons.Complexity.FalseSearch

variable {V : Type} [DecidableEq V]
abbrev CNF (V : Type) := List (List (V × Bool))
def models (F : CNF V) (v : V → Bool) :=
  ∀ c ∈ F, ∃ l ∈ c, v l.1 = l.2
def sat (F : CNF V) := ∃ v, models F v
def restrict (F : CNF V) (x : V) (b : Bool) :=
  (F.filter fun c => decide ((x,b) ∉ c)).map fun c => c.filter fun l => decide (l.1 ≠ x)
def weight (F : CNF V) := (F.map fun c => c.length + 1).sum

lemma shorter (F : CNF V) (x : V) (b : Bool) :
    weight (restrict F x b) ≤ weight F := by
  induction F with
  | nil => simp [restrict, weight]
  | cons c cs ih =>
    have h := List.length_filter_le (fun l : V × Bool => decide (l.1 ≠ x)) c
    by_cases e : (x,b) ∈ c <;> simp [restrict,weight,e] at h ih ⊢ <;> omega

lemma substitution (F : CNF V) (v : V → Bool) (x : V) (b : Bool) :
    models (restrict F x b) v ↔ models F (Function.update v x b) := by
  simp only [models,restrict,List.forall_mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h c hc
    by_cases e : (x,b) ∈ c
    · exact ⟨(x,b),e,by simp⟩
    obtain ⟨l,⟨hl,ne⟩,t⟩ := h c ⟨hc,e⟩
    exact ⟨l,hl,by simpa [Function.update_of_ne ne] using t⟩
  · rintro h c ⟨hc,e⟩
    obtain ⟨⟨y,d⟩,hl,t⟩ := h c hc
    by_cases ne : y = x
    · subst y
      simp at t
      exact False.elim (e (t ▸ hl : (x,b) ∈ c))
    exact ⟨(y,d),⟨hl,ne⟩,by simpa [Function.update_of_ne ne] using t⟩

open Classical in
noncomputable def pick (F : CNF V) (x : V) := decide (sat (restrict F x true))

lemma remains (F : CNF V) (x : V) (h : sat F) : sat (restrict F x (pick F x)) := by
  classical
  by_cases e : sat (restrict F x true)
  · simp [pick,e]
  obtain ⟨v,hv⟩ := h
  have t : sat (restrict F x (v x)) :=
    ⟨v,(substitution ..).mpr (by simpa using hv)⟩
  cases a : v x <;> simp [pick,e,a] at t ⊢
  · exact t


-- Record one oracle input per step.
noncomputable def run : List V → CNF V → (V → Bool) × List (CNF V)
  | [], _ => (fun _ => false, [])
  | x::xs, F =>
    let b := pick F x
    let r := run xs (restrict F x b)
    (Function.update r.1 x b, restrict F x true :: r.2)

/-- logic.complexity.false-search.witness. Search with an exact SAT oracle. -/
theorem search (xs : List V) (F : CNF V) (h : sat F)
    (cov : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ xs) :
    models F (run xs F).1 ∧ (run xs F).2.length = xs.length ∧
    ∀ q ∈ (run xs F).2, weight q ≤ weight F := by
  induction xs generalizing F with
  | nil =>
    obtain ⟨v,hv⟩ := h
    refine ⟨fun c hc => ?_,by simp [run]⟩
    obtain ⟨l,hl,_⟩ := hv c hc
    exact False.elim (by simpa using cov c hc l hl)
  | cons x xs ih =>
    obtain ⟨m,len,bound⟩ := ih _ (remains F x h) (by
      simp only [restrict,List.forall_mem_map,List.mem_filter,decide_eq_true_eq]
      rintro c ⟨hc,_⟩ l ⟨hl,ne⟩
      exact (List.mem_cons.mp (cov c hc l hl)).resolve_left ne)
    rw [run]
    refine ⟨(substitution ..).mp m,by simp [len],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | mem
    · exact shorter ..
    exact (bound q mem).trans (shorter ..)

end Arche.Lessons.Complexity.FalseSearch
