import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Propagate the consequences of each decision, without backtracking after a successful walk. -/
namespace Arche.Lessons.Astra.ClaimsHard1.Wishes
open Finset
abbrev Guest (n : ℕ) := Fin n
abbrev Wish (n : ℕ) := Guest n × Bool
abbrev Cards (n : ℕ) := Finset (Wish n × Wish n)
abbrev State (n : ℕ) := Finset (Wish n)
abbrev Invite (n : ℕ) := Guest n → Bool

variable {n : ℕ}

def Models (C : Cards n) (x : Invite n) :=
  ∀ c ∈ C, x c.1.1 = c.1.2 ∨ x c.2.1 = c.2.2

def opposite (a : Wish n) : Wish n := (a.1, !a.2)

def scan (C : Cards n) (s : State n) : State n :=
  s ∪ univ.filter (fun a => ∃ c ∈ C,
    (opposite c.1 ∈ s ∧ a = c.2) ∨ (opposite c.2 ∈ s ∧ a = c.1))

def walk (C : Cards n) : ℕ → State n → State n
  | 0, s => s
  | k+1, s => if scan C s = s then s else walk C k (scan C s)

def Agrees (s : State n) (x : Invite n) := ∀ a ∈ s, x a.1 = a.2
def Consistent (s : State n) := ∀ g : Guest n, (g,true) ∈ s → (g,false) ∉ s
instance (s : State n) : Decidable (Consistent s) := by unfold Consistent; infer_instance

private theorem scan_subset (C : Cards n) (s : State n) : s ⊆ scan C s :=
  subset_union_left

private theorem excludes {s : State n} {x : Invite n} (hx : Agrees s x) {a : Wish n}
    (h : opposite a ∈ s) : x a.1 ≠ a.2 := by
  have eq : x a.1 = (!a.2) := hx _ h
  rw [eq]
  cases a.2 <;> decide

private theorem scan_agrees {s : State n} {x : Invite n} {C : Cards n}
    (hx : Models C x) (h : Agrees s x) : Agrees (scan C s) x := by
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact h _ ha
  obtain ⟨c,hc,⟨hf,rfl⟩|⟨hf,rfl⟩⟩ := (mem_filter.mp ha).2
  · exact (hx _ hc).resolve_left (excludes h hf)
  · exact (hx _ hc).resolve_right (excludes h hf)

private theorem saturate (C : Cards n) (s : State n) (k : ℕ)
    (hk : Fintype.card (Wish n) ≤ s.card + k) :
    s ⊆ walk C k s ∧ scan C (walk C k s) = walk C k s ∧
    ∀ x, Models C x → Agrees s x → Agrees (walk C k s) x := by
  induction k generalizing s with
  | zero =>
    have h := eq_of_subset_of_card_le (scan_subset C s)
      ((card_le_univ _).trans (show Fintype.card (Wish n) ≤ s.card by omega))
    exact ⟨Subset.rfl,h.symm,fun _ _ a => a⟩
  | succ k ih =>
    rw [walk]
    split
    · rename_i h
      exact ⟨Subset.rfl,h,fun _ _ a => a⟩
    · rename_i h
      have lt : s.card < (scan C s).card := lt_of_not_ge fun le =>
        h (eq_of_subset_of_card_le (scan_subset C s) le).symm
      obtain ⟨hs,hc,ha⟩ := ih (scan C s) (by omega)
      exact ⟨(scan_subset C s).trans hs,hc,fun x hx a => ha x hx (scan_agrees hx a)⟩

/-- Fill only the undecided places from an old invitation. -/
def patch (s : State n) (x : Invite n) : Invite n := fun g =>
  if (g,true) ∈ s then true else if (g,false) ∈ s then false else x g

private theorem patch_agrees {s : State n} (h : Consistent s) (x : Invite n) :
    Agrees s (patch s x) := by
  rintro ⟨g,b⟩ hb
  cases b
  · have hn : (g,true) ∉ s := fun ht => h g ht hb
    simp [patch, hn, hb]
  · simp [patch, hb]

private theorem changed {s : State n} {x : Invite n} {a : Wish n}
    (hx : x a.1 = a.2) (hy : patch s x a.1 ≠ a.2) : opposite a ∈ s := by
  rcases a with ⟨g,b⟩
  cases b <;> simp only [patch, opposite, hx] at * <;> split_ifs at hy <;> simp_all

/-- A consistent closed set of decisions never destroys solvability. -/
theorem no_regret {s : State n} {x : Invite n} {C : Cards n} (hs : scan C s = s)
    (hc : Consistent s) (hx : Models C x) : Models C (patch s x) ∧ Agrees s (patch s x) := by
  refine ⟨?_,patch_agrees hc x⟩
  intro c h
  by_contra! hn
  rcases hx _ h with hx|hx
  · apply hn.2
    apply patch_agrees hc x
    rw [← hs]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, h, Or.inl ⟨changed hx hn.1,rfl⟩⟩)
  · apply hn.1
    apply patch_agrees hc x
    rw [← hs]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, h, Or.inr ⟨changed hx hn.2,rfl⟩⟩)
