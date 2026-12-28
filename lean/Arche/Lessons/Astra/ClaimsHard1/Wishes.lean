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

def trial (C : Cards n) (s : State n) (g : Guest n) (b : Bool) :=
  walk C (Fintype.card (Wish n)) (insert (g,b) s)

def Decided (s : State n) (g : Guest n) := ∃ b, (g,b) ∈ s
instance (s : State n) (g : Guest n) : Decidable (Decided s g) := by
  unfold Decided
  infer_instance

def choose (C : Cards n) (s : State n) (g : Guest n) : Option (State n) :=
  if Decided s g then some s
  else if Consistent (trial C s g true) then some (trial C s g true)
  else if Consistent (trial C s g false) then some (trial C s g false)
  else none

private def Valid (C : Cards n) (s : State n) := scan C s = s ∧ Consistent s

private theorem trial_spec (C : Cards n) (s : State n) (g : Guest n) (b : Bool) :
    insert (g,b) s ⊆ trial C s g b ∧ scan C (trial C s g b) = trial C s g b ∧
    ∀ x, Models C x → Agrees (insert (g,b) s) x → Agrees (trial C s g b) x :=
  saturate _ _ _ (Nat.le_add_left _ _)

private theorem agrees_consistent {s : State n} {x : Invite n} (h : Agrees s x) :
    Consistent s := by
  intro g ht hf
  have h1 : x g = true := h _ ht
  have h2 : x g = false := h _ hf
  exact (by decide : true ≠ false) (h1.symm.trans h2)

private theorem choose_spec {C : Cards n} {s : State n} (hs : Valid C s) (g : Guest n) :
    match choose C s g with
    | none => ¬ ∃ x, Models C x
    | some t => Valid C t ∧ s ⊆ t ∧ Decided t g := by
  have ok (b : Bool) (h : Consistent (trial C s g b)) :
      Valid C (trial C s g b) ∧ s ⊆ trial C s g b ∧ Decided (trial C s g b) g := by
    obtain ⟨hi,hf,_⟩ := trial_spec C s g b
    exact ⟨⟨hf,h⟩,(subset_insert _ _).trans hi, b, hi (mem_insert_self _ _)⟩
  unfold choose
  split_ifs with hd ht hf
  · exact ⟨hs,Subset.rfl,hd⟩
  · exact ok _ ht
  · exact ok _ hf
  · rintro ⟨x,hx⟩
    obtain ⟨hm,ha⟩ := no_regret hs.1 hs.2 hx
    have h : Agrees (insert (g,patch s x g) s) (patch s x) := by
      intro a h
      rcases mem_insert.mp h with rfl|h
      · rfl
      · exact ha _ h
    have hc := agrees_consistent ((trial_spec C s g _).2.2 _ hm h)
    cases e : patch s x g <;> rw [e] at hc
    · exact hf hc
    · exact ht hc

def process (C : Cards n) : List (Guest n) → State n → Option (State n)
  | [], s => some s
  | g::l, s => (choose C s g).bind (process C l)

private theorem process_spec (C : Cards n) (l : List (Guest n)) (s : State n)
    (hs : Valid C s) :
    match process C l s with
    | none => ¬ ∃ x, Models C x
    | some t => Valid C t ∧ s ⊆ t ∧ ∀ g ∈ l, Decided t g := by
  induction l generalizing s with
  | nil => exact ⟨hs, Subset.rfl, by simp⟩
  | cons g l ih =>
    have h := choose_spec hs g
    rw [process]
    cases e : choose C s g with
    | none => rw [e] at h; exact h
    | some t =>
      rw [e] at h
      obtain ⟨hv,ht,b,hb⟩ := h
      have endstate := ih t hv
      simp only [Option.bind]
      cases u : process C l t with
      | none => rw [u] at endstate; exact endstate
      | some z =>
        rw [u] at endstate
        obtain ⟨vz,hz,hd⟩ := endstate
        refine ⟨vz,ht.trans hz,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact ⟨b,hz hb⟩
        · exact hd i hi

/-- In a complete state membership of the positive wish reads off the invitation. -/
def solve (C : Cards n) : Option (Invite n) :=
  (process C (List.finRange n) ∅).map fun s g => decide ((g,true) ∈ s)

private theorem complete {s : State n} {C : Cards n} (hv : Valid C s)
    (hd : ∀ g, Decided s g) : Models C (fun g => decide ((g,true) ∈ s)) := by
  have readOff {a : Wish n} (ha : a ∈ s) : decide ((a.1,true) ∈ s) = a.2 := by
    rcases a with ⟨g,b⟩
    cases b
    · have hn : (g,true) ∉ s := fun ht => hv.2 g ht ha
      simp [hn]
    · simp [ha]
  intro c h
  obtain ⟨b,hb⟩ := hd c.1.1
  by_cases he : b = c.1.2
  · rw [he] at hb
    exact Or.inl (readOff (a := c.1) hb)
  · have hn : b = (!c.1.2) := by cases b <;> cases e : c.1.2 <;> simp_all
    rw [hn] at hb
    right
    apply readOff (a := c.2)
    rw [← hv.1]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, h, Or.inl ⟨hb,rfl⟩⟩)

/-- Returns an actual solution, or fails only when there is none.
A single wish is represented by two equal wishes. -/
theorem two_wishes (C : Cards n) :
    match solve C with
    | some x => Models C x
    | none => ¬ ∃ x, Models C x := by
  have start : Valid C ∅ := by simp [Valid, Consistent, scan]
  have h := process_spec C (List.finRange n) ∅ start
  unfold solve
  cases e : process C (List.finRange n) ∅ with
  | none => rw [e] at h; exact h
  | some t =>
    rw [e] at h
    exact complete h.1 (fun g => h.2.2 g (by simp))

/-- A Horn card consists of negative wishes (one per listed guest) and an optional
positive wish. Repeated negative wishes can be discarded. -/
abbrev Horn (n : ℕ) := Finset (Guest n) × Option (Guest n)

def happy (s : Finset (Guest n)) (c : Horn n) : Prop :=
  c.1 ⊆ s → ∃ g, c.2 = some g ∧ g ∈ s

instance (s : Finset (Guest n)) (c : Horn n) : Decidable (happy s c) := by
  unfold happy
  infer_instance

def AllHappy (C : List (Horn n)) (s : Finset (Guest n)) := ∀ c ∈ C, happy s c

def invite (C : List (Horn n)) : ℕ → Finset (Guest n) → Option (Finset (Guest n))
  | 0, _ => none
  | k+1, s =>
    match C.find? (fun c => decide (¬ happy s c)) with
    | none => some s
    | some (_,none) => none
    | some (_,some g) => invite C k (insert g s)

private theorem forced (C : List (Horn n)) (k : ℕ) (s : Finset (Guest n))
    (hk : n < s.card + k) (hs : ∀ t, AllHappy C t → s ⊆ t) :
    match invite C k s with
    | some u => AllHappy C u ∧ ∀ t, AllHappy C t → u ⊆ t
    | none => ¬ ∃ t, AllHappy C t := by
  induction k generalizing s with
  | zero =>
    have h : s.card ≤ n := by simpa [Guest] using card_le_univ s
    omega
  | succ k ih =>
    rw [invite]
    cases e : C.find? (fun c => decide (¬ happy s c)) with
    | none =>
      refine ⟨?_,hs⟩
      simpa [AllHappy] using List.find?_eq_none.mp e
    | some c =>
      have hc := List.mem_of_find?_eq_some e
      have hn := List.find?_some e
      have h : ¬ happy s c := of_decide_eq_true hn
      have sub : c.1 ⊆ s := by
        by_contra bad
        exact h (fun h' => False.elim (bad h'))
      have need (t) (ht : AllHappy C t) := ht c hc (sub.trans (hs t ht))
      rcases c with ⟨neg,_|g⟩
      · rintro ⟨t,ht⟩
        obtain ⟨a,ha,_⟩ := need t ht
        contradiction
      · have hnew : g ∉ s := fun hg => h (fun _ => ⟨g,rfl,hg⟩)
        apply ih (insert g s)
        · rw [card_insert_of_notMem hnew]
          omega
        · intro t ht
          obtain ⟨a,ha,h'⟩ := need t ht
          have e' : g = a := Option.some.inj ha
          exact insert_subset (e'.symm ▸ h') (hs t ht)

/-- Start with nobody. At most n forced invitations and one last scan suffice.
A successful result is contained in every solution. -/
theorem shy_guests (C : List (Horn n)) :
    match invite C (n+1) ∅ with
    | some u => AllHappy C u ∧ ∀ t, AllHappy C t → u ⊆ t
    | none => ¬ ∃ t, AllHappy C t :=
  forced C (n+1) ∅ (by simp) (fun _ _ => empty_subset _)

end Arche.Lessons.Astra.ClaimsHard1.Wishes
