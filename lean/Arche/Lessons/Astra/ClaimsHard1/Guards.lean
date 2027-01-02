import Mathlib

/-! Bounded search for guards in "All in one row". -/

namespace Arche.Lessons.Astra.ClaimsHard1.Guards

variable {G : Type*} [DecidableEq G] (edges : List (G × G))

def covers (p : Finset G) : Prop := ∀ e ∈ edges, e.1 ∈ p ∨ e.2 ∈ p

/-- One scan stops at the first corridor with both ends unguarded. -/
def scan (p : Finset G) : Option (G × G) :=
  edges.find? fun e => decide (e.1 ∉ p ∧ e.2 ∉ p)

lemma clear (p : Finset G) : scan edges p = none ↔ covers edges p := by
  simp [scan, covers, List.find?_eq_none, imp_iff_not_or]

/-- Record each complete case, including failures, alongside the number of
scans along its branch. The input c counts scans already performed. -/
def search : ℕ → Finset G → ℕ → List (Option (Finset G) × ℕ)
  | 0, p, c => [(if (scan edges p).isNone then some p else none, c + 1)]
  | k + 1, p, c =>
    match scan edges p with
    | none => [(some p, c + 1)]
    | some e =>
      search k (insert e.1 p) (c + 1) ++ search k (insert e.2 p) (c + 1)

lemma work (k : ℕ) (p : Finset G) (c : ℕ) :
    (search edges k p c).length ≤ 2 ^ k ∧
    ∀ z ∈ search edges k p c, z.2 ≤ c + k + 1 := by
  induction k generalizing p c with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    split
    · simp only [List.length_singleton, List.mem_singleton]
      refine ⟨Nat.one_le_pow _ _ (by decide), ?_⟩
      rintro _ rfl
      simp
    · next e _ =>
      obtain ⟨l, hl⟩ := ih (insert e.1 p) (c + 1)
      obtain ⟨r, hr⟩ := ih (insert e.2 p) (c + 1)
      rw [List.length_append, pow_succ]
      refine ⟨by omega, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with h|h
      · have := hl z h; omega
      · have := hr z h; omega

lemma sound (k : ℕ) (p : Finset G) (c : ℕ) {s : Finset G} {b : ℕ}
    (h : (some s, b) ∈ search edges k p c) : covers edges s ∧ s.card ≤ p.card + k := by
  induction k generalizing p c with
  | zero =>
    rw [search] at h
    cases hs : scan edges p with
    | none => simp [hs] at h; obtain ⟨rfl, -⟩ := h; exact ⟨(clear edges s).mp hs, by simp⟩
    | some e => simp [hs] at h
  | succ k ih =>
    rw [search] at h
    split at h
    · next hs =>
      simp at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨(clear edges s).mp hs, by omega⟩
    · next e _ =>
      rcases List.mem_append.mp h with h|h
      · obtain ⟨hc, hb⟩ := ih _ _ h
        exact ⟨hc, by have := Finset.card_insert_le e.1 p; omega⟩
      · obtain ⟨hc, hb⟩ := ih _ _ h
        exact ⟨hc, by have := Finset.card_insert_le e.2 p; omega⟩

/-- Follow a successful placement q through the tree. Each new room is
previously unguarded and so increases the number posted by exactly one. -/
lemma complete {q : Finset G} (hq : covers edges q)
    (k : ℕ) (p : Finset G) (c : ℕ) (hp : p ⊆ q) (hb : q.card ≤ p.card + k) :
    ∃ s b, (some s, b) ∈ search edges k p c := by
  induction k generalizing p c with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le hp (by simpa using hb)
    subst p
    exact ⟨q, c + 1, by simp [search, (clear edges q).mpr hq]⟩
  | succ k ih =>
    rw [search]
    cases hs : scan edges p with
    | none => exact ⟨p, c + 1, by simp⟩
    | some e =>
      have fresh : e.1 ∉ p ∧ e.2 ∉ p := by
        unfold scan at hs
        exact of_decide_eq_true (show decide (e.1 ∉ p ∧ e.2 ∉ p) = true from
          List.find?_some (p := fun a : G × G => decide (a.1 ∉ p ∧ a.2 ∉ p)) hs)
      have step (x : G) (hx : x ∈ q) (hn : x ∉ p) :
          ∃ s b, (some s, b) ∈ search edges k (insert x p) (c + 1) :=
        ih _ _ (Finset.insert_subset hx hp) (by rw [Finset.card_insert_of_notMem hn]; omega)
      rcases hq e (List.mem_of_find?_eq_some hs) with h|h
      · obtain ⟨s, b, hsb⟩ := step _ h fresh.1
        exact ⟨s, b, List.mem_append_left _ hsb⟩
      · obtain ⟨s, b, hsb⟩ := step _ h fresh.2
        exact ⟨s, b, List.mem_append_right _ hsb⟩

theorem few_guards (k : ℕ) :
    ((∃ s b, (some s, b) ∈ search edges k ∅ 0) ↔ ∃ s, covers edges s ∧ s.card ≤ k) ∧
    (search edges k ∅ 0).length ≤ 2 ^ k ∧
    ∀ z ∈ search edges k ∅ 0, z.2 ≤ k + 1 := by
  refine ⟨⟨?_, ?_⟩, by simpa using work edges k ∅ 0⟩
  · rintro ⟨s, b, h⟩
    exact ⟨s, by simpa using sound edges k ∅ 0 h⟩
  · rintro ⟨s, hc, hb⟩
    exact complete edges hc k ∅ 0 (Finset.empty_subset s) (by simpa)

end Arche.Lessons.Astra.ClaimsHard1.Guards
