import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! The procedure of comb.probabilistic.resampling for prepared lists of values, and the tree that
belongs to each time (step 1 of the proof). -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.ResamplingTrees
/-! ### The procedure -/

variable {ι E : Type} [Fintype E] [LinearOrder E] {Z : ι → Type}
  (v : E → Finset ι) (bad : E → Set (∀ z, Z z))

/-- The prepared lists: for each variable `z` an infinite list of values. -/
abbrev Table (Z : ι → Type) := ∀ p : ι × ℕ, Z p.1

/-- The current values, if `c z` new choices have been made for `z`. -/
def current (ω : Table Z) (c : ι → ℕ) : ∀ z, Z z := fun z => ω (z, c z)

/-- The first event that happens for the given values, if there is one. -/
def first (σ : ∀ z, Z z) : Option E :=
  if h : (univ.filter fun A => σ ∈ bad A).Nonempty then
    some ((univ.filter fun A => σ ∈ bad A).min' h) else none

/-- The number of new choices for each variable before the time `t`. -/
def counters (ω : Table Z) : ℕ → ι → ℕ
  | 0 => 0
  | t + 1 => fun z => counters ω t z +
      if ∃ A, first bad (current ω (counters ω t)) = some A ∧ z ∈ v A then 1 else 0

/-- The event that is taken at the time `t`; `none` means that the procedure has stopped. -/
def taken (ω : Table Z) (t : ℕ) : Option E := first bad (current ω (counters v bad ω t))

lemma first_some {σ : ∀ z, Z z} {A : E} (h : first bad σ = some A) : σ ∈ bad A := by
  unfold first at h
  split_ifs at h with n
  have := min'_mem _ n
  rw [Option.some.inj h] at this
  exact (mem_filter.mp this).2

lemma first_none {σ : ∀ z, Z z} (h : first bad σ = none) (A : E) : σ ∉ bad A := by
  unfold first at h
  split_ifs at h with n
  intro hA
  exact n ⟨A, by simp [hA]⟩

lemma stays (ω : Table Z) (t : ℕ) (h : taken v bad ω t = none) (s : ℕ) :
    taken v bad ω (t + s) = none := by
  induction s with
  | zero => exact h
  | succ s ih =>
    have : counters v bad ω (t + s + 1) = counters v bad ω (t + s) := by
      funext z
      have e : first bad (current ω (counters v bad ω (t + s))) = none := ih
      simp [counters, e]
    rw [← Nat.add_assoc, taken, this]; exact ih

/-! ### Trees

A vertex is the list of the labels on the way from it to the root. -/

/-- The set `D⁺(B)`. -/
def Dplus (B : E) : Finset E := univ.filter fun C => C = B ∨ ¬ Disjoint (v B) (v C)

/-- The set `D(B)`. -/
def D (B : E) : Finset E := univ.filter fun C => C ≠ B ∧ ¬ Disjoint (v B) (v C)

lemma Dplus_eq (B : E) : Dplus v B = insert B (D v B) := by
  ext C; simp only [Dplus, D, mem_filter, mem_univ, true_and, mem_insert]; tauto

lemma self_mem (B : E) : B ∈ Dplus v B := by simp [Dplus]

lemma shared {B C : E} {z : ι} (hB : z ∈ v B) (hC : z ∈ v C) : C ∈ Dplus v B := by
  simp only [Dplus, mem_filter, mem_univ, true_and]
  exact Or.inr (not_disjoint_iff.mpr ⟨z, hB, hC⟩)

/-- The label of a vertex, in a tree with the root label `A`. -/
def label (A : E) (w : List E) : E := w.headD A

/-- A finite tree with the root labelled `A` in which the label of a child of `B` is in `D⁺(B)`.
Different children of a vertex have different labels, since they are different lists. -/
structure IsTree (A : E) (τ : Finset (List E)) : Prop where
  root : [A] ∈ τ
  child : ∀ w ∈ τ, w = [A] ∨ ∃ C, ∃ u ∈ τ, w = C :: u ∧ C ∈ Dplus v (label A u)

/-- The vertices to which an event `C` can be attached. -/
def places (A : E) (τ : Finset (List E)) (C : E) : Finset (List E) :=
  τ.filter fun w => C ∈ Dplus v (label A w)

/-- Attach `C` to a deepest possible vertex, or leave it out. -/
def attach (A : E) (τ : Finset (List E)) (C : E) : Finset (List E) :=
  if h : (places v A τ C).Nonempty then
    insert (C :: (exists_max_image _ List.length h).choose) τ else τ

/-- The two cases of `attach`; the new vertex is deeper than every possible place. -/
lemma attach_cases (A : E) (τ : Finset (List E)) (C : E) :
    ((∀ w ∈ τ, C ∉ Dplus v (label A w)) ∧ attach v A τ C = τ) ∨
    ∃ u ∈ τ, C ∈ Dplus v (label A u) ∧ attach v A τ C = insert (C :: u) τ ∧ C :: u ∉ τ ∧
      ∀ w ∈ τ, C ∈ Dplus v (label A w) → w.length < (C :: u).length := by
  unfold attach
  split_ifs with h
  · right
    obtain ⟨hu, max⟩ := (exists_max_image _ List.length h).choose_spec
    set u := (exists_max_image _ List.length h).choose
    have deep : ∀ w ∈ τ, C ∈ Dplus v (label A w) → w.length < (C :: u).length := fun w hw hC =>
      Nat.lt_succ_of_le (max w (mem_filter.mpr ⟨hw, hC⟩))
    exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2, rfl,
      fun hn => lt_irrefl _ (deep _ hn (self_mem v C)), deep⟩
  · left
    exact ⟨fun w hw hC => h ⟨w, mem_filter.mpr ⟨hw, hC⟩⟩, rfl⟩

/-- The tree `τ(t)` after the times `t - 1, …, t - k` have been treated, for the sequence `c` of
the events that are taken. -/
def grow (A : E) (c : ℕ → E) (t : ℕ) : ℕ → Finset (List E)
  | 0 => {[A]}
  | k + 1 => attach v A (grow A c t k) (c (t - (k + 1)))

/-- The tree `τ(t)`. -/
def history (A : E) (c : ℕ → E) (t : ℕ) : Finset (List E) := grow v A c t t

lemma grow_tree (A : E) (c : ℕ → E) (t k : ℕ) : IsTree v A (grow v A c t k) := by
  induction k with
  | zero => exact ⟨by simp [grow], fun w hw => Or.inl (by simpa [grow] using hw)⟩
  | succ k ih =>
    rw [grow]
    rcases attach_cases v A (grow v A c t k) (c (t - (k + 1))) with ⟨_, e⟩ | ⟨u, hu, hC, e, _⟩
    · rw [e]; exact ih
    · rw [e]
      refine ⟨mem_insert_of_mem ih.root, fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl | hw
      · exact Or.inr ⟨_, u, mem_insert_of_mem hu, rfl, hC⟩
      · rcases ih.child w hw with h | ⟨C, u', hu', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨C, u', mem_insert_of_mem hu', h⟩

/-- Labels at one depth share no variable. -/
def Proper (A : E) (τ : Finset (List E)) : Prop :=
  ∀ w ∈ τ, ∀ u ∈ τ, w ≠ u → ∀ z, z ∈ v (label A w) → z ∈ v (label A u) → w.length ≠ u.length

lemma grow_proper (A : E) (c : ℕ → E) (t k : ℕ) : Proper v A (grow v A c t k) := by
  induction k with
  | zero =>
    intro w hw u hu h
    simp only [grow, mem_singleton] at hw hu
    exact absurd (hw.trans hu.symm) h
  | succ k ih =>
    rw [grow]
    rcases attach_cases v A (grow v A c t k) (c (t - (k + 1))) with ⟨_, e⟩ | ⟨p, _, _, e, _, deep⟩
    · rw [e]; exact ih
    · rw [e]
      intro w hw u hu h z hz hz'
      rcases mem_insert.mp hw with rfl | hw <;> rcases mem_insert.mp hu with rfl | hu
      · exact absurd rfl h
      · exact (deep u hu (shared v hz' hz)).ne'
      · exact (deep w hw (shared v hz hz')).ne
      · exact ih w hw u hu h z hz hz'

/-- The number of vertices deeper than `w` whose labels contain the variable `z`. -/
def deeper (A : E) (τ : Finset (List E)) (w : List E) (z : ι) : ℕ :=
  (τ.filter fun u => w.length < u.length ∧ z ∈ v (label A u)).card

/-- The number of the times before `s` whose event contains `z`. -/
def before (c : ℕ → E) (s : ℕ) (z : ι) : ℕ := ((range s).filter fun i => z ∈ v (c i)).card

omit [Fintype E] [LinearOrder E] in
lemma before_succ (c : ℕ → E) (s : ℕ) (z : ι) :
    before v c (s + 1) z = before v c s z + if z ∈ v (c s) then 1 else 0 := by
  unfold before
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- Each vertex `w` belongs to a time `s`, and the earlier events with a variable of its label are
the deeper vertices with this variable and the events that have not been treated yet. -/
lemma grow_times (A : E) (c : ℕ → E) (t : ℕ) (hA : c t = A) (k : ℕ) (hk : k ≤ t) :
    ∀ w ∈ grow v A c t k, ∃ s ≤ t, label A w = c s ∧ ∀ z ∈ v (label A w),
      before v c s z = before v c (t - k) z + deeper v A (grow v A c t k) w z := by
  induction k with
  | zero =>
    intro w hw
    simp only [grow, mem_singleton] at hw
    subst hw
    refine ⟨t, le_rfl, by simp [label, hA], fun z _ => ?_⟩
    simp [deeper, grow, filter_singleton]
  | succ k ih =>
    have ih := ih (by omega)
    set s := t - (k + 1) with hs
    have hs' : t - k = s + 1 := by omega
    rw [hs'] at ih
    rw [grow]
    rcases attach_cases v A (grow v A c t k) (c s) with ⟨no, e⟩ | ⟨p, _, _, e, new, deep⟩
    · rw [e]
      intro w hw
      obtain ⟨r, hr, hl, h⟩ := ih w hw
      refine ⟨r, hr, hl, fun z hz => ?_⟩
      have : z ∉ v (c s) := fun h => no w hw (shared v hz h)
      rw [h z hz, before_succ]; simp [this]
    · rw [e]
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · refine ⟨s, by omega, rfl, fun z hz => ?_⟩
        have : deeper v A (insert (c s :: p) (grow v A c t k)) (c s :: p) z = 0 := by
          unfold deeper
          rw [card_eq_zero, filter_eq_empty_iff]
          rintro u hu ⟨h1, h2⟩
          rcases mem_insert.mp hu with rfl | hu
          · exact lt_irrefl _ h1
          · exact lt_asymm h1 (deep u hu (shared v h2 hz))
        rw [this, Nat.add_zero]
      · obtain ⟨r, hr, hl, h⟩ := ih w hw
        refine ⟨r, hr, hl, fun z hz => ?_⟩
        rw [h z hz, before_succ]
        unfold deeper
        rw [filter_insert]
        have hlabel : label A (c s :: p) = c s := rfl
        by_cases hC : z ∈ v (c s)
        · rw [ite_eq_left hC, ite_eq_left ⟨deep w hw (shared v hz hC), by rwa [hlabel]⟩,
            card_insert_of_notMem (by simp [new])]
          omega
        · rw [ite_eq_right hC, ite_eq_right (by rw [hlabel]; tauto)]
          omega

/-- The label of the root occurs in `τ(t)` as often as it has been taken. -/
lemma grow_count (A : E) (c : ℕ → E) (t : ℕ) (k : ℕ) (hk : k ≤ t) :
    ((grow v A c t k).filter fun w => label A w = A).card =
      1 + ((Ico (t - k) t).filter fun i => c i = A).card := by
  induction k with
  | zero => simp [grow, filter_singleton, label]
  | succ k ih =>
    have ih := ih (by omega)
    set s := t - (k + 1) with hs
    have hs' : t - k = s + 1 := by omega
    rw [hs'] at ih
    rw [grow, ← Finset.insert_Ico_add_one_left_eq_Ico (show s < t by omega), filter_insert]
    rcases attach_cases v A (grow v A c t k) (c s) with ⟨no, e⟩ | ⟨p, _, _, e, new, _⟩
    · have : c s ≠ A := by
        intro h
        exact no [A] (grow_tree v A c t k).root (by rw [h]; exact self_mem v A)
      rw [e, ite_eq_right this, ih]
    · rw [e, filter_insert]
      have hlabel : label A (c s :: p) = c s := rfl
      rw [hlabel]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp [new]), card_insert_of_notMem (by simp), ih]; omega
      · exact ih

/-- Step 1. The trees of different times at which `A` is taken are different. -/
lemma step1 (A : E) (c : ℕ → E) (s t : ℕ) (hst : s < t) (hs : c s = A) :
    history v A c s ≠ history v A c t := by
  intro h
  have e := congrArg (fun τ => (τ.filter fun w => label A w = A).card) h
  simp only [history] at e
  rw [grow_count v A c s s le_rfl, grow_count v A c t t le_rfl, Nat.sub_self, Nat.sub_self] at e
  have : ((Ico 0 s).filter fun i => c i = A) ⊂ (Ico 0 t).filter fun i => c i = A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro i; simp only [mem_filter, mem_Ico]; rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
    · intro h
      have : s ∈ (Ico 0 s).filter fun i => c i = A := h ▸ by simp [hst, hs]
      simp at this
  have := card_lt_card this
  omega

end Arche.Lessons.Probabilistic.ResamplingTrees
