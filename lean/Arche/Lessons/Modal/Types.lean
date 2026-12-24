import Arche.Lessons.Modal.Basic

/-!
# Finitely many types

The certificate of `logic.modal.types.proof`.
-/

namespace Arche.Lessons.Modal.Types

open Basic Basic.Fm
open scoped Classical

universe u
variable {α : Type u} {L : Set (Fm α)} {Φ Δ Θ : Finset (Fm α)} {A B C D : Fm α}

/-- `B` is consistent with respect to `L` if `¬ B` is not in `L`. -/
def Consistent (L : Set (Fm α)) (B : Fm α) : Prop := neg B ∉ L

/-- The conjunction of all `A ∈ Δ` and all `¬ A` with `A ∈ Φ \ Δ`. -/
noncomputable def chi (Φ Δ : Finset (Fm α)) : Fm α :=
  conj (Δ.toList ++ (Φ \ Δ).toList.map neg)

/-- A type is a subset `Δ` of `Φ` with a consistent `chi Φ Δ`. -/
def IsType (L : Set (Fm α)) (Φ Δ : Finset (Fm α)) : Prop := Δ ⊆ Φ ∧ Consistent L (chi Φ Δ)

lemma eval_chi (e : α → Prop) (b : Fm α → Prop) :
    eval e b (chi Φ Δ) ↔ (∀ A ∈ Δ, eval e b A) ∧ ∀ A ∈ Φ, A ∉ Δ → ¬ eval e b A := by
  simp only [chi, eval_conj, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun A m => h A (.inl m), fun A m n => h (neg A) (.inr ⟨A, ⟨m, n⟩, rfl⟩)⟩
  · rintro ⟨h, k⟩ _ (m | ⟨A, ⟨m, n⟩, rfl⟩)
    exacts [h _ m, k A m n]

/-- There are at most `2 ^ |Φ|` types. -/
lemma types_finite (L : Set (Fm α)) (Φ : Finset (Fm α)) :
    {Δ | IsType L Φ Δ}.Finite ∧ {Δ | IsType L Φ Δ}.ncard ≤ 2 ^ Φ.card := by
  have s : {Δ | IsType L Φ Δ} ⊆ ↑Φ.powerset := fun Δ h => by simpa using h.1
  refine ⟨Φ.powerset.finite_toSet.subset s, ?_⟩
  have := Set.ncard_le_ncard s Φ.powerset.finite_toSet
  rwa [Set.ncard_coe_finset, Finset.card_powerset] at this

/-- Step 1: the disjunction of all `chi Φ Δ` is a tautology, that is, each assignment makes one of
them true, the one for the set of all true formulas in `Φ`. -/
lemma cases_exhaust (Φ : Finset (Fm α)) (e : α → Prop) (b : Fm α → Prop) :
    ∃ Δ ∈ Φ.powerset, eval e b (chi Φ Δ) := by
  refine ⟨Φ.filter (eval e b), by simp, (eval_chi e b).mpr ⟨fun A m => ?_, fun A m n t => ?_⟩⟩
  · exact (Finset.mem_filter.mp m).2
  · exact n (Finset.mem_filter.mpr ⟨m, t⟩)

/-- Step 1, part (a). -/
lemma exists_type (h : IsNormal L) (Φ : Finset (Fm α)) (c : Consistent L B) :
    ∃ Δ, IsType L Φ Δ ∧ Consistent L (and (chi Φ Δ) B) := by
  by_contra! n
  have all : ∀ Δ ∈ Φ.powerset, neg (and (chi Φ Δ) B) ∈ L := by
    intro Δ m
    by_cases t : IsType L Φ Δ
    · exact not_not.mp (n Δ t)
    · have : neg (chi Φ Δ) ∈ L := by
        by_contra k
        exact t ⟨Finset.mem_powerset.mp m, k⟩
      exact h.cons1 this fun e b x => by simp only [eval_neg, eval_and] at *; tauto
  refine c (h.cons (Φ.powerset.toList.map fun Δ => neg (and (chi Φ Δ) B)) ?_ fun e b k => ?_)
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨Δ, m, rfl⟩
    exact all Δ m
  · obtain ⟨Δ, m, t⟩ := cases_exhaust Φ e b
    have := k _ (List.mem_map.mpr ⟨Δ, Finset.mem_toList.mpr m, rfl⟩)
    simp only [eval_neg, eval_and] at this ⊢
    exact fun x => this ⟨t, x⟩

/-- If `A ∈ Δ`, then `chi Φ Δ → A` is a tautology. -/
lemma taut_mem (Φ : Finset (Fm α)) (m : A ∈ Δ) : Taut (imp (chi Φ Δ) A) :=
  fun e b t => ((eval_chi e b).mp t).1 A m

/-- If `A ∈ Φ \ Δ`, then `chi Φ Δ → ¬ A` is a tautology. -/
lemma taut_not_mem (m : A ∈ Φ) (n : A ∉ Δ) : Taut (imp (chi Φ Δ) (neg A)) :=
  fun e b t => ((eval_chi e b).mp t).2 A m n

/-- Step 2, part (b), membership. -/
lemma mem_iff (h : IsNormal L) (t : IsType L Φ Δ) (m : A ∈ Φ) :
    A ∈ Δ ↔ imp (chi Φ Δ) A ∈ L := by
  refine ⟨fun k => h.taut (taut_mem Φ k), fun k => ?_⟩
  by_contra n
  exact t.2 (h.cons2 k (h.taut (taut_not_mem m n)) fun e b x y z => y z (x z))

/-- Step 2, part (b), the false. -/
lemma bot_notMem (h : IsNormal L) (t : IsType L Φ Δ) : bot ∉ Δ :=
  fun m => t.2 (h.taut (taut_mem Φ m))

/-- Step 2, part (b), implications. -/
lemma imp_mem_iff (h : IsNormal L) (cl : Closed Φ) (t : IsType L Φ Δ) (m : imp A B ∈ Φ) :
    imp A B ∈ Δ ↔ A ∉ Δ ∨ B ∈ Δ := by
  obtain ⟨mA, mB⟩ := cl.imp m
  constructor
  · intro k
    by_cases a : A ∈ Δ
    · refine .inr ((mem_iff h t mB).mpr (h.taut fun e b x => ?_))
      exact taut_mem Φ k e b x (taut_mem Φ a e b x)
    · exact .inl a
  · intro k
    by_contra n
    have a : A ∈ Δ := (mem_iff h t mA).mpr (h.taut fun e b x => by
      have := taut_not_mem m n e b x
      simp only [eval_neg, eval_imp] at this; tauto)
    have nb : B ∉ Δ := fun mb => t.2 (h.taut fun e b x => by
      have := taut_not_mem m n e b x
      have := taut_mem Φ mb e b x
      simp only [eval_neg, eval_imp] at *; tauto)
    exact k.elim (· a) nb

/-- Step 3, part (c). -/
lemma exists_seen (h : IsNormal L) (Φ Δ : Finset (Fm α)) (c : imp (chi Φ Δ) (box C) ∈ L)
    (d : imp (chi Φ Δ) (box D) ∉ L) :
    ∃ Θ, IsType L Φ Θ ∧ Consistent L (and (and (chi Φ Θ) C) (neg D)) := by
  have con : Consistent L (and C (neg D)) := by
    intro n
    have cd : imp C D ∈ L := h.cons1 n fun e b x => by
      simp only [eval_neg, eval_and, eval_imp] at *; tauto
    exact d (h.trans c (h.box_mono cd))
  obtain ⟨Θ, t, k⟩ := exists_type h Φ con
  exact ⟨Θ, t, fun n => k (h.cons1 n fun e b x => by
    simp only [eval_neg, eval_and] at *; tauto)⟩

/-- Step 4, part (d), first half. -/
lemma mem_of_consistent (h : IsNormal L) (c : Consistent L (and (chi Φ Θ) C)) (m : A ∈ Φ)
    (k : imp C A ∈ L) : A ∈ Θ := by
  by_contra n
  exact c (h.cons2 k (h.taut (taut_not_mem m n)) fun e b x y => by
    simp only [eval_neg, eval_and, eval_imp] at *; tauto)

/-- Step 4, part (d), second half. -/
lemma notMem_of_consistent (h : IsNormal L) (c : Consistent L (and (chi Φ Θ) C))
    (k : imp C (neg A) ∈ L) : A ∉ Θ := by
  intro m
  exact c (h.cons2 k (h.taut (taut_mem Φ m)) fun e b x y => by
    simp only [eval_neg, eval_and, eval_imp] at *; tauto)

/-- `logic.modal.types.proof`: the bound on the number of types and parts (a) to (d), for every
normal logic `L` and every finite set `Φ` that is closed under parts. -/
theorem types {L : Set (Fm α)} (h : IsNormal L) {Φ : Finset (Fm α)} (cl : Closed Φ) :
    ({Δ | IsType L Φ Δ}.Finite ∧ {Δ | IsType L Φ Δ}.ncard ≤ 2 ^ Φ.card) ∧
    (∀ B, Consistent L B → ∃ Δ, IsType L Φ Δ ∧ Consistent L (and (chi Φ Δ) B)) ∧
    (∀ Δ, IsType L Φ Δ →
      (∀ A ∈ Φ, (A ∈ Δ ↔ imp (chi Φ Δ) A ∈ L)) ∧ bot ∉ Δ ∧
      ∀ A B, imp A B ∈ Φ → (imp A B ∈ Δ ↔ A ∉ Δ ∨ B ∈ Δ)) ∧
    (∀ Δ, IsType L Φ Δ → ∀ C D, imp (chi Φ Δ) (box C) ∈ L → imp (chi Φ Δ) (box D) ∉ L →
      ∃ Θ, IsType L Φ Θ ∧ Consistent L (and (and (chi Φ Θ) C) (neg D))) ∧
    (∀ Θ, IsType L Φ Θ → ∀ C, Consistent L (and (chi Φ Θ) C) →
      (∀ A ∈ Φ, imp C A ∈ L → A ∈ Θ) ∧ ∀ A ∈ Φ, imp C (neg A) ∈ L → A ∉ Θ) :=
  ⟨types_finite L Φ, fun _ c => exists_type h Φ c,
    fun _ t => ⟨fun _ m => mem_iff h t m, bot_notMem h t, fun _ _ m => imp_mem_iff h cl t m⟩,
    fun Δ _ _ _ c d => exists_seen h Φ Δ c d,
    fun _ _ _ c => ⟨fun _ m k => mem_of_consistent h c m k,
      fun _ _ k => notMem_of_consistent h c k⟩⟩

end Arche.Lessons.Modal.Types
