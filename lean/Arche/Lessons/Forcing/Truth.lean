import Arche.Lessons.Forcing.Dense
import Mathlib.Tactic.DeriveCountable

/-! Forcing for formulas of propositional logic. -/

namespace Arche.Lessons.Forcing.Truth

open Set

universe u v w

/-- Formulas with the connectives `¬` and `∧`. -/
inductive Formula (V : Type v) : Type v
  | var : V → Formula V
  | neg : Formula V → Formula V
  | and : Formula V → Formula V → Formula V
  deriving Countable

namespace Formula
variable {V : Type v} {W : Type w}

/-- `φ ∨ ψ` abbreviates `¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : Formula V) : Formula V := neg (and (neg φ) (neg ψ))

/-- `φ → ψ` abbreviates `¬(φ ∧ ¬ψ)`. -/
def imp (φ ψ : Formula V) : Formula V := neg (and φ (neg ψ))

/-- Truth under a valuation of the variables. -/
def True (v : V → Prop) : Formula V → Prop
  | var A => v A
  | neg φ => ¬ φ.True v
  | and φ ψ => φ.True v ∧ ψ.True v

/-- A tautology is true under every valuation. -/
def Tautology (φ : Formula V) : Prop := ∀ v, φ.True v

lemma true_or (v : V → Prop) (φ ψ : Formula V) : (φ.or ψ).True v ↔ φ.True v ∨ ψ.True v := by
  simp only [or, True]; tauto

lemma true_imp (v : V → Prop) (φ ψ : Formula V) :
    (φ.imp ψ).True v ↔ (φ.True v → ψ.True v) := by
  simp only [imp, True]; tauto

/-- Rename the variables. -/
def map (i : W → V) : Formula W → Formula V
  | var A => var (i A)
  | neg φ => neg (φ.map i)
  | and φ ψ => and (φ.map i) (ψ.map i)

/-- The variables of a formula. -/
def vars : Formula V → Set V
  | var A => {A}
  | neg φ => φ.vars
  | and φ ψ => φ.vars ∪ ψ.vars

lemma vars_finite (φ : Formula V) : φ.vars.Finite := by
  induction φ with
  | var A => exact finite_singleton A
  | neg φ h => exact h
  | and φ ψ h k => exact h.union k

/-- A formula is a formula in its own variables. -/
lemma exists_restrict (S : Set V) (φ : Formula V) (h : φ.vars ⊆ S) :
    ∃ ψ : Formula S, ψ.map Subtype.val = φ := by
  induction φ with
  | var A => exact ⟨var ⟨A, h rfl⟩, rfl⟩
  | neg φ ih =>
    obtain ⟨ψ, rfl⟩ := ih h
    exact ⟨neg ψ, rfl⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, rfl⟩ := ih₁ (subset_union_left.trans h)
    obtain ⟨ψ₂, rfl⟩ := ih₂ (subset_union_right.trans h)
    exact ⟨and ψ₁ ψ₂, rfl⟩

lemma true_map (i : W → V) (v : V → Prop) (φ : Formula W) :
    (φ.map i).True v ↔ φ.True (v ∘ i) := by
  induction φ with
  | var A => rfl
  | neg φ h => exact not_congr h
  | and φ ψ h k => exact and_congr h k

end Formula

open Formula

variable {P : Type u} [PartialOrder P] {V : Type v} {W : Type w}

/-- The relation `p ⊩ φ`, for sets `‖A‖` given by `B`. -/
def Forces (B : V → Set P) : P → Formula V → Prop
  | p, .var A => ∀ q ≤ p, ∃ r ≤ q, r ∈ B A
  | p, .neg φ => ¬ ∃ q ≤ p, Forces B q φ
  | p, .and φ ψ => Forces B p φ ∧ Forces B p ψ

lemma forces_map (i : W → V) (B : V → Set P) (φ : Formula W) (p : P) :
    Forces B p (φ.map i) ↔ Forces (B ∘ i) p φ := by
  induction φ generalizing p with
  | var A => rfl
  | neg φ h => simp only [Formula.map, Forces, h]
  | and φ ψ h k => simp only [Formula.map, Forces, h, k]

/-- Step 1. Both claims of (a), by induction on the formula. -/
lemma down (B : V → Set P) (φ : Formula V) :
    (∀ p q, Forces B p φ → q ≤ p → Forces B q φ) ∧
      ∀ p, (∀ q ≤ p, ∃ r ≤ q, Forces B r φ) → Forces B p φ := by
  induction φ with
  | var A =>
    refine ⟨fun p q hp hq r hr => hp r (hr.trans hq), fun p h q hq => ?_⟩
    obtain ⟨r, hr, hf⟩ := h q hq
    obtain ⟨s, hs, hA⟩ := hf r le_rfl
    exact ⟨s, hs.trans hr, hA⟩
  | neg φ ih =>
    refine ⟨fun p q hp hq ⟨r, hr, hf⟩ => hp ⟨r, hr.trans hq, hf⟩, fun p h => ?_⟩
    by_contra hp
    obtain ⟨q, hq, hf⟩ := not_not.mp hp
    obtain ⟨r, hr, hn⟩ := h q hq
    exact hn ⟨r, le_rfl, ih.1 q r hf hr⟩
  | and φ ψ ih₁ ih₂ =>
    refine ⟨fun p q hp hq => ⟨ih₁.1 p q hp.1 hq, ih₂.1 p q hp.2 hq⟩, fun p h => ⟨?_, ?_⟩⟩
    · exact ih₁.2 p fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2.1⟩
    · exact ih₂.2 p fun q hq => (h q hq).imp fun r hr => ⟨hr.1, hr.2.2⟩

/-- Step 2. Every formula is decided somewhere below. -/
lemma dense_decide (B : V → Set P) (φ : Formula V) :
    IsDense {p | Forces B p φ ∨ Forces B p (neg φ)} := by
  intro p
  by_cases h : Forces B p (neg φ)
  · exact ⟨p, Or.inr h, le_rfl⟩
  · obtain ⟨q, hq, hf⟩ := not_not.mp h
    exact ⟨q, Or.inl hf, hq⟩

lemma not_both (B : V → Set P) (φ : Formula V) (p : P) :
    ¬ (Forces B p φ ∧ Forces B p (neg φ)) :=
  fun h => h.2 ⟨p, le_rfl, h.1⟩

/-- Step 2. The sets for the variables in (c) are dense. -/
lemma dense_var (B : V → Set P) (A : V) :
    IsDense {p | p ∈ B A ∨ Forces B p (neg (var A))} := by
  intro p
  by_cases h : Forces B p (neg (var A))
  · exact ⟨p, Or.inr h, le_rfl⟩
  · obtain ⟨q, hq, hf⟩ := not_not.mp h
    obtain ⟨r, hr, hA⟩ := hf q le_rfl
    exact ⟨r, Or.inl hA, hr.trans hq⟩

/-- Step 3. Truth is forced by a member of the filter. -/
lemma truth_iff (B : V → Set P) (hB : ∀ A p q, p ∈ B A → q ≤ p → q ∈ B A) {G : Set P}
    (hG : IsFilter G) (hd : ∀ φ, (G ∩ {p | Forces B p φ ∨ Forces B p (neg φ)}).Nonempty)
    (hv : ∀ A, (G ∩ {p | p ∈ B A ∨ Forces B p (neg (var A))}).Nonempty) (φ : Formula V) :
    φ.True (fun A => (G ∩ B A).Nonempty) ↔ ∃ p ∈ G, Forces B p φ := by
  have clash {φ : Formula V} {p q : P} (hp : p ∈ G) (hq : q ∈ G) (h : Forces B p φ)
      (k : Forces B q (neg φ)) : False := by
    obtain ⟨r, -, hrp, hrq⟩ := hG.down hp hq
    exact not_both B φ r ⟨(down B φ).1 p r h hrp, (down B (neg φ)).1 q r k hrq⟩
  induction φ with
  | var A =>
    constructor
    · rintro ⟨p, hp, hA⟩
      exact ⟨p, hp, fun q hq => ⟨q, le_rfl, hB A p q hA hq⟩⟩
    · rintro ⟨p, hp, hf⟩
      obtain ⟨q, hq, hA | hn⟩ := hv A
      · exact ⟨q, hq, hA⟩
      · exact (clash hp hq hf hn).elim
  | neg φ ih =>
    constructor
    · intro h
      obtain ⟨p, hp, hf | hn⟩ := hd φ
      · exact (h (ih.mpr ⟨p, hp, hf⟩)).elim
      · exact ⟨p, hp, hn⟩
    · rintro ⟨q, hq, hn⟩ h
      obtain ⟨p, hp, hf⟩ := ih.mp h
      exact clash hp hq hf hn
  | and φ ψ ih₁ ih₂ =>
    constructor
    · rintro ⟨h, k⟩
      obtain ⟨p, hp, hf⟩ := ih₁.mp h
      obtain ⟨q, hq, hg⟩ := ih₂.mp k
      obtain ⟨r, hr, hrp, hrq⟩ := hG.down hp hq
      exact ⟨r, hr, (down B φ).1 p r hf hrp, (down B ψ).1 q r hg hrq⟩
    · rintro ⟨p, hp, hf, hg⟩
      exact ⟨ih₁.mpr ⟨p, hp, hf⟩, ih₂.mpr ⟨p, hp, hg⟩⟩

/-- Step 4 for countably many variables, so countably many formulas. -/
lemma tautology_countable [Countable V] (B : V → Set P)
    (hB : ∀ A p q, p ∈ B A → q ≤ p → q ∈ B A) (φ : Formula V) (hφ : φ.Tautology) (p : P) :
    Forces B p φ := by
  by_contra hp
  have hq : ∃ q ≤ p, ∀ r ≤ q, ¬ Forces B r φ := by
    by_contra! h
    exact hp ((down B φ).2 p h)
  obtain ⟨q, -, hq⟩ := hq
  have hn : Forces B q (neg φ) := fun ⟨r, hr, hf⟩ => hq r hr hf
  obtain ⟨G, hG, hqG, hm⟩ := Dense.genericFilterCountable q
    (Sum.elim (fun ψ : Formula V => {p | Forces B p ψ ∨ Forces B p (neg ψ)})
      fun A : V => {p | p ∈ B A ∨ Forces B p (neg (var A))})
    (by rintro (ψ | A); exacts [dense_decide B ψ, dense_var B A])
  exact (truth_iff B hB hG (fun ψ => hm (.inl ψ)) (fun A => hm (.inr A)) (neg φ)).mpr
    ⟨q, hqG, hn⟩ (hφ _)

/-- Step 4. Keep only the finitely many variables of the formula. -/
lemma tautology (B : V → Set P) (hB : ∀ A p q, p ∈ B A → q ≤ p → q ∈ B A) (φ : Formula V)
    (hφ : φ.Tautology) (p : P) : Forces B p φ := by
  have := φ.vars_finite.countable.to_subtype
  obtain ⟨ψ, hψ⟩ := exists_restrict φ.vars φ Subset.rfl
  rw [← hψ, forces_map]
  refine tautology_countable _ (fun A => hB A.1) ψ (fun v => ?_) p
  have h : (ψ.map Subtype.val).True fun A => ∃ h : A ∈ φ.vars, v ⟨A, h⟩ := by
    rw [hψ]
    exact hφ _
  rw [true_map] at h
  convert h using 1
  ext A
  simp

/-- logic.forcing.truth.proof. Parts (a) to (d); the sets for the variables in (c) are dense
as well. -/
theorem truth [Nonempty P] (B : V → Set P) (hB : ∀ A p q, p ∈ B A → q ≤ p → q ∈ B A) :
    (∀ φ : Formula V, (∀ p q, Forces B p φ → q ≤ p → Forces B q φ) ∧
      ∀ p, (∀ q ≤ p, ∃ r ≤ q, Forces B r φ) → Forces B p φ) ∧
    (∀ φ : Formula V, IsDense {p | Forces B p φ ∨ Forces B p (neg φ)} ∧
      ∀ p, ¬ (Forces B p φ ∧ Forces B p (neg φ))) ∧
    (∀ A, IsDense {p | p ∈ B A ∨ Forces B p (neg (var A))}) ∧
    (∀ G : Set P, IsFilter G →
      (∀ φ, (G ∩ {p | Forces B p φ ∨ Forces B p (neg φ)}).Nonempty) →
      (∀ A, (G ∩ {p | p ∈ B A ∨ Forces B p (neg (var A))}).Nonempty) →
      ∀ φ : Formula V, φ.True (fun A => (G ∩ B A).Nonempty) ↔ ∃ p ∈ G, Forces B p φ) ∧
    ∀ φ : Formula V, φ.Tautology → ∀ p, Forces B p φ :=
  ⟨down B, fun φ => ⟨dense_decide B φ, not_both B φ⟩, dense_var B,
    fun _ hG hd hv φ => truth_iff B hB hG hd hv φ, tautology B hB⟩

end Arche.Lessons.Forcing.Truth
