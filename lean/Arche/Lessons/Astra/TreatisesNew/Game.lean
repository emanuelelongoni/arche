import Mathlib.ModelTheory.Order
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.TreatisesNew.Game

open FirstOrder FirstOrder.Language

section
local instance : Language.order.Structure ℝ := orderStructure ℝ
local instance : Language.order.Structure ℚ := orderStructure ℚ
local instance : Language.order.OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩
local instance : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩

theorem realRat : ElementarilyEquivalent Language.order ℝ ℚ := by
  rw [ElementarilyEquivalent, ← dlo_isComplete.eq_complete_theory,
    ← dlo_isComplete.eq_complete_theory]
end

/- An arbitrary relational vocabulary, including relations of arity zero. -/
variable {R : Type} {ar : R → ℕ} {k n : ℕ}

structure World {R : Type} (ar : R → ℕ) where
  carrier : Type
  rel : ∀ r : R, (Fin (ar r) → carrier) → Prop

abbrev Atom {R : Type} (ar : R → ℕ) (k : ℕ) :=
  (Fin k × Fin k) ⊕ (Σ r : R, Fin (ar r) → Fin k)

def observe (M : World ar) (x : Fin k → M.carrier) : Atom ar k → Prop
  | .inl (i,j) => x i = x j
  | .inr ⟨r,t⟩ => M.rel r (x ∘ t)

/-- The first index bounds quantifier depth, the second is the number of variables.
Finite conjunction (including the empty conjunction), negation and existence suffice. -/
inductive Form {R : Type} (ar : R → ℕ) : ℕ → ℕ → Type
  | atom {n k : ℕ} : Atom ar k → Form ar n k
  | neg {n k : ℕ} : Form ar n k → Form ar n k
  | conj {n k : ℕ} (r : ℕ) : (Fin r → Form ar n k) → Form ar n k
  | ex {n k : ℕ} : Form ar n (k+1) → Form ar (n+1) k

def holds (M : World ar) : ∀ {n k}, Form ar n k → (Fin k → M.carrier) → Prop
  | _, _, .atom t, x => observe M x t
  | _, _, .neg p, x => ¬ holds M p x
  | _, _, .conj _ ps, x => ∀ i, holds M (ps i) x
  | _, _, .ex p, x => ∃ a : M.carrier, holds M p (Fin.cons a x)

def atomic (M N : World ar) (x : Fin k → M.carrier) (y : Fin k → N.carrier) :=
  ∀ t, observe M x t ↔ observe N y t

def win (M N : World ar) : ℕ → ∀ {k}, (Fin k → M.carrier) → (Fin k → N.carrier) → Prop
  | 0, _, x, y => atomic M N x y
  | n+1, _, x, y => atomic M N x y ∧
    (∀ a, ∃ b, win M N n (Fin.cons a x) (Fin.cons b y)) ∧
    (∀ b, ∃ a, win M N n (Fin.cons a x) (Fin.cons b y))

variable {M N : World ar} {x : Fin k → M.carrier} {y : Fin k → N.carrier}

theorem sound (p : Form ar n k) (h : win M N n x y) : holds M p x ↔ holds N p y := by
  induction p with
  | @atom d j t =>
    rw [holds, holds]
    cases d <;> simp only [win] at h
    · exact h t
    · exact h.1 t
  | neg p ih => rw [holds, holds, ih h]
  | conj r ps ih => rw [holds, holds]; exact forall_congr' fun i => ih i h
  | ex p ih =>
    rw [holds, holds]
    rw [win] at h
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h.2.1 a
      exact ⟨b, (ih hb).mp ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := h.2.2 b
      exact ⟨a, (ih ha).mpr hb⟩

/-- A recursively constructed finite family of tests, uniform in the structures. -/
def Test {R : Type} (ar : R → ℕ) : ℕ → ℕ → Type
  | 0, k => Atom ar k
  | n+1, k => Atom ar k ⊕ Set (Test ar n (k+1))

instance testFinite (n k : ℕ) [Finite R] : Finite (Test ar n k) := by
  induction n generalizing k with
  | zero => rw [Test]; unfold Atom; infer_instance
  | succ n ih =>
    rw [Test]
    have := ih (k+1)
    unfold Atom
    infer_instance

noncomputable def describe {I : Type} [Finite I] (p : I → Form ar n k) (s : Set I) :
    Form ar n k := by
  classical
  letI := Fintype.ofFinite I
  exact .conj (Fintype.card I) fun j =>
    let i := (Fintype.equivFin I).symm j
    if i ∈ s then p i else .neg (p i)

theorem description {I : Type} [Finite I] (p : I → Form ar n k) (s : Set I) :
    holds M (describe p s) x ↔ ∀ i, holds M (p i) x ↔ i ∈ s := by
  classical
  let := Fintype.ofFinite I
  simp only [describe, holds]
  rw [← (Fintype.equivFin I).forall_congr_right]
  simp only [Equiv.symm_apply_apply]
  apply forall_congr'
  intro i
  split <;> simp_all [holds]

theorem finiteTests [Finite R] (n k : ℕ) :
    ∃ p : Test ar n k → Form ar n k, ∀ (M N : World ar)
      (x : Fin k → M.carrier) (y : Fin k → N.carrier),
      (∀ i, holds M (p i) x ↔ holds N (p i) y) → win M N n x y := by
  induction n generalizing k with
  | zero =>
    rw [Test]
    refine ⟨Form.atom, fun M N x y h => ?_⟩
    simpa [win, atomic, holds] using h
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (k+1)
    rw [Test]
    refine ⟨Sum.elim Form.atom (fun s => Form.ex (describe p s)), fun M N x y h => ?_⟩
    rw [win]
    refine ⟨fun t => ?_, fun a => ?_, fun b => ?_⟩
    · simpa [holds] using h (.inl t)
    · let s := {i | holds M (p i) (Fin.cons a x)}
      have e := h (.inr s)
      simp only [Sum.elim_inr, holds, description] at e
      obtain ⟨b, hb⟩ := e.mp ⟨a, fun _ => Iff.rfl⟩
      exact ⟨b, hp M N _ _ (fun i => (hb i).symm)⟩
    · let s := {i | holds N (p i) (Fin.cons b y)}
      have e := h (.inr s)
      simp only [Sum.elim_inr, holds, description] at e
      obtain ⟨a, ha⟩ := e.mpr ⟨b, fun _ => Iff.rfl⟩
      exact ⟨a, hp M N _ _ ha⟩

theorem gameIff [Finite R] : win M N n x y ↔
    ∀ p : Form ar n k, holds M p x ↔ holds N p y := by
  refine ⟨fun h p => sound p h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := finiteTests (ar := ar) n k
  exact hp M N _ _ fun i => h (p i)
#check Prod.Lex.le_iff
#check Prod.Lex.lt_iff
#check Prod.Lex.toLex_add
#synth IsOrderedAddMonoid (ℤ ×ₗ ℤ)
#check Finset.exists_max_image
#check Set.Finite.exists_maximalFor
#check Set.exists_max_image
#check Fin.cases
#check Fin.cons_zero
#check Fin.cons_succ
