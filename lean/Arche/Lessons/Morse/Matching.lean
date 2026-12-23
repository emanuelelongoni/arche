import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Arche.Lessons.Simplicial.Chains

/-! Matchings, arrows and discrete Morse functions on a finite simplicial complex
(top.morse.matching). The complexes are those of the folder `Simplicial`: their face family contains
the empty set, so a simplex is a nonempty face. -/
noncomputable section
namespace Arche.Lessons.Morse.Matching
open Relation
open Arche.Lessons.Simplicial.Chains (Complex)

variable {V : Type} [Finite V]

/-- The simplices of `K` are its nonempty faces. -/
def Simplex (K : Complex V) (s : Finset V) : Prop := s ∈ K.faces ∧ s.Nonempty

/-- `σ ≺ τ`: `σ` is a face of `τ` with one vertex less. -/
def Under (s t : Finset V) : Prop := s ⊆ t ∧ t.card = s.card + 1

/-- A matching is a set of disjoint pairs `(σ, τ)` of simplices with `σ ≺ τ`. -/
@[ext] structure SimplexMatching (K : Complex V) where
  pairs : Set (Finset V × Finset V)
  lower : ∀ p ∈ pairs, Simplex K p.1
  upper : ∀ p ∈ pairs, Simplex K p.2
  under : ∀ p ∈ pairs, Under p.1 p.2
  disjoint : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

variable {K : Complex V}

/-- A simplex without a partner. -/
def SimplexMatching.Critical (M : SimplexMatching K) (s : Finset V) : Prop :=
  Simplex K s ∧ ∀ p ∈ M.pairs, s ≠ p.1 ∧ s ≠ p.2

/-- An arrow goes down from `τ` to `σ` if they are not a pair, and up from `σ` to `τ` if they are. -/
def SimplexMatching.Arrow (M : SimplexMatching K) (x y : Finset V) : Prop :=
  (Simplex K x ∧ Simplex K y ∧ Under y x ∧ (y,x) ∉ M.pairs) ∨ (x,y) ∈ M.pairs

/-- There is no closed path along arrows. -/
def SimplexMatching.Acyclic (M : SimplexMatching K) : Prop := ∀ x, ¬ TransGen M.Arrow x x

/-- Forman's definition of a discrete Morse function. Only the values on simplices matter. -/
def IsMorse (K : Complex V) (f : Finset V → ℝ) : Prop :=
  ∀ s, Simplex K s →
    {t | Simplex K t ∧ Under s t ∧ f t ≤ f s}.Subsingleton ∧
    {v | Simplex K v ∧ Under v s ∧ f s ≤ f v}.Subsingleton

omit [Finite V] in
lemma Under.ne {s t : Finset V} (h : Under s t) : s ≠ t := by
  rintro rfl
  have := h.2
  omega

namespace SimplexMatching
variable (M : SimplexMatching K) {s t u : Finset V}

/-- The larger member of a pair is not the smaller member of a pair. -/
lemma notBoth (h : (s,t) ∈ M.pairs) : (t,u) ∉ M.pairs := by
  intro g
  by_cases e : (s,t) = (t,u)
  · exact (M.under _ h).ne (congrArg Prod.fst e)
  · exact (M.disjoint _ h _ g e).2.2.1 rfl

lemma sameUpper (h : (s,t) ∈ M.pairs) (g : (s,u) ∈ M.pairs) : t = u := by
  by_contra e
  exact (M.disjoint _ h _ g (fun a => e (congrArg Prod.snd a))).1 rfl

lemma sameLower (h : (s,t) ∈ M.pairs) (g : (u,t) ∈ M.pairs) : s = u := by
  by_contra e
  exact (M.disjoint _ h _ g (fun a => e (congrArg Prod.fst a))).2.2.2 rfl
end SimplexMatching

/-- If `ν ≺ σ ≺ τ`, there is another `σ'` with `ν ≺ σ' ≺ τ`. -/
lemma diamond {v s t : Finset V} (h : Under v s) (g : Under s t) (ht : Simplex K t) : ∃ r, r ≠ s ∧ Simplex K r ∧ Under v r ∧ Under r t := by
  classical
  obtain ⟨b,hb,bs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < t.card by have := g.2; omega)
  have bv : b ∉ v := fun e => bs (h.1 e)
  have sub : insert b v ⊆ t := Finset.insert_subset hb (h.1.trans g.1)
  have c := Finset.card_insert_of_notMem bv
  refine ⟨insert b v,fun e => bs (e ▸ Finset.mem_insert_self _ _),
    ⟨K.down ht.1 sub,Finset.insert_nonempty _ _⟩,⟨Finset.subset_insert _ _,c⟩,sub,?_⟩
  rw [c,g.2,h.2]

/-- Without closed paths, the number of points that can be reached decreases along each arrow. -/
lemma numbering {A : Type} [Finite A] (r : A → A → Prop) (h : ∀ x, ¬ TransGen r x x) :
    ∃ f : A → ℕ, ∀ x y, r x y → f y < f x := by
  refine ⟨fun x => {y | TransGen r x y}.ncard,fun x y e => ?_⟩
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine (Set.ssubset_iff_of_subset fun z hz => TransGen.head e hz).mpr ⟨y,.single e,h y⟩

end Arche.Lessons.Morse.Matching
