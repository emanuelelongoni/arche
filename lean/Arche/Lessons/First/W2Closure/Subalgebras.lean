import Arche.Lessons.First.W2Laws.Values
import Mathlib.Order.Closure

/-! # The closures that come from operations

Closure operators on a set `X` are Mathlib's `ClosureOperator (Set X)`. The closed sets are the `C`
with `c C = C`. Atom: `alg.closure.subalgebras.proof`. -/

namespace Arche.Lessons.First.W2Closure.Subalgebras
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Laws.Shared
open Arche.Lessons.First.W2Laws.Values
universe s u

/-! ## Closure operators and intersection-closed families -/

section families
variable {X : Type u}

/-- The closed sets of a closure operator. -/
def closedSets (c : ClosureOperator (Set X)) : Set (Set X) := {C | c C = C}

/-- `grp.order.intersection-structure`. The intersection of each subfamily is a member; for the
empty subfamily it is `X`. -/
def InterClosed (𝓕 : Set (Set X)) : Prop := ∀ 𝓖 ⊆ 𝓕, ⋂₀ 𝓖 ∈ 𝓕

/-- `grp.order.algebraic-closure-operator`. The closure of `S` is the union of the closures of the
finite subsets of `S`. -/
def Algebraic (c : ClosureOperator (Set X)) : Prop :=
  ∀ S, c S = ⋃ F ∈ {F : Set X | F ⊆ S ∧ F.Finite}, c F

/-- Closures of subsets always lie in the closure, so one inclusion is enough. -/
lemma algebraic_iff {c : ClosureOperator (Set X)} :
    Algebraic c ↔ ∀ S, ∀ b ∈ c S, ∃ F : Set X, F.Finite ∧ F ⊆ S ∧ b ∈ c F := by
  constructor
  · intro h S b hb
    rw [h S] at hb
    obtain ⟨F, ⟨hFS, hF⟩, hbF⟩ := Set.mem_iUnion₂.mp hb
    exact ⟨F, hF, hFS, hbF⟩
  · intro h S
    apply Set.Subset.antisymm
    · intro b hb
      obtain ⟨F, hF, hFS, hbF⟩ := h S b hb
      exact Set.mem_iUnion₂.mpr ⟨F, ⟨hFS, hF⟩, hbF⟩
    · exact Set.iUnion₂_subset fun F hF => c.monotone hF.1

/-- `grp.order.closure-operator`, 2. The closure operator of an intersection-closed family. -/
def ofFamily (𝓕 : Set (Set X)) (h𝓕 : InterClosed 𝓕) : ClosureOperator (Set X) :=
  .mk' (fun S => ⋂₀ {C ∈ 𝓕 | S ⊆ C})
    (fun _ _ h => Set.sInter_subset_sInter fun _ hC => ⟨hC.1, h.trans hC.2⟩)
    (fun _ => Set.subset_sInter fun _ hC => hC.2)
    (fun _ => Set.sInter_subset_of_mem ⟨h𝓕 _ fun _ hC => hC.1, Set.Subset.rfl⟩)

lemma ofFamily_apply {𝓕 : Set (Set X)} (h𝓕 : InterClosed 𝓕) (S : Set X) :
    ofFamily 𝓕 h𝓕 S = ⋂₀ {C ∈ 𝓕 | S ⊆ C} := rfl

lemma closedSets_ofFamily {𝓕 : Set (Set X)} (h𝓕 : InterClosed 𝓕) :
    closedSets (ofFamily 𝓕 h𝓕) = 𝓕 := by
  ext C
  constructor
  · intro (h : ⋂₀ {D ∈ 𝓕 | C ⊆ D} = C)
    rw [← h]
    exact h𝓕 _ fun _ hD => hD.1
  · intro hC
    exact Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨hC, Set.Subset.rfl⟩)
      (Set.subset_sInter fun _ hD => hD.2)

/-- `grp.order.closure-operator`, 1. The closure is the least closed set around `S`. -/
lemma apply_eq (c : ClosureOperator (Set X)) (S : Set X) :
    c S = ⋂₀ {C ∈ closedSets c | S ⊆ C} := by
  apply Set.Subset.antisymm
  · exact Set.subset_sInter fun C hC => (c.monotone hC.2).trans_eq hC.1
  · exact Set.sInter_subset_of_mem ⟨c.idempotent S, c.le_closure S⟩

/-- `grp.order.closure-operator`, 1. The closed sets are an intersection-closed family. -/
lemma interClosed (c : ClosureOperator (Set X)) : InterClosed (closedSets c) := fun _ h𝓖 =>
  Set.Subset.antisymm
    (Set.subset_sInter fun _ hC =>
      (c.monotone (Set.sInter_subset_of_mem hC)).trans_eq (h𝓖 hC))
    (c.le_closure _)

end families

/-! ## Step 1: the subalgebras of an algebra -/

/-- The subsets of `A` that are subalgebras. -/
def subalgebras {σ : Signature.{s}} (A : Alg.{s,u} σ) : Set (Set A) := {C | ∃ U : Subalg A, U.set = C}

/-- Step 1. Intersections of subalgebras are subalgebras. -/
lemma interClosed_subalgebras {σ : Signature.{s}} (A : Alg.{s,u} σ) :
    InterClosed (subalgebras A) := by
  intro 𝓖 h𝓖
  choose U hU using h𝓖
  refine ⟨interAlg fun C : 𝓖 => U C.2, ?_⟩
  change ⋂ C : 𝓖, (U C.2).set = _
  rw [Set.sInter_eq_iInter]
  exact Set.iInter_congr fun C => hU C.2

/-- Step 1. `⟨S⟩` is the intersection of all members of the family that contain `S`. -/
lemma gen_eq {σ : Signature.{s}} {A : Alg.{s,u} σ} (S : Set A) :
    (gen S).set = ⋂₀ {C ∈ subalgebras A | S ⊆ C} := by
  apply Set.Subset.antisymm
  · rintro b hb _ ⟨⟨U, rfl⟩, hS⟩
    exact gen_le U hS hb
  · exact Set.sInter_subset_of_mem ⟨⟨gen S, rfl⟩, subset_gen S⟩

/-- Step 1, part (a). -/
lemma generation {σ : Signature.{s}} (A : Alg.{s,u} σ) :
    ∃ c : ClosureOperator (Set A), closedSets c = subalgebras A ∧ (∀ S, c S = (gen S).set) ∧
      Algebraic c := by
  have e (S : Set A) : ofFamily _ (interClosed_subalgebras A) S = (gen S).set := (gen_eq S).symm
  refine ⟨ofFamily _ (interClosed_subalgebras A), closedSets_ofFamily _, e, ?_⟩
  refine algebraic_iff.mpr fun S b hb => ?_
  rw [e] at hb
  obtain ⟨F, hF, hFS, hbF⟩ := finitely_many S b hb
  exact ⟨F, hF, hFS, by rwa [e]⟩

/-! ## Steps 2 to 4: an algebra for a closure operator -/

section birkhoffFrink
variable {X : Type u} (c : ClosureOperator (Set X))

/-- Step 2. A symbol `s_{u,b}` for each `n`, each list `u` of `n` elements and each `b` in the
closure of the list. -/
def sig : Signature.{u} where
  Sym := Σ n : ℕ, {p : (Fin n → X) × X // p.2 ∈ c (Set.range p.1)}
  places := Sigma.fst

open Classical in
/-- Step 2. The operation `s_{u,b}`: the constant `b` for `n = 0`; for `n ≥ 1` it has the value `b`
at `u` and the first entry elsewhere. -/
noncomputable def oper : (n : ℕ) → (Fin n → X) → X → (Fin n → X) → X
  | 0, _, b, _ => b
  | _ + 1, u, b, x => if x = u then b else x 0

/-- Step 2. The algebra with the set `X`. -/
noncomputable def alg : Alg.{u,u} (sig c) := ⟨X, fun t => oper t.1 t.2.1.1 t.2.1.2⟩

lemma oper_self : ∀ (n : ℕ) (u : Fin n → X) (b : X), oper n u b u = b
  | 0, _, _ => rfl
  | _ + 1, _, _ => ite_eq_left rfl

/-- Step 3. The value is `b`, and the entries are `u`, or it is the first entry. -/
lemma oper_cases : ∀ (n : ℕ) (u : Fin n → X) (b : X) (x : Fin n → X),
    (oper n u b x = b ∧ x = u) ∨ ∃ i, oper n u b x = x i
  | 0, _, _, _ => .inl ⟨rfl, funext fun i => i.elim0⟩
  | _ + 1, u, b, x => by
    by_cases h : x = u
    · exact .inl ⟨ite_eq_left h, h⟩
    · exact .inr ⟨0, ite_eq_right h⟩

/-- Step 3. Every closed set is a subalgebra. -/
lemma closed_mem {C : Set X} (hC : C ∈ closedSets c) : C ∈ subalgebras (alg c) := by
  refine ⟨⟨C, ?_⟩, rfl⟩
  rintro ⟨n, ⟨u, b⟩, hb⟩ x hx
  change Fin n → X at x
  change ∀ i : Fin n, x i ∈ C at hx
  change oper n u b x ∈ C
  rcases oper_cases n u b x with ⟨h, rfl⟩ | ⟨i, h⟩
  · rw [h]
    have : c (Set.range x) ⊆ c C := c.monotone (Set.range_subset_iff.mpr hx)
    exact (this.trans_eq hC) hb
  · rw [h]
    exact hx i

/-- A finite set is the set of the entries of a list. -/
lemma exists_list {F : Set X} (hF : F.Finite) : ∃ (n : ℕ) (u : Fin n → X), Set.range u = F := by
  have := hF.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  refine ⟨n, fun i => (e.symm i : X), ?_⟩
  exact (e.symm.surjective.range_comp (fun z : F => (z : X))).trans Subtype.range_coe

/-- Step 4. Every subalgebra is a closed set, if `c` is algebraic. -/
lemma mem_closed (hc : Algebraic c) {C : Set X} (h : C ∈ subalgebras (alg c)) :
    C ∈ closedSets c := by
  obtain ⟨U, rfl⟩ := h
  refine Set.Subset.antisymm (fun b hb => ?_) (c.le_closure _)
  obtain ⟨F, hF, hFU, hbF⟩ := algebraic_iff.mp hc _ b hb
  obtain ⟨n, u, rfl⟩ := exists_list hF
  have := U.closed ⟨n, (u, b), hbF⟩ u fun i => hFU ⟨i, rfl⟩
  have e : (alg c).op ⟨n, (u, b), hbF⟩ u = b := oper_self n u b
  rwa [e] at this

end birkhoffFrink

/-- `alg.closure.subalgebras.proof`. (a) The subalgebras of `A` are an intersection-closed family,
and `S ↦ ⟨S⟩` is its closure operator; it is algebraic. (b) For an algebraic closure operator `c` on
`X` there are operations on the set `X` for which `c S = ⟨S⟩` for all `S`, and the subalgebras are
the closed sets of `c`. -/
theorem subalgebras_closure :
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ), InterClosed (subalgebras A) ∧
      ∃ c : ClosureOperator (Set A), closedSets c = subalgebras A ∧ (∀ S, c S = (gen S).set) ∧
        Algebraic c ∧ ∀ S, ∀ b ∈ (gen S).set, ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ b ∈ (gen F).set) ∧
    ∀ (X : Type u) (c : ClosureOperator (Set X)), Algebraic c →
      ∃ (σ : Signature.{u}) (op : ∀ t : σ.Sym, (Fin (σ.places t) → X) → X),
        (∀ S : Set X, c S = (gen (A := ⟨X, op⟩) S).set) ∧
        closedSets c = subalgebras (⟨X, op⟩ : Alg.{u,u} σ) := by
  refine ⟨fun σ A => ⟨interClosed_subalgebras A, ?_⟩, fun X c hc => ?_⟩
  · obtain ⟨c, h, e, alg⟩ := generation A
    exact ⟨c, h, e, alg, finitely_many⟩
  · have h : closedSets c = subalgebras (alg c) :=
      Set.Subset.antisymm (fun _ => closed_mem c) fun _ => mem_closed c hc
    refine ⟨sig c, (alg c).op, fun S => ?_, h⟩
    -- the least closed set around `S` is the least subalgebra around `S`
    have e := apply_eq c S
    rw [h] at e
    exact e.trans (gen_eq (A := alg c) S).symm

end Arche.Lessons.First.W2Closure.Subalgebras
