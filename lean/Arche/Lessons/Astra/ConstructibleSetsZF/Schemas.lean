import Arche.Lessons.Astra.ConstructibleSetsZF.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Schemas

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory Arche.Lessons.ModelsOfSetTheory.Reflection
open Shared

universe u
variable {W : Ordinal.{u} → ZFSet.{u}} (T : Tower W)
include T

/-- Bound a family of least stages indexed by a set. No selection of
witnesses in the class is needed, even for a many-valued relation. -/
private lemma bounds {ι : Type*} [Small.{u} ι] (R : ι → Cls W → Prop) :
    ∃ β, ∀ i, (∃ x, R i x) → ∃ x, x.val ∈ W β ∧ R i x := by
  classical
  let P (i : ι) (α : Ordinal.{u}) := ∃ x : Cls W, x.val ∈ W α ∧ R i x
  let least (i : ι) := if h : ∃ α, P i α then
    WellFounded.min (wellFounded_lt (α := Ordinal.{u})) {α | P i α} h else 0
  obtain ⟨β, hβ⟩ := Ordinal.bddAbove_of_small (s := Set.range least)
  refine ⟨β, fun i ⟨x, hx⟩ => ?_⟩
  have ex : ∃ α, P i α := by
    obtain ⟨α, ha⟩ := x.property
    exact ⟨α, x, ha, hx⟩
  have least_mem : P i (least i) := by
    simp only [least, dite_eq_left ex]
    exact WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) {α | P i α} ex
  obtain ⟨y, hy, hr⟩ := least_mem
  exact ⟨y, T.mono (show least i ≤ β from hβ ⟨i, rfl⟩) hy, hr⟩

private lemma inside {x : ZFSet.{u}} {a : Cls W} (h : x ∈ a.val) : ∃ α, x ∈ W α := by
  obtain ⟨α, ha⟩ := a.property
  exact ⟨α, (T.tr α).mem_trans h ha⟩

/-- Step 3, replacement. Bound the least stages with a witness, over the
elements of the domain. The stage itself belongs to the next stage. -/
theorem replacement (n : ℕ) (φ : Language.set.Formula (Fin n ⊕ Fin 2)) :
    Cls W ⊨ set.replacement φ := by
  rw [set.realize_replacement]
  intro v a h
  let R (x : a.val) (y : Cls W) :=
    φ.Realize (Sum.elim v ![⟨x.val, inside T (a := a) x.property⟩, y])
  obtain ⟨β, hβ⟩ := bounds T R
  refine ⟨⟨W β, β + 1, T.self β⟩, fun x hx => ?_⟩
  exact hβ ⟨x.val, hx⟩ (h x hx).exists

/-- Step 3, power set. Only constructible subsets are required, so use the
ambient power set as the index set, ignoring nonconstructible entries. -/
theorem powerSet : Cls W ⊨ set.powerSet := by
  rw [set.realize_powerSet]
  intro a
  obtain ⟨β, hβ⟩ := bounds T (fun i : powerset a.val => fun y => y.val = i.val)
  refine ⟨⟨W β, β + 1, T.self β⟩, fun z hz => ?_⟩
  have hz' : z.val ∈ powerset a.val :=
    mem_powerset.mpr fun x hx => hz ⟨x, inside T (a := z) hx⟩ hx
  obtain ⟨y, hy, eq⟩ := hβ ⟨z.val, hz'⟩ ⟨z, rfl⟩
  change z.val ∈ W β
  exact (show y.val = z.val from eq) ▸ hy

/-- Reflect one formula, with the parameters and the argument relabelled
by a single finite ordinal to use the reflection principle. -/
private lemma reflect {α : Type} [Finite α] (φ : Language.set.Formula α) (a : Ordinal.{u}) :
    ∃ β, a < β ∧ ∀ v : α → W β, φ.Realize v ↔ φ.Realize (incl W β ∘ v) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨β, -, hβ, -, hr⟩ := reflection_a W (fun _ _ h => T.mono h) T.cont T.ne
    (fun _ : Fin 1 => ⟨n, φ.relabel e⟩) a
  refine ⟨β, hβ, fun v => ?_⟩
  have h : (φ.relabel e).Realize (v ∘ e.symm) ↔
      (φ.relabel e).Realize (incl W β ∘ (v ∘ e.symm)) := hr 0 _
  simpa [Function.comp_assoc] using h

omit T in
/-- A formula evaluated with fixed parameters defines a subset of a stage. -/
private lemma withParams {A : ZFSet.{u}} {n : ℕ}
    (φ : Language.set.Formula (Fin n ⊕ Fin 1)) (v : Fin n → A) :
    Dfb Set.univ (fun w : Fin 1 → A => φ.Realize (Sum.elim v w)) := by
  let c : Fin n → (Set.univ : Set A) := fun i => ⟨v i, Set.mem_univ _⟩
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel (Sum.map c id), ?_⟩
  ext w
  simp only [Set.mem_ofPred, Formula.realize_relabel, Sum.elim_comp_map]
  rfl

/-- Step 2. First bound the parameters, then reflect above that bound.
The defining predicate in the reflecting stage is membership in the
original set conjoined with the reflected formula. -/
theorem separation (n : ℕ) (φ : Language.set.Formula (Fin n ⊕ Fin 1)) :
    Cls W ⊨ set.separation φ := by
  rw [set.realize_separation]
  intro v a
  obtain ⟨δ, hδ⟩ := bounds T (fun i : Fin n => fun y => y = v i)
  obtain ⟨α, ha⟩ := a.property
  obtain ⟨β, hβ, hr⟩ := reflect T φ (max α δ)
  have haβ : a.val ∈ W β := T.mono ((le_max_left _ _).trans hβ.le) ha
  have hvβ (i : Fin n) : (v i).val ∈ W β := by
    obtain ⟨y, hy, rfl⟩ := hδ i ⟨v i, rfl⟩
    exact T.mono ((le_max_right _ _).trans hβ.le) hy
  let u : Fin n → W β := fun i => ⟨_, hvβ i⟩
  let s := a.val.sep fun x => ∃ y : Cls W, y.val = x ∧ φ.Realize (Sum.elim v ![y])
  have spec (x : Cls W) : x.val ∈ s ↔ x.val ∈ a.val ∧ φ.Realize (Sum.elim v ![x]) := by
    unfold s; rw [mem_sep]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨x, rfl, h⟩⟩
    rintro ⟨y, he, hy⟩
    exact (show y = x from Subtype.ext he) ▸ hy
  have hs : s ∈ W (β + 1) := by
    rw [T.next]
    refine ⟨fun _ h => (T.tr β).mem_trans (mem_sep.mp h).1 haβ, ?_⟩
    have hm : Dfb Set.univ (fun w : Fin 1 → W β => (w 0).val ∈ a.val) :=
      Dfb.mem (DfbF.proj 0) (DfbF.const (Set.mem_univ (⟨a.val, haβ⟩ : W β)))
    refine (hm.and (withParams φ u)).congr fun w => ?_
    have eq : incl W β ∘ Sum.elim u w = Sum.elim v ![incl W β (w 0)] := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => fin_cases i; rfl
    rw [hr, eq]
    exact spec (incl W β (w 0))
  exact ⟨⟨s, β + 1, hs⟩, spec⟩

end Arche.Lessons.Astra.ConstructibleSetsZF.Schemas
