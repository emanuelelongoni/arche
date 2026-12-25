import Arche.Lessons.First.W2Laws.Reading
import Arche.Lessons.First.W2Laws.Shared
import Mathlib.Data.Set.Countable

/-! # What a set of elements generates

The subalgebra `gen S` is the intersection of all subalgebras that contain `S`. It consists of the
values of terms at elements of `S`. -/

namespace Arche.Lessons.First.W2Laws.Values
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Laws.Shared
universe s u v x y

variable {σ : Signature.{s}} {A : Alg.{s,u} σ}

/-! ## Step 1 -/

/-- Step 1. The whole algebra is a subalgebra that contains `S`. -/
def whole (A : Alg.{s,u} σ) : Subalg A := ⟨Set.univ, fun _ _ _ => trivial⟩

lemma subset_gen (S : Set A) : S ⊆ (gen S).set :=
  fun _ ha => Set.mem_iInter.mpr fun U => U.2 ha

/-- Step 1. `gen S` lies in every subalgebra that contains `S`. -/
lemma gen_le {S : Set A} (U : Subalg A) (h : S ⊆ U.set) : (gen S).set ⊆ U.set :=
  Set.iInter_subset (fun U : {U : Subalg A // S ⊆ U.set} => U.1.set) ⟨U, h⟩

/-! ## Step 2 -/

/-- The set `V` of the values of terms at elements of `S`, the image of `T(S) → A`. -/
def values (S : Set A) : Subalg A := (evaluation (σ := σ) (fun z : S => (z : A))).range

/-- Step 2. `U` contains the values of terms at its elements, by induction on the term. -/
lemma value_mem {X : Type x} (U : Subalg A) (a : X → A) (h : ∀ z, a z ∈ U.set) (t : Term σ X) :
    value a t ∈ U.set := by
  induction t with
  | var z => exact h z
  | app c t ih => exact U.closed c _ ih

/-- Step 2. `⟨S⟩ = V`. -/
lemma gen_eq_values (S : Set A) : (gen S).set = (values S).set := by
  apply Set.Subset.antisymm
  · -- `V` is a subalgebra, and it contains `S`, because variables are terms
    exact gen_le (values S) fun a ha => ⟨Term.var ⟨a, ha⟩, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact value_mem (gen S) _ (fun z => subset_gen S z.2) t

/-! ## Step 3 -/

/-- The variables that occur in a term. -/
def occ {X : Type x} : Term σ X → Set X
  | .var z => {z}
  | .app _ t => ⋃ i, occ (t i)

lemma occ_finite {X : Type x} (t : Term σ X) : (occ t).Finite := by
  induction t with
  | var z => exact Set.finite_singleton z
  | app c t ih => exact Set.finite_iUnion ih

/-- The value of a term lies in every subalgebra that contains the values of the variables that
occur in it. -/
lemma value_mem_of_occ {X : Type x} (U : Subalg A) (a : X → A) (t : Term σ X)
    (h : ∀ z ∈ occ t, a z ∈ U.set) : value a t ∈ U.set := by
  induction t with
  | var z => exact h z rfl
  | app c t ih => exact U.closed c _ fun i => ih i fun z hz => h z (Set.mem_iUnion.mpr ⟨i, hz⟩)

/-- Step 3. Finitely many elements of `S` suffice for each element of `⟨S⟩`. -/
lemma finitely_many (S : Set A) (b : A) (hb : b ∈ (gen S).set) :
    ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ b ∈ (gen F).set := by
  rw [gen_eq_values] at hb
  obtain ⟨t, rfl⟩ := hb
  refine ⟨(fun z : S => (z : A)) '' occ t, (occ_finite t).image _, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · exact value_mem_of_occ (gen _) _ t fun z hz => subset_gen _ ⟨z, hz, rfl⟩

/-- Another set of names for the variables. -/
def rename {X : Type x} {Y : Type y} (e : X → Y) : Term σ X → Term σ Y :=
  value (A := T σ Y) fun z => Term.var (e z)

lemma value_rename {X : Type x} {Y : Type y} (e : X → Y) (a : Y → A) (t : Term σ X) :
    value a (rename e t) = value (fun z => a (e z)) t :=
  (evaluation a).map_value (A := T σ Y) (fun z => Term.var (e z)) t

/-- `⟨S⟩` is the set of the values `t(x₁, …, xₘ)` with `x₁, …, xₘ ∈ S`. -/
lemma mem_gen_iff (S : Set A) (b : A) :
    b ∈ (gen S).set ↔ ∃ (m : ℕ) (t : Term σ (Fin m)) (a : Fin m → A), (∀ i, a i ∈ S) ∧
      value a t = b := by
  constructor
  · intro hb
    obtain ⟨F, hF, hFS, hbF⟩ := finitely_many S b hb
    rw [gen_eq_values] at hbF
    obtain ⟨t, rfl⟩ := hbF
    have := hF.to_subtype
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin F
    refine ⟨m, rename e t, fun i => (e.symm i : A), fun i => hFS (e.symm i).2, ?_⟩
    refine (value_rename e _ t).trans ?_
    exact congrArg (fun a => value a t) (funext fun z => by rw [e.symm_apply_apply])
  · rintro ⟨m, t, a, ha, rfl⟩
    exact value_mem (gen S) a (fun i => subset_gen S (ha i)) t

/-! ## Step 4 -/

/-- Step 4. `f(⟨S⟩) = ⟨f(S)⟩`. -/
lemma image_gen {B : Alg.{s,v} σ} (f : Hom A B) (S : Set A) :
    f '' (gen S).set = (gen (f '' S)).set := by
  apply Set.Subset.antisymm
  · -- the inverse image of `⟨f(S)⟩` contains `S`
    exact Set.image_subset_iff.mpr
      (gen_le (preimage f (gen (f '' S))) fun a ha => subset_gen _ ⟨a, ha, rfl⟩)
  · exact gen_le (image f (gen S)) (Set.image_mono (subset_gen S))

/-! ## Step 5 -/

/-- Step 5. There are countably many finite words over a countable alphabet. -/
lemma countable_words (L : Type x) [Countable L] : (Set.univ : Set (List L)).Countable := by
  -- for each length `n` there are countably many
  have h (n : ℕ) : (Set.range fun w : Fin n → L => List.ofFn w).Countable := Set.countable_range _
  refine (Set.countable_iUnion h).mono fun w _ => ?_
  exact Set.mem_iUnion.mpr ⟨w.length, w.get, List.ofFn_get w⟩

/-- Step 5. Terms are such words. -/
lemma countable_terms (X : Type x) [Countable X] [Countable σ.Sym] : Countable (Term σ X) := by
  have : Countable (List (Reading.Letter σ X)) := Set.countable_univ_iff.mp (countable_words _)
  exact (Subtype.val_injective.comp Reading.word_injective).countable

/-- Step 5. There are at most as many values as terms. -/
lemma countable_gen (S : Set A) (hS : S.Countable) [Countable σ.Sym] : (gen S).set.Countable := by
  have := hS.to_subtype
  have := countable_terms (σ := σ) S
  rw [gen_eq_values]
  exact Set.countable_range (value fun z : S => (z : A))

/-- `alg.laws.values.proof`. The intersection `gen S` of all subalgebras that contain `S` (a) is a
subalgebra that contains `S` and lies in every other one; (b) is the set of values of terms at
elements of `S`, and the image of the only homomorphism `T(S) → A` that sends each variable `z ∈ S`
to `z`; (c) each of its elements lies in `gen F` for a finite `F ⊆ S`; (d) homomorphisms respect it;
(e) it is countable if `S` and the set of symbols are. -/
theorem generated (S : Set A) :
    ((∃ U : Subalg A, S ⊆ U.set) ∧
      (gen S).set = (⋂ U : {U : Subalg A // S ⊆ U.set}, U.1.set) ∧ S ⊆ (gen S).set ∧
      ∀ U : Subalg A, S ⊆ U.set → (gen S).set ⊆ U.set) ∧
    ((∀ b, b ∈ (gen S).set ↔ ∃ (m : ℕ) (t : Term σ (Fin m)) (a : Fin m → A), (∀ i, a i ∈ S) ∧
        value a t = b) ∧
      ∃ h : Hom (T σ S) A, (∀ z : S, h (Term.var z) = z) ∧ (gen S).set = Set.range h ∧
        ∀ g : Hom (T σ S) A, (∀ z : S, g (Term.var z) = z) → g = h) ∧
    (∀ b ∈ (gen S).set, ∃ F : Set A, F.Finite ∧ F ⊆ S ∧ b ∈ (gen F).set) ∧
    (∀ (B : Alg.{s,v} σ) (f : Hom A B), f '' (gen S).set = (gen (f '' S)).set) ∧
    (S.Countable → Countable σ.Sym → (gen S).set.Countable) := by
  refine ⟨⟨⟨whole A, Set.subset_univ S⟩, rfl, subset_gen S, gen_le⟩, ⟨mem_gen_iff S, evaluation _, fun _ => rfl,
    gen_eq_values S, fun g hg => ?_⟩, finitely_many S, fun _ f => image_gen f S,
    fun hS _ => countable_gen S hS⟩
  ext t
  exact (evaluation_unique g t).trans (congrArg (fun a => value a t) (funext hg))

end Arche.Lessons.First.W2Laws.Values
