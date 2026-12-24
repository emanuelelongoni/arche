import Arche.Lessons.Modal.Finite
import Mathlib.Topology.Closure

/-!
# The box as interior

The certificate of `logic.modal.topology.proof`.
-/

namespace Arche.Lessons.Modal.Topology

open Basic Basic.Fm

universe u v
variable {α : Type u}

/-- The set `[A]` for given sets `[p]`. -/
def interp {X : Type v} [TopologicalSpace X] (P : α → Set X) : Fm α → Set X
  | var p => P p
  | bot => ∅
  | imp A B => (interp P A)ᶜ ∪ interp P B
  | box A => interior (interp P A)

/-- `A` holds in the space `X`. -/
def Holds (X : Type v) [TopologicalSpace X] (A : Fm α) : Prop :=
  ∀ P : α → Set X, interp P A = Set.univ

section space
variable {X : Type v} [TopologicalSpace X] (P : α → Set X)

lemma interp_neg (A : Fm α) : interp P (neg A) = (interp P A)ᶜ := Set.union_empty _

/-- `[◇ A]` is the closure of `[A]`. -/
lemma interp_dia (A : Fm α) : interp P (dia A) = closure (interp P A) := by
  rw [dia, interp_neg, interp, interp_neg, closure_eq_compl_interior_compl]

/-- `[A → B]` is the whole space exactly if `[A] ⊆ [B]`. -/
lemma interp_imp_univ (A B : Fm α) :
    interp P (imp A B) = Set.univ ↔ interp P A ⊆ interp P B := by
  simp only [interp, Set.eq_univ_iff_forall, Set.mem_union, Set.mem_compl_iff, Set.subset_def]
  exact forall_congr' fun x => by tauto

/-- For each point `x`, the condition `x ∈ [A]` respects `bot` and `imp`. -/
lemma eval_interp (x : X) (A : Fm α) :
    eval (fun p => x ∈ P p) (fun B => x ∈ interp P (box B)) A ↔ x ∈ interp P A := by
  induction A with
  | var | bot | box => rfl
  | imp A B i j =>
    rw [eval_imp, i, j]
    simp only [interp, Set.mem_union, Set.mem_compl_iff]
    tauto

/-- Step 1: the formulas with `[A] = X` form a normal logic. -/
lemma interp_normal : IsNormal {A : Fm α | interp P A = Set.univ} where
  taut t := Set.eq_univ_of_forall fun x => (eval_interp P x _).mp (t _ _)
  mp {A B} a b := by
    have s := (interp_imp_univ P A B).mp b
    rw [Set.mem_ofPred_eq] at a
    exact Set.univ_subset_iff.mp (a ▸ s)
  nec {A} a := by
    rw [Set.mem_ofPred_eq] at a ⊢
    rw [interp, a, interior_univ]
  axK A B := by
    refine (interp_imp_univ P _ _).mpr fun x m => ?_
    by_cases n : x ∈ interior (interp P A)
    · refine .inr ?_
      -- The set `((X \ S) ∪ T)° ∩ S°` is open and contained in `T`.
      have o : IsOpen (interior ((interp P A)ᶜ ∪ interp P B) ∩ interior (interp P A)) :=
        isOpen_interior.inter isOpen_interior
      refine mem_interior.mpr ⟨_, ?_, o, m, n⟩
      rintro y ⟨a, b⟩
      exact (interior_subset a).resolve_left fun k => k (interior_subset b)
    · exact .inl n

/-- Step 1: every theorem of `S4` holds in every space. -/
lemma S4_holds {A : Fm α} (h : A ∈ (S4 : Set (Fm α))) : Holds X A := fun P =>
  S4_subset (interp_normal P)
    (fun _ => (interp_imp_univ P _ _).mpr interior_subset)
    (fun _ => (interp_imp_univ P _ _).mpr (interior_maximal subset_rfl isOpen_interior)) h
end space

/-! ### Step 2 -/

/-- The open sets are those that contain with a state all states that it sees. -/
abbrev frameTopology {W : Type v} (R : W → W → Prop) : TopologicalSpace W where
  IsOpen S := ∀ w ∈ S, ∀ v, R w v → v ∈ S
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ a b w m v r := ⟨a w m.1 v r, b w m.2 v r⟩
  isOpen_sUnion _ h w := fun ⟨S, s, m⟩ v r => ⟨S, s, h S s w m v r⟩

/-- The interior of `S` is the set of all states that see only states in `S`. -/
lemma interior_frame {W : Type v} (R : W → W → Prop) (r : ∀ w, R w w)
    (t : ∀ u v w, R u v → R v w → R u w) (S : Set W) :
    @interior W (frameTopology R) S = {w | ∀ v, R w v → v ∈ S} := by
  let _ := frameTopology R
  apply Set.Subset.antisymm
  · intro w m v a
    obtain ⟨U, s, o, k⟩ := mem_interior.mp m
    exact s (o w k v a)
  · refine interior_maximal (fun w m => m w (r w)) ?_
    exact fun w m v a x b => m x (t w v x a b)

/-- Step 2: `[A]` is the set of the states at which `A` is true. -/
lemma interp_frame {W : Type v} (R : W → W → Prop) (r : ∀ w, R w w)
    (t : ∀ u v w, R u v → R v w → R u w) (V : α → Set W) (A : Fm α) :
    @interp α W (frameTopology R) V A = {w | Truth R V w A} := by
  let _ := frameTopology R
  induction A with
  | var | bot => rfl
  | imp A B i j =>
    ext w
    simp only [interp, i, j, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, truth_imp]
    tauto
  | box A i => rw [interp, i, interior_frame R r t]; rfl

/-! ### Step 3 -/

/-- `logic.modal.topology.proof`: the diamond is the closure, and the theorems of `S4` are the
formulas that hold in all nonempty (finite) topological spaces. -/
theorem topology :
    (∀ (X : Type v) [TopologicalSpace X] (P : α → Set X) (A : Fm α),
      interp P (dia A) = closure (interp P A)) ∧
    ∀ A : Fm α,
      [A ∈ (S4 : Set (Fm α)),
        ∀ (X : Type u) [Nonempty X] [TopologicalSpace X], Holds X A,
        ∀ (X : Type u) [Nonempty X] [_root_.Finite X] [TopologicalSpace X], Holds X A].TFAE := by
  classical
  refine ⟨fun X _ P A => interp_dia P A, fun A => ?_⟩
  tfae_have 1 → 2 := fun h X _ _ => S4_holds h
  tfae_have 2 → 3 := fun h X _ _ _ => h X
  tfae_have 3 → 1 := by
    intro h
    refine ((Finite.partB A).out 1 3).mpr ?_
    intro W _ _ R r t _ V w
    have := @h W _ _ (frameTopology R) V
    rw [interp_frame R r t] at this
    exact Set.eq_univ_iff_forall.mp this w
  tfae_finish

end Arche.Lessons.Modal.Topology
