import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Parts

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.AddPieces

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Cones Fans Parts

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-- The receiving group for the alternating face relation. -/
abbrev A (n : ℕ) (X : Type*) [TopologicalSpace X] (x : X) :=
  Additive (Group.Abelianization (π_ (n+1) X x))

def ab (a : π_ (n+1) X x) : A n X x := Additive.ofMul (Group.Abelianization.of a)

lemma ab_mul (a b : π_ (n+1) X x) : ab (a*b) = ab a + ab b :=
  congrArg Additive.ofMul (map_mul Group.Abelianization.of a b)

lemma ab_one : ab (1 : π_ (n+1) X x) = 0 := rfl

variable (T : Chart (n+1)) (j : Fin (n+3)) (f : Fin (n+3) → Disk x (n+2))

def symb (v : Disk x (n+2)) := ab (piClass T v)

lemma symb_null : symb T (emptyDisk x _) = 0 := rfl

def single (i : Fin (n+3)) (v : Disk x (n+2)) := part j (fun _ => v) {i}

lemma alone (i : Fin (n+3)) : part j f {i} = single j i (f i) := by
  apply fan_same
  intro l _
  by_cases e : l = i
  · rw [e]
  · simp [e]

lemma single_empty (i : Fin (n+3)) : single j i (emptyDisk x _) = emptyDisk x _ :=
  Parts.none _ _ _ (fun _ _ => rfl)

theorem disjoint_sum (s : Finset (Fin (n+3))) (w : j ∉ s) :
    symb T (part j f s) = ∑ i ∈ s, symb T (single j i (f i)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases lt_trichotomy s.card 1 with l | l | l
    · obtain rfl := Finset.card_eq_zero.mp (show s.card = 0 by omega)
      rw [Parts.none j f _ (by simp),symb_null,Finset.sum_empty]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp l
      rw [alone,Finset.sum_singleton]
    obtain ⟨U,L,⟨a,u⟩,⟨b,v⟩,dj,rfl,e⟩ := Parts.split T j f s w l
    have lU : U ⊂ U ∪ L := (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨b,Finset.mem_union.mpr (.inr v),fun t => Finset.disjoint_left.mp dj t v⟩
    have lL : L ⊂ U ∪ L := (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
      ⟨a,Finset.mem_union.mpr (.inl u),Finset.disjoint_left.mp dj u⟩
    rw [Finset.sum_union dj,← ih _ lU (fun t => w (lU.1 t)),
      ← ih _ lL (fun t => w (lL.1 t))]
    exact (congrArg ab e).trans (ab_mul _ _)

lemma relation (τ : C(Δ (n+3),X)) (faces : ∀ i, τ.comp (face i) = (f i).1) :
    symb T (f j) = ∑ i ∈ Finset.univ.erase j, symb T (single j i (f i)) := by
  rw [← disjoint_sum T j f _ (Finset.notMem_erase _ _),
    sparse _ _ _ (by intro i ne; simp [ne])]
  exact congrArg ab ((class_iff _ _ _).mpr (coning j f τ faces))

lemma adjacent (i : Fin (n+3)) (τ : C(Δ (n+3),X))
    (faces : ∀ k, τ.comp (face k) = (f k).1)
    (w : ∀ k, k ≠ j → k ≠ i → f k = emptyDisk x _) :
    piClass T (f j) = piClass T (single j i (f i)) := by
  rw [← alone j f i,sparse j f _ (fun k a b => w k a (by simpa using b))]
  exact (class_iff _ _ _).mpr (coning j f τ faces)
