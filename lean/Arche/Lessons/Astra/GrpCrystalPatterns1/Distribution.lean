import Arche.Lessons.Astra.GrpCrystalPatterns1.Bundles
import Arche.Lessons.Astra.GrpCrystalPatterns1.Rows

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows

def orders : ℕ → List ℕ
  | 2 => [2,2,2,2]
  | 3 => [3,3,3]
  | 4 => [4,4,2]
  | 6 => [6,3,2]
  | _ => []

variable {Γ : Group2} {m : ℕ} {b : Grid}

lemma first (l : List ℕ) (u : l ∈ ({[2,2,2,2],[3,3,3],[4,4,2],[6,3,2]} : Set (List ℕ)))
    (e : l.head? = some m) : orders m = l := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with rfl|rfl|rfl|rfl <;> simp only [List.head?_cons,Option.some.injEq] at e <;>
    subst m <;> rfl

lemma enumerate {l : ℕ} (e : Fin l ≃ O Γ) (j : ℕ) :
    (direct Γ j).ncard = (List.ofFn (Count.orbitOrder ∘ e)).count j := by
  rw [List.count_ofFn,← Set.ncard_coe_finset,
    ← Set.ncard_preimage_of_injective_subset_range (s := direct Γ j) e.injective
      (by rw [e.surjective.range_eq]; exact Set.subset_univ _)]
  congr 1
  ext i
  simp [direct]

theorem direct_orders (h : IsCrystallographic Γ) (p : pointGroup (half Γ) = C m)
    (u : 0 < m) (j : ℕ) :
    (direct Γ j).ncard = (orders m).count j := by
  by_cases hm : m = 1
  · subst m
    have e : direct Γ j = ∅ := by
      ext a
      obtain ⟨x,⟨g,m,ne,f⟩,_⟩ := id_surj a
      have b : lin g ∈ pointGroup (half Γ) := ⟨_,m,rfl⟩
      rw [p] at b
      exact False.elim (Count.lin_ne_one ne f (one_case b))
    rw [e,Set.ncard_empty]; rfl
  · obtain ⟨-,⟨l,e,s⟩,v,-⟩ := Count.count (half_crystallographic h) (all_rot _)
      (n := m) (by rw [p,size u.ne']) (by omega)
    rw [first _ (v l e s).2.1 (v l e s).2.2]
    exact enumerate e j

lemma direct_only (f : Fits b m) (j : ℕ) :
    (Classes (Base b m) j False).ncard = (orders m).count j ∧
    (Classes (Base b m) j True).ncard = 0 := by
  have p : ∀ g ∈ Base b m, dt (lin g) = 1 :=
    fun _ e => Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_sign f e
  have d : half (Base b m) = Base b m := by
    ext g
    rw [mem_half]
    exact and_iff_left_of_imp (p g)
  have a := no_reversing (Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_crystal f) p j
  rw [direct_orders (Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_crystal f)
    (by rw [d,Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_point f]) f.pos j] at a
  exact a

end Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution
