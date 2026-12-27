import Mathlib.Data.Fin.SuccPred
import Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion

namespace Arche.Lessons.Astra.FreeNielsenSchreier2.Moves

open Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion
open FreeGroup hiding map_mul map_inv map_one
open Subgroup

variable {m : ℕ} {G : Type*} [Group G]

def invert (u : Fin m → G) (i k : Fin m) := if k = i then (u i)⁻¹ else u k

def right (u : Fin m → G) (i j k : Fin m) := if k = i then u i * u j else u k

def left (u : Fin m → G) (i j k : Fin m) := if k = i then u j * u i else u k

def Basis (u : Fin m → G) : Prop :=
  ∃ b : FreeGroupBasis (Fin m) (closure (Set.range u)), ∀ i, (b i : G) = u i

def Preserves (u v : Fin m → G) : Prop :=
  closure (Set.range v) = closure (Set.range u) ∧ (Basis u → Basis v)

/-- Both changes are words in the opposite family. Checking their composites
on letters suffices to give inverse automorphisms of the formal free group. -/
private lemma move (u v : Fin m → G) (f g : Fin m → FreeGroup (Fin m))
    (forward : ∀ k, lift u (f k) = v k) (back : ∀ k, lift v (g k) = u k)
    (fg : ∀ k, lift f (g k) = of k) (gf : ∀ k, lift g (f k) = of k) :
    Preserves u v := by
  constructor
  · apply le_antisymm
    · rw [closure_le]
      rintro _ ⟨k,rfl⟩
      rw [← range_lift_eq_closure]
      exact ⟨f k,forward k⟩
    · rw [closure_le]
      rintro _ ⟨k,rfl⟩
      rw [← range_lift_eq_closure]
      exact ⟨g k,back k⟩
  rintro ⟨b,hb⟩
  have hfg : (lift f).comp (lift g) = MonoidHom.id _ := by
    ext k
    rw [MonoidHom.comp_apply,lift_apply_of,fg]
    rfl
  have hgf : (lift g).comp (lift f) = MonoidHom.id _ := by
    ext k
    rw [MonoidHom.comp_apply,lift_apply_of,gf]
    rfl
  let α : FreeGroup (Fin m) ≃* FreeGroup (Fin m) :=
    { toFun := lift f
      invFun := lift g
      left_inv := fun x => DFunLike.congr_fun hgf x
      right_inv := fun x => DFunLike.congr_fun hfg x
      map_mul' := map_mul _ }
  have orig : lift u = (closure (Set.range u)).subtype.comp b.repr.symm.toMonoidHom := by
    ext k
    rw [lift_apply_of]
    exact (hb k).symm
  have new : lift v = (lift u).comp α.toMonoidHom := by
    ext k
    rw [lift_apply_of]
    change v k = lift u (lift f (of k))
    rw [lift_apply_of,forward]
  apply exists_basis _ _ rfl
  apply (injective_iff v).mp
  rw [new,orig]
  exact (Subtype.val_injective.comp b.repr.symm.injective).comp α.injective

private lemma inversion (u : Fin m → G) (i : Fin m) : Preserves u (invert u i) := by
  apply move _ _ (invert of i) (invert of i)
  all_goals intro k; by_cases h : k = i <;> simp [invert,h]

private lemma multiplyRight (u : Fin m → G) (i j : Fin m) (h : j ≠ i) :
    Preserves u (right u i j) := by
  apply move _ _ (right of i j) (fun k => if k = i then of i * (of j)⁻¹ else of k)
  all_goals intro k; by_cases hk : k = i <;> simp [right,h,hk]

private lemma multiplyLeft (u : Fin m → G) (i j : Fin m) (h : j ≠ i) :
    Preserves u (left u i j) := by
  apply move _ _ (left of i j) (fun k => if k = i then (of j)⁻¹ * of i else of k)
  all_goals intro k; by_cases hk : k = i <;> simp [left,h,hk]

private lemma deleteOne (u : Fin (m+1) → G) (i : Fin (m+1)) (h : u i = 1) :
    closure (Set.range (u ∘ i.succAbove)) = closure (Set.range u) := by
  apply le_antisymm (closure_mono (Set.range_comp_subset_range _ _))
  rw [closure_le]
  rintro _ ⟨k,rfl⟩
  by_cases hi : k = i
  · rw [hi,h]
    exact one_mem _
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    exact subset_closure ⟨j,rfl⟩

/-- Nielsen moves on a list, allowing repeated entries. Deletion uses the
order-preserving enumeration of every position except the removed one. -/
theorem nielsen (G : Type*) [Group G] (m : ℕ) :
    (∀ (u : Fin m → G) (i : Fin m), Preserves u (invert u i)) ∧
    (∀ (u : Fin m → G) (i j : Fin m), j ≠ i →
      Preserves u (right u i j) ∧ Preserves u (left u i j)) ∧
    (∀ (u : Fin (m+1) → G) (i : Fin (m+1)), u i = 1 →
      closure (Set.range (u ∘ i.succAbove)) = closure (Set.range u)) :=
  ⟨inversion,fun u i j h => ⟨multiplyRight u i j h,multiplyLeft u i j h⟩,deleteOne⟩

end Arche.Lessons.Astra.FreeNielsenSchreier2.Moves
