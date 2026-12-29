import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup1.Check

open Equiv Subgroup

variable {X : Type*}

private lemma product (g h : Perm X) (Y : Set X) :
    (g*h) '' Y = g '' (h '' Y) := (Set.image_image g h Y).symm

theorem set_onto_itself (G : Subgroup (Perm X)) (S : Set (Perm X)) (Y : Set X)
    (gen : closure S = G) (hs : ∀ s ∈ S, s '' Y = Y) : ∀ g ∈ G, g '' Y = Y := by
  let K : Subgroup (Perm X) := {
    carrier := {g | g '' Y = Y}
    one_mem' := Set.image_id _
    mul_mem' := by
      intro g h hg hh
      change g '' Y = Y at hg
      change h '' Y = Y at hh
      change (g*h) '' Y = Y
      rw [product,hh,hg]
    inv_mem' := by
      intro g hg
      change g '' Y = Y at hg
      change (g⁻¹ : Perm X) '' Y = Y
      calc
        _ = (g⁻¹ : Perm X) '' (g '' Y) := by rw [hg]
        _ = Y := by rw [← product,inv_mul_cancel]; exact Set.image_id _
  }
  have le : G ≤ K := by rw [← gen,closure_le]; exact fun s h => hs s h
  exact fun _ h => le h

def shift : Perm ℤ := Equiv.addRight 1

def nonnegative : Set ℤ := Set.Ici 0

theorem set_into_itself :
    (∀ n : ℤ, shift n = n+1) ∧
    (∀ s ∈ ({shift} : Set (Perm ℤ)), s '' nonnegative ⊆ nonnegative) ∧
    (shift⁻¹ ∈ closure ({shift} : Set (Perm ℤ)) ∧ (shift⁻¹ : Perm ℤ) 0 = -1 ∧
      ¬ (shift⁻¹ : Perm ℤ) '' nonnegative ⊆ nonnegative) ∧
    (∀ (g h : Perm X) (Y : Set X), g '' Y ⊆ Y → h '' Y ⊆ Y → (g*h) '' Y ⊆ Y) ∧
    (∀ (G : Subgroup (Perm X)) (S : Set (Perm X)) (Y : Set X), closure S = G →
      Y.Finite → (∀ s ∈ S, s '' Y ⊆ Y) → ∀ g ∈ G, g '' Y = Y) := by
  refine ⟨fun _ => rfl,?_,⟨inv_mem (subset_closure (Set.mem_singleton shift)),by decide,?_⟩,?_,?_⟩
  · rintro s hs _ ⟨n,hn,rfl⟩
    rw [Set.mem_singleton_iff] at hs
    subst s
    change 0 ≤ n+1
    change 0 ≤ n at hn
    omega
  · intro h
    have hn : (shift⁻¹ : Perm ℤ) 0 ∈ nonnegative := h ⟨0,le_refl (0 : ℤ),rfl⟩
    exact (by decide : ¬ (0 : ℤ) ≤ -1) hn
  · intro g h Y hg hh
    rw [product]
    exact (Set.image_mono hh).trans hg
  · intro G S Y gen fin hs
    apply set_onto_itself G S Y gen
    intro s h
    exact Set.eq_of_subset_of_ncard_le (hs s h) (Set.ncard_image_of_injective Y s.injective).ge fin

private lemma coords (a b : ℤ) : (a,b) = a • ((1,0) : ℤ × ℤ) + b • ((0,1) : ℤ × ℤ) := by
  ext <;> simp

theorem one_value_from_two :
    AddSubgroup.closure ({(1,1),(1,2)} : Set (ℤ × ℤ)) = ⊤ ∧
    (∃ f : ℤ × ℤ →+ ℤ, f (1,1) = 1 ∧ f (1,2) = 4) ∧
    (∀ f : ℤ × ℤ →+ ℤ, f (1,1) = 1 → f (1,2) = 4 →
      f (0,1) = 3 ∧ f (1,0) = -2 ∧ f (5,3) = -1 ∧ ∀ a b, f (a,b) = a*(-2) + b*3) := by
  have v : ((0,1) : ℤ × ℤ) = (1,2) - (1,1) := by decide
  have u : ((1,0) : ℤ × ℤ) = (1,1) - (0,1) := by decide
  refine ⟨?_,?_,?_⟩
  · let K := AddSubgroup.closure ({(1,1),(1,2)} : Set (ℤ × ℤ))
    have h : ((1,1) : ℤ × ℤ) ∈ K := AddSubgroup.subset_closure (by simp)
    have k : ((1,2) : ℤ × ℤ) ∈ K := AddSubgroup.subset_closure (by simp)
    have hv : ((0,1) : ℤ × ℤ) ∈ K := by rw [v]; exact K.sub_mem k h
    have hu : ((1,0) : ℤ × ℤ) ∈ K := by rw [u]; exact K.sub_mem h hv
    apply top_unique
    rintro ⟨a,b⟩ _
    rw [coords a b]
    exact K.add_mem (K.zsmul_mem hu a) (K.zsmul_mem hv b)
  · refine ⟨⟨⟨fun p => p.1*(-2)+p.2*3,by simp⟩,?_⟩,by rfl,by rfl⟩
    intro a b
    simp
    ring
  · intro f h k
    have hv : f (0,1) = 3 := by rw [v,map_sub,h,k]; norm_num
    have hu : f (1,0) = -2 := by rw [u,map_sub,h,hv]; norm_num
    have all (a b : ℤ) : f (a,b) = a*(-2)+b*3 := by
      rw [coords,map_add,map_zsmul,map_zsmul,hu,hv]
      simp
    exact ⟨hv,hu,by rw [all]; norm_num,all⟩

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup1.Check
