import Mathlib

namespace Arche.Lessons.Astra.AbelianGenerators1.Cover

open Subgroup
variable {G : Type*} [CommGroup G] {n : ℕ} (g : Fin n → G)

def products : Subgroup G where
  carrier := {x | ∃ k : Fin n → ℤ, ∏ i, g i ^ k i = x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
    exact ⟨k+l, by simp [zpow_add, Finset.prod_mul_distrib]⟩
  inv_mem' := by
    rintro _ ⟨k,rfl⟩
    exact ⟨-k, by simp [Finset.prod_inv_distrib]⟩

theorem generated : closure (Set.range g) = products g := by
  apply le_antisymm
  · apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · rintro _ ⟨k,rfl⟩
    exact prod_mem fun i _ => Subgroup.zpow_mem _ (subset_closure (Set.mem_range_self i)) _

abbrev Factors := ∀ i, zpowers (g i)

def μ : Factors g →* G where
  toFun x := ∏ i, (x i : G)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

def coords : Multiplicative (Fin n → ℤ) →* Factors g where
  toFun k i := ⟨g i ^ k.toAdd i, k.toAdd i, rfl⟩
  map_one' := by ext; simp
  map_mul' k l := by ext; simp [zpow_add]

theorem onto : Function.Surjective (coords g) := by
  intro x
  choose k hk using fun i => mem_zpowers_iff.mp (x i).property
  exact ⟨Multiplicative.ofAdd k, funext fun i => Subtype.ext (hk i)⟩

theorem image : (μ g).range = closure (Set.range g) := by
  rw [generated]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨k,rfl⟩ := onto g y
    exact ⟨k.toAdd,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨coords g (Multiplicative.ofAdd k),rfl⟩

theorem certificate :
    (∀ x : G, x ∈ closure (Set.range g) ↔ ∃ k : Fin n → ℤ, ∏ i, g i ^ k i = x) ∧
    (∃ m : Factors g →* G, (∀ x, m x = ∏ i, (x i : G)) ∧ m.range = closure (Set.range g)) ∧
    (∃ f : Multiplicative (Fin n → ℤ) →* G,
      (∀ k, f k = ∏ i, g i ^ k.toAdd i) ∧ f.range = closure (Set.range g)) := by
  refine ⟨fun x => by rw [generated]; rfl, ⟨μ g,fun _ => rfl,image g⟩,
    ⟨(μ g).comp (coords g),fun _ => rfl,?_⟩⟩
  rw [← image]
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨coords g k,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨k,rfl⟩ := onto g y
    exact ⟨k,rfl⟩

end Arche.Lessons.Astra.AbelianGenerators1.Cover
