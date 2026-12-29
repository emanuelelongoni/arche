import Arche.Lessons.Astra.GrpCrystalPatterns1.Bundles

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Flip
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles

variable {Γ : Group2} {x : ℂ} {n : ℕ} {a b : Motion}

def Reverses (Γ : Group2) (g : Motion) := g ∈ Γ ∧ dt (lin g) = -1

lemma inv_rev (u : Reverses Γ a) : Reverses Γ a⁻¹ := by
  refine ⟨inv_mem u.1,?_⟩
  change sgn a⁻¹ = -1
  rw [map_inv,show sgn a = -1 from u.2,inv_neg,inv_one]

lemma product (u : Reverses Γ a) (w : Reverses Γ b) : a*b ∈ half Γ := by
  rw [mem_half,map_mul,dt_mul,u.2,w.2]
  exact ⟨mul_mem u.1 w.1,by norm_num⟩

lemma on_test (u : Reverses Γ a) (x : ℂ) :
    On Γ x ↔ ∃ g ∈ half Γ, g x = a x := by
  constructor
  · rintro ⟨g,m,s,e⟩
    exact ⟨_,product u ⟨m,s⟩,by rw [Count.mul_app',e]⟩
  · rintro ⟨g,m,e⟩
    obtain ⟨mg,p⟩ := mem_half.mp (inv_mem m)
    refine ⟨_,mul_mem mg u.1,by rw [map_mul,dt_mul,p,u.2,one_mul],?_⟩
    rw [Count.mul_app',← e,Count.inv_app]

lemma pair (u : Reverses Γ a) (t : Centre Γ x) (v : Count.order (half Γ) x = n) :
    fibre Γ n (fold Γ x) = {idOf t,idOf (Transfer.centre_map (byMotion u.1) t)} := by
  have t' : Centre Γ (a x) := Transfer.centre_map (byMotion u.1) t
  ext j
  obtain ⟨y,d,rfl⟩ := id_surj j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨g,m,e⟩ := fold_eq.mp (show fold Γ y = fold Γ x from w)
    rcases sgn_cases g with p|p
    · exact Or.inl (id_eq.mpr ⟨g,mem_half.mpr ⟨m,p⟩,e⟩)
    · apply Or.inr
      change idOf d = idOf t'
      exact id_eq.mpr ⟨_,product u ⟨m,p⟩,by rw [Count.mul_app',e]⟩
  · rintro (p|p)
    · rw [p]; exact ⟨v,rfl⟩
    · rw [p]
      exact ⟨(Transfer.order_map (byMotion u.1) x).symm.trans v,
        (fold_eq.mpr ⟨a,u.1,rfl⟩).symm⟩

/-- Count the direct orbits above each full orbit. A fixed orbit gives
one corner, while an exchanged pair gives a single free centre. -/
theorem counts (h : IsCrystallographic Γ) (u : Reverses Γ a) (n : ℕ) :
    (direct Γ n).ncard = 2 * (Classes Γ n False).ncard + (Classes Γ n True).ncard := by
  have one : (bundle Γ n True).ncard = 1 * (Classes Γ n True).ncard := by
    apply sum_rule h
    rintro _ ⟨x,t,v,w,rfl⟩
    rw [pair u t v]
    have e : idOf t = idOf (Transfer.centre_map (byMotion u.1) t) :=
      id_eq.mpr ((on_test u x).mp (w.mpr trivial))
    rw [← e,Set.insert_eq_of_mem (Set.mem_singleton _),Set.ncard_singleton]
  have two : (bundle Γ n False).ncard = 2 * (Classes Γ n False).ncard := by
    apply sum_rule h
    rintro _ ⟨x,t,v,w,rfl⟩
    rw [pair u t v]
    exact Set.ncard_pair fun e => w.mp ((on_test u x).mpr (id_eq.mp e))
  rw [partition h n,one,two,one_mul]

lemma all_fixed (h : IsCrystallographic Γ) (u : Reverses Γ a)
    (w : ∀ x, Centre Γ x → Count.order (half Γ) x = n → On Γ x) :
    (Classes Γ n False).ncard = 0 ∧ (Classes Γ n True).ncard = (direct Γ n).ncard := by
  have e : Classes Γ n False = ∅ := by
    ext z
    exact iff_of_false (by rintro ⟨x,t,v,p,_⟩; exact p.mp (w x t v)) id
  rw [counts h u n,e,Set.ncard_empty]; simp

lemma all_paired (w : ∀ x, Centre Γ x → Count.order (half Γ) x = n → ¬On Γ x) :
    (Classes Γ n True).ncard = 0 := by
  have e : Classes Γ n True = ∅ := by
    ext z
    exact iff_of_false (by rintro ⟨x,t,v,p,_⟩; exact w x t v (p.mpr trivial)) id
  rw [e,Set.ncard_empty]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Flip
