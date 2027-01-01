import Arche.Lessons.Astra.GrpCrystalPatterns1.Transfer
import Arche.Lessons.Astra.GrpCrystalPatterns1.Point

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Bundles
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Arche.Lessons.Astra.GrpCrystalPatterns1.Affine Marks Point

variable {Γ : Group2} {x y : ℂ} {n : ℕ} {k : Prop} {g : Motion}

def byMotion (h : g ∈ Γ) : Transport Γ Γ where
  φ := MulAut.conj ⟨g,h⟩
  f := g.toHomeomorph
  equivariant a z := by
    change g ((a:Motion) z) = (g * (a:Motion) * g⁻¹) (g z)
    rw [Count.mul_app',Count.inv_app]; rfl
  sign a := by
    change sgn (g * (a:Motion) * g⁻¹) = sgn (a:Motion)
    rw [map_mul,map_mul,map_inv,mul_comm (sgn g),mul_assoc,mul_inv_cancel₀, mul_one]
    exact (show IsUnit (sgn g) from (Group.isUnit g).map sgn).ne_zero

abbrev O (Γ : Group2) := Count.Orbits (half Γ)

def idOf (h : Centre Γ x) : O Γ := Quotient.mk _ ⟨x,h⟩
def direct (Γ : Group2) (n : ℕ) : Set (O Γ) := {u | Count.orbitOrder u = n}

lemma id_eq {a : Centre Γ x} {b : Centre Γ y} :
    idOf a = idOf b ↔ ∃ g ∈ half Γ, g x = y := by
  rw [eq_comm,idOf,idOf,Quotient.eq]
  exact ⟨fun ⟨g,p⟩ => ⟨g,g.2,congrArg Subtype.val p⟩,fun ⟨g,t,p⟩ => ⟨⟨g,t⟩,Subtype.ext p⟩⟩

lemma id_surj (u : O Γ) : ∃ x, ∃ h : Centre Γ x, idOf h = u :=
  ⟨_,u.out.2,Quotient.out_eq u⟩

def proj (Γ : Group2) : O Γ → Paper Γ :=
  Quotient.lift (fun u => fold Γ u.1) (by
    rintro u v ⟨g,rfl⟩
    exact (fold_eq.mpr ⟨_,g.2.1,rfl⟩).symm)

def fibre (Γ : Group2) (n : ℕ) (u : Paper Γ) : Set (O Γ) :=
  {v | v ∈ direct Γ n ∧ proj Γ v = u}

def bundle (Γ : Group2) (n : ℕ) (k : Prop) : Set (O Γ) :=
  ⋃ u ∈ Classes Γ n k, fibre Γ n u

lemma finite_O (h : IsCrystallographic Γ) : Finite (O Γ) :=
  Count.orbits_finite (half_crystallographic h) (all_rot _)

lemma finite_classes (h : IsCrystallographic Γ) (n : ℕ) (k : Prop) :
    (Classes Γ n k).Finite := by
  have := finite_O h
  apply (Set.finite_range (proj Γ)).subset
  rintro _ ⟨x,a,_,_,rfl⟩
  exact ⟨idOf a,rfl⟩

lemma bundle_iff {a : Centre Γ x} :
    idOf a ∈ bundle Γ n k ↔ Count.order (half Γ) x = n ∧ (On Γ x ↔ k) := by
  simp only [bundle,Set.mem_iUnion]
  constructor
  · rintro ⟨_,⟨y,_,_,w,rfl⟩,q,e⟩
    change fold Γ x = fold Γ y at e
    obtain ⟨g,m,rfl⟩ := fold_eq.mp e
    exact ⟨q,(Transfer.on_iff (byMotion m)).symm.trans w⟩
  · rintro ⟨q,w⟩
    exact ⟨_,⟨x,a,q,w,rfl⟩,q,rfl⟩

lemma partition (h : IsCrystallographic Γ) (n : ℕ) :
    (direct Γ n).ncard = (bundle Γ n False).ncard + (bundle Γ n True).ncard := by
  have := finite_O h
  have e : direct Γ n = bundle Γ n False ∪ bundle Γ n True := by
    ext u
    obtain ⟨x,a,rfl⟩ := id_surj u
    simp only [Set.mem_union,bundle_iff]
    change Count.order (half Γ) x = n ↔ _
    tauto
  rw [e,Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun u => by
    obtain ⟨x,a,rfl⟩ := id_surj u
    rw [bundle_iff,bundle_iff]
    tauto

lemma sum_rule (h : IsCrystallographic Γ) (n : ℕ) (k : Prop) (j : ℕ)
    (w : ∀ u ∈ Classes Γ n k, (fibre Γ n u).ncard = j) :
    (bundle Γ n k).ncard = j * (Classes Γ n k).ncard := by
  classical
  have := finite_O h
  have fin := finite_classes h n k
  have ds : (Classes Γ n k).PairwiseDisjoint (fibre Γ n) :=
    fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ a b => ne (a.2.symm.trans b.2)
  rw [bundle,fin.ncard_biUnion (fun _ _ => Set.toFinite _) ds,
    finsum_mem_eq_finite_toFinset_sum _ fin]
  calc
    _ = ∑ _u ∈ fin.toFinset, j := Finset.sum_congr rfl fun u m => w u (fin.mem_toFinset.mp m)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card _ fin,mul_comm]

lemma no_reversing (h : IsCrystallographic Γ) (p : ∀ g ∈ Γ, dt (lin g) = 1) (n : ℕ) :
    (Classes Γ n False).ncard = (direct Γ n).ncard ∧ (Classes Γ n True).ncard = 0 := by
  have no (x : ℂ) : ¬ On Γ x := by
    rintro ⟨g,m,s,_⟩
    linarith [p g m]
  have e : Classes Γ n True = ∅ := by
    ext u
    exact iff_of_false (by rintro ⟨x,_,_,w,_⟩; exact no x (w.mpr trivial)) id
  have a : bundle Γ n False = direct Γ n := by
    ext u; obtain ⟨x,t,rfl⟩ := id_surj u
    rw [bundle_iff]
    exact and_iff_left (iff_false_intro (no x))
  refine ⟨?_,by rw [e,Set.ncard_empty]⟩
  rw [← a, sum_rule h n False 1 _,one_mul]
  rintro _ ⟨x,t,v,_,rfl⟩
  suffices fibre Γ n (fold Γ x) = {idOf t} by rw [this,Set.ncard_singleton]
  ext u
  obtain ⟨y,d,rfl⟩ := id_surj u
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨g,m,j⟩ := fold_eq.mp (show fold Γ y = fold Γ x from w)
    exact id_eq.mpr ⟨g,mem_half.mpr ⟨m,p g m⟩,j⟩
  · intro l
    rw [Set.mem_singleton_iff.mp l]
    exact ⟨v,rfl⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Bundles
