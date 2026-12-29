import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Faces

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Cones

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Faces

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

abbrev Horn (j : Fin (n+2)) := sides {i | i ≠ j}

variable (j : Fin (n+2))

/-- The inverse to the coning map of step 3. Send vertex j to the
barycentre of the opposite face and keep the other vertices. -/
def flat : C(Δ (n+2),Δ (n+1)) where
  toFun y := ⟨fun a => y.1 (j.succAbove a) + y.1 j / ((n:ℝ)+1),
    fun _ => add_nonneg (y.2.1 _) (div_nonneg (y.2.1 _) (by positivity)),by
      have e := y.2.2
      rw [Fin.sum_univ_succAbove _ j] at e
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0),add_comm]
      exact e⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply _).comp continuous_subtypeVal).add
      (((continuous_apply _).comp continuous_subtypeVal).div_const _)

lemma coord (y : Δ (n+2)) (a : Fin (n+1)) :
    (flat j y).1 a = y.1 (j.succAbove a) + y.1 j / ((n:ℝ)+1) := rfl

lemma fix (y : Δ (n+1)) : flat j (face j y) = y := by
  apply Subtype.ext
  funext i
  rw [coord,at_left,at_miss,zero_div,add_zero]

lemma offset {y : Δ (n+2)} (h : y ∈ Horn j) (z : Δ (n+2)) (e : flat j y = flat j z) :
    z.1 j ≤ y.1 j := by
  obtain ⟨i,m,l⟩ := h
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq m
  have v := congrArg (fun u : Δ (n+1) => u.1 a) e
  change (flat j y).1 a = (flat j z).1 a at v
  rw [coord,coord,l,zero_add] at v
  have k : z.1 j / ((n:ℝ)+1) ≤ y.1 j / ((n:ℝ)+1) :=
    v.symm ▸ le_add_of_nonneg_left (z.2.1 _)
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n+1)).mp k

lemma unique {y z : Δ (n+2)} (hy : y ∈ Horn j) (hz : z ∈ Horn j)
    (e : flat j y = flat j z) : y = z := by
  have v := le_antisymm (offset j hz y e.symm) (offset j hy z e)
  apply Subtype.ext
  funext i
  induction i using Fin.succAboveCases j with
  | x => exact v
  | p a =>
    have w : (flat j y).1 a = (flat j z).1 a := by rw [e]
    rw [coord,coord,v] at w
    exact add_right_cancel w

lemma cover (y : Δ (n+1)) : ∃ z ∈ Horn j, flat j z = y := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ y.1 Finset.univ_nonempty
  let c := y.1 a
  let z := j.insertNth (α := fun _ => ℝ) (((n:ℝ)+1)*c) fun i => y.1 i - c
  have hj : z j = ((n:ℝ)+1)*c := Fin.insertNth_apply_same _ _ _
  have hi (i) : z (j.succAbove i) = y.1 i - c := Fin.insertNth_apply_succAbove _ _ _ _
  have pos (i) : 0 ≤ z i := by
    induction i using Fin.succAboveCases j with
    | x => rw [hj]; exact mul_nonneg (by positivity) (y.2.1 a)
    | p i => rw [hi]; exact sub_nonneg.mpr (h i (Finset.mem_univ _))
  have s : ∑ i, z i = 1 := by
    rw [Fin.sum_univ_succAbove _ j,hj]
    simp only [hi,Finset.sum_sub_distrib,y.2.2,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  refine ⟨⟨z,pos,s⟩,⟨_,Fin.succAbove_ne j a,(hi a).trans (sub_self _)⟩,?_⟩
  apply Subtype.ext
  funext i
  change z (j.succAbove i) + z j / ((n:ℝ)+1) = _
  rw [hi,hj,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0),sub_add_cancel]

lemma closed_sides : IsClosed (Horn j) := by
  have e : Horn j = ⋃ i : {i // i ≠ j}, {z : Δ (n+2) | z.1 i = 0} := by
    ext z
    simp [Horn,sides]
  rw [e]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply _).comp continuous_subtypeVal) continuous_const

def chart : Horn j ≃ₜ Δ (n+1) := by
  let f : Horn j → Δ (n+1) := fun z => flat j z.1
  have h : Function.Bijective f :=
    ⟨fun a b e => Subtype.ext (unique j a.2 b.2 e), fun y => by
      obtain ⟨z,m,e⟩ := cover j y
      exact ⟨⟨z,m⟩,e⟩⟩
  letI : CompactSpace (Horn j) := isCompact_iff_compactSpace.mp (closed_sides j).isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f h)
    ((flat j).continuous.comp continuous_subtypeVal)

def up : C(Δ (n+1),Δ (n+2)) :=
  ⟨fun y => ((chart j).symm y).1,by fun_prop⟩

lemma up_flat {z : Δ (n+2)} (m : z ∈ Horn j) : up j (flat j z) = z :=
  congrArg Subtype.val ((chart j).symm_apply_apply ⟨z,m⟩)

lemma up_edge (y : Δ (n+1)) (m : y ∈ rim _) : up j y = face j y := by
  have a : face j y ∈ Horn j := by
    obtain ⟨i,e⟩ := m
    exact ⟨_,Fin.succAbove_ne j i,(at_left _ _ _).trans e⟩
  exact (congrArg (up j) (fix j y)).symm.trans (up_flat j a)

def tile (i : Fin (n+2)) : C(Δ (n+1),Δ (n+1)) := (flat j).comp (face i)

lemma up_tile {i : Fin (n+2)} (m : i ≠ j) (y : Δ (n+1)) :
    up j (tile j i y) = face i y := up_flat j ⟨i,m,at_miss _ _⟩

lemma tcover (y : Δ (n+1)) : ∃ i, i ≠ j ∧ ∃ z, tile j i z = y := by
  obtain ⟨v,⟨i,m,e⟩,rfl⟩ := cover j y
  exact ⟨i,m,_,congrArg (flat j) (restore i v e)⟩
