import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Compress

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

def middle (n : ℕ) : Fin n → I := fun _ => ⟨1/2, by norm_num⟩

lemma middle_inside : middle n ∉ Cube.boundary _ := by
  rintro ⟨i,h|h⟩ <;> have v := congrArg Subtype.val h <;> norm_num [middle] at v

/-- Dilate about the centre, clipping each coordinate to the interval. -/
def zoom (r : ℝ) (s t : I) : I :=
  projIcc 0 1 zero_le_one ((t:ℝ) + (s:ℝ) * ((t:ℝ)-1/2) / r)

lemma zoom_edge {r : ℝ} (h : 0 < r) (s : I) (z : Fin n → I) (m : z ∈ Cube.boundary _) :
    (fun i => zoom r s (z i)) ∈ Cube.boundary _ := by
  obtain ⟨i,l|l⟩ := m
  · refine ⟨i,.inl ?_⟩
    change zoom r s (z i) = 0
    rw [l]
    unfold zoom
    apply projIcc_of_le_left
    simp only [Set.Icc.coe_zero,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos s.2.1 (by norm_num)) h.le
  · refine ⟨i,.inr ?_⟩
    change zoom r s (z i) = 1
    rw [l]
    unfold zoom
    apply projIcc_of_right_le
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg s.2.1 (by norm_num)) h.le)

lemma zoom_inside {r : ℝ} (h : 0 < r) (z : Fin n → I)
    (m : (fun i => zoom r 1 (z i)) ∉ Cube.boundary _) : dist z (middle n) < r := by
  apply (dist_pi_lt_iff h).mpr
  intro i
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(z i:ℝ)-1/2| < r
  have a : 0 < (z i:ℝ) + ((z i:ℝ)-1/2) / r := by
    by_contra! a
    refine m ⟨i,.inl ?_⟩
    change zoom r 1 (z i) = 0
    unfold zoom
    simp only [Set.Icc.coe_one,one_mul]
    exact projIcc_of_le_left _ a
  have b : (z i:ℝ) + ((z i:ℝ)-1/2) / r < 1 := by
    by_contra! b
    refine m ⟨i,.inr ?_⟩
    change zoom r 1 (z i) = 1
    unfold zoom
    simp only [Set.Icc.coe_one,one_mul]
    exact projIcc_of_right_le _ b
  rw [abs_lt]
  constructor
  · rw [← neg_one_mul r,← lt_div_iff₀ h]
    linarith [(z i).2.2]
  · rw [← div_lt_one h]
    linarith [(z i).2.1]

def centre (T : Chart n) := T.e (middle n)

lemma interior (T : Chart n) : centre T ∉ rim _ :=
  fun l => middle_inside ((T.edge _).mp l)

/-- A piece can be made arbitrarily small without altering its class. -/
theorem shrink (T : Chart n) (f : Disk x (n+1)) (U : Set (Δ (n+1)))
    (o : IsOpen U) (w : centre T ∈ U) :
    ∃ g : Disk x (n+1), f.1.HomotopicRel g.1 (rim (n+1)) ∧ ∀ z, g.1 z ≠ x → z ∈ U := by
  obtain ⟨r,h,b⟩ := Metric.isOpen_iff.mp (o.preimage T.e.continuous) (middle n) w
  let V (p : I × Δ (n+1)) := fun i => zoom r p.1 ((T.e.symm p.2) i)
  have c : Continuous V := by
    refine continuous_pi fun i => continuous_projIcc.comp ?_
    fun_prop
  let F : C(I × Δ (n+1),X) := ⟨fun p => f.1 (T.e (V p)),by fun_prop⟩
  have edge (s : I) (z) (l : z ∈ rim _) : F (s,z) = x :=
    f.2 _ ((T.edge _).mpr (zoom_edge h s _ ((T.edge _).mp (by simpa using l))))
  let g : Disk x (n+1) := ⟨⟨fun z => F (1,z),by fun_prop⟩,edge 1⟩
  refine ⟨g,⟨⟨⟨F,fun z => ?_,fun _ => rfl⟩,fun s z l =>
    (edge s z l).trans (f.2 z l).symm⟩⟩,fun z u => ?_⟩
  · have e : V (0,z) = T.e.symm z := by funext i; simp [V,zoom]
    exact congrArg f.1 ((congrArg T.e e).trans (T.e.apply_symm_apply _))
  · have e : V (1,z) ∉ Cube.boundary _ := fun m => u (f.2 _ ((T.edge _).mpr m))
    have l : T.e (T.e.symm z) ∈ U := b (zoom_inside h (T.e.symm z) e)
    simpa using l
