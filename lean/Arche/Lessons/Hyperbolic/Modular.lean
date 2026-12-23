import Mathlib
import Arche.Lessons.Hyperbolic.Area

noncomputable section
namespace Arche.Lessons.Hyperbolic.Modular
open Real UpperHalfPlane MeasureTheory Set

open scoped MatrixGroups Pointwise
open ModularGroup

/-- geo.hyperbolic.modular.proof. Identify the two finite corners by their cosines. -/
theorem region : fd = Area.strip (-cos (π/3)) (cos (π/3)) ∧
    volume fd = ENNReal.ofReal (π/3) := by
  have eq : fd = Area.strip (-cos (π/3)) (cos (π/3)) := by
    ext z
    simp only [fd, Area.strip, mem_ofPred_eq, mem_Icc, cos_pi_div_three,
      abs_le, Complex.normSq_eq_norm_sq]
    have := norm_nonneg (z : ℂ)
    constructor
    · rintro ⟨h,k⟩
      exact ⟨k,by nlinarith⟩
    · rintro ⟨k,h⟩
      exact ⟨by nlinarith,k⟩
  refine ⟨eq, ?_⟩
  rw [eq, Area.ideal (by positivity) (by positivity) (by linarith [pi_pos])]
  congr 1; ring

/-- geo.hyperbolic.modular.proof. First-hit partition of an orbit transversal. -/
theorem bound (E : Set ℍ) (m : MeasurableSet E)
    (unique : ∀ x ∈ E, ∀ y ∈ E, ∀ g : SL(2,ℤ), g • x = y → x = y) :
    volume E ≤ ENNReal.ofReal (π/3) := by
  let : Countable SL(2,ℤ) := Function.Injective.countable (f := fun g : SL(2,ℤ) => (fun i j : Fin 2 => g i j)) (by intro g h e; ext i j; exact congrFun (congrFun e i) j)
  obtain ⟨g, onto⟩ := exists_surjective_nat SL(2,ℤ)
  let G := fun n => Matrix.SpecialLinearGroup.mapGL ℝ (g n)
  let F := fun n => E ∩ (fun z : ℍ => G n • z) ⁻¹' fd
  let D := disjointed F
  have cover : (⋃ n, D n) = E := by
    rw [show D = disjointed F from rfl, iUnion_disjointed]
    refine subset_antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro z hz
    obtain ⟨u,hu⟩ := exists_smul_mem_fd z
    obtain ⟨n,rfl⟩ := onto u
    exact mem_iUnion.mpr ⟨n,hz,hu⟩
  have md (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (f := F) (fun i => m.inter
      (isClosed_fd.measurableSet.preimage (measurable_const_smul (G i)))) n
  let T := fun n => G n • D n
  have mt (n : ℕ) : MeasurableSet (T n) :=
    (measurableEmbedding_const_smul (G n)).measurableSet_image.mpr (md n)
  have sub : (⋃ n, T n) ⊆ fd := by
    apply iUnion_subset
    intro n z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact (disjointed_subset F n hx).2
  have dis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have e := unique x (disjointed_subset F i hx).1 y (disjointed_subset F j hy).1
      ((g j)⁻¹ * g i) (by
        rw [mul_smul, inv_smul_eq_iff]
        exact h.symm)
    subst y
    exact disjoint_left.mp (disjoint_disjointed F hij) hx hy
  calc
    volume E = ∑' n, volume (D n) := by
      rw [← measure_iUnion (disjoint_disjointed F) md, cover]
    _ = ∑' n, volume (T n) := tsum_congr fun n => (measure_smul volume (G n) (D n)).symm
    _ = volume (⋃ n, T n) := (measure_iUnion dis mt).symm
    _ ≤ volume fd := measure_mono sub
    _ = _ := region.2

/-- geo.hyperbolic.modular.proof. Both claims, with the ideal vertex explicit. -/
theorem modular :
    Area.Triangle fd (π/3) (π/3) 0 ∧ volume fd = ENNReal.ofReal (π/3) ∧
    ∀ E : Set ℍ, MeasurableSet E →
      (∀ x ∈ E, ∀ y ∈ E, ∀ g : SL(2,ℤ), g • x = y → x = y) →
        volume E ≤ ENNReal.ofReal (π/3) := by
  refine ⟨?_,region.2,bound⟩
  rw [region.1]
  simpa only [one_smul] using Area.Triangle.ideal (1 : GL (Fin 2) ℝ)
    (show 0 ≤ π/3 by positivity) (show 0 ≤ π/3 by positivity) (by linarith [pi_pos])

end Arche.Lessons.Hyperbolic.Modular
