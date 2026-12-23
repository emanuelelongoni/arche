import Mathlib
namespace Arche.Lessons.ProjectivePlanes.OverField
open Matrix Projectivization Module
open scoped LinearAlgebra.Projectivization
variable {K : Type*} [Field K]
abbrev V (K : Type*) := Fin 3 → K
abbrev Pt (K : Type*) [Field K] := ℙ K (V K)

lemma solutions (u v : V K) (h : LinearIndependent K ![u,v]) :
    crossProduct u v ≠ 0 ∧ ∀ w : V K,
    (u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0) ↔ ∃ c : K, c • crossProduct u v = w := by
  let A : Matrix (Fin 2) (Fin 3) K := .of ![u,v]
  have rank : A.rank = 2 := by
    have rows : LinearIndependent K A.row := by simpa [A] using h
    simpa using rows.rank_matrix
  have minor : crossProduct u v ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr h
  have ortho : u ⬝ᵥ crossProduct u v = 0 ∧ v ⬝ᵥ crossProduct u v = 0 := by
    constructor <;> simp [cross_apply,dotProduct,Fin.sum_univ_succ] <;> ring
  have ker (w : V K) : w ∈ A.mulVecLin.ker ↔ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · exact fun e => ⟨congrFun e 0,congrFun e 1⟩
    · intro e
      funext i
      fin_cases i
      · exact e.1
      · exact e.2
  have dim : finrank K A.mulVecLin.ker = 1 := by
    have t := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin] at t
    simp [rank] at t
    omega
  let x : A.mulVecLin.ker := ⟨_,(ker _).mpr ortho⟩
  have nx : x ≠ 0 := fun e => minor (congrArg Subtype.val e)
  refine ⟨minor,fun w => ⟨fun hw => ?_,?_⟩⟩
  · obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' x nx).mp dim ⟨w,(ker w).mpr hw⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  · rintro ⟨c,rfl⟩
    exact (ker _).mp (A.mulVecLin.ker.smul_mem c x.property)

lemma join (u v : V K) (hu : u ≠ 0) (hv : v ≠ 0)
    (ne : mk K u hu ≠ mk K v hv) :
    ∃ hn : crossProduct u v ≠ 0, ∀ l : Pt K,
      ((mk K u hu).orthogonal l ∧ (mk K v hv).orthogonal l) ↔
      l = mk K (crossProduct u v) hn := by
  have ind := crossProduct_ne_zero_iff_linearIndependent.mp
    (mt (mk_eq_mk_iff_crossProduct_eq_zero hu hv).mpr ne)
  obtain ⟨hn,hw⟩ := solutions u v ind
  refine ⟨hn,fun l => ?_⟩
  induction l using Projectivization.ind with | h w nw =>
    rw [mk_eq_mk_iff']
    exact hw w

def triangle (a b c : Pt K) := ∀ l : Pt K,
  a.orthogonal l → b.orthogonal l → c.orthogonal l → False

lemma frame (K : Type*) [Field K] : ∃ a b c d : Pt K,
    triangle a b c ∧ triangle a b d ∧ triangle a c d ∧ triangle b c d := by
  refine ⟨mk K ![1,0,0] (by simp),mk K ![0,1,0] (by simp),
    mk K ![0,0,1] (by simp),mk K ![1,1,1] (by simp),?_,?_,?_,?_⟩
  all_goals
    intro l
    induction l using Projectivization.ind with | h w nw =>
      simp [orthogonal_mk,dotProduct,Fin.sum_univ_succ]
      intro x y z
      apply nw
      funext i
      fin_cases i <;> simp_all

/-- geo.projective.plane-over-field.proof. Orthogonality gives both incidence directions. -/
theorem certificate (K : Type*) [Field K] :
    (∀ u v : V K, LinearIndependent K ![u,v] → crossProduct u v ≠ 0 ∧
      ∀ w : V K, (u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0) ↔ ∃ c : K, c • crossProduct u v = w) ∧
    (∀ p q : Pt K, p ≠ q → ∃! l, p.orthogonal l ∧ q.orthogonal l) ∧
    (∀ l m : Pt K, l ≠ m → ∃! p : Pt K, p.orthogonal l ∧ p.orthogonal m) ∧
    ∃ a b c d : Pt K, triangle a b c ∧ triangle a b d ∧ triangle a c d ∧ triangle b c d := by
  have unique (p q : Pt K) (ne : p ≠ q) : ∃! l, p.orthogonal l ∧ q.orthogonal l := by
    induction p using Projectivization.ind with | h u hu =>
    induction q using Projectivization.ind with | h v hv =>
    obtain ⟨hn,e⟩ := join u v hu hv ne
    exact ⟨_,(e _).mpr rfl,fun l => (e l).mp⟩
  refine ⟨solutions,unique,fun l m ne => ?_,frame K⟩
  obtain ⟨p,⟨a,b⟩,u⟩ := unique l m ne
  exact ⟨p,⟨orthogonal_comm.mp a,orthogonal_comm.mp b⟩,fun q h => u q ⟨orthogonal_comm.mp h.1,orthogonal_comm.mp h.2⟩⟩
end Arche.Lessons.ProjectivePlanes.OverField
