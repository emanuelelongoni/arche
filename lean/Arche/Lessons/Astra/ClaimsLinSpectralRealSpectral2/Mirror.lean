import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Mirror
open Module Module.End
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem general (T R : End ℝ V) (ht : T.IsSymmetric) (h : R^2 = 1)
    (hr : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫) (hc : Commute R T) :
    eigenspace R 1 ⊔ eigenspace R (-1) = ⊤ ∧
    (∀ v ∈ eigenspace R 1, ∀ w ∈ eigenspace R (-1), ⟪v,w⟫ = 0) ∧
    (∀ a : ℝ, ∀ v ∈ eigenspace R a, T v ∈ eigenspace R a) ∧
    ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i,
      (∃ a : ℝ, T (b i) = a • b i) ∧ (R (b i) = b i ∨ R (b i) = -b i) := by
  have rr (v : V) : R (R v) = v := by
    rw [← mul_apply_eq_comp, ← sq, h]; rfl
  have sym : R.IsSymmetric := fun v w => by simpa only [rr] using (hr v (R w))
  refine ⟨?_,?_,?_,?_⟩
  · apply top_unique
    intro v _
    apply Submodule.mem_sup.mpr
    refine ⟨(1/2:ℝ) • (v + R v), ?_, (1/2:ℝ) • (v - R v), ?_, ?_⟩
    · simp [rr,add_comm]
    · simp [rr]
    · module
  · intro v hv w hw
    rw [real_inner_comm]
    exact sym.orthogonalFamily_eigenspaces.pairwise (by norm_num : (1:ℝ) ≠ -1) hv w hw
  · intro a v hv
    rw [mem_eigenspace_iff] at *
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,hv,map_smul]
  · classical
    let F := fun p : Eigenvalues R × Eigenvalues T => eigenspace T p.2.val ⊓ eigenspace R p.1.val
    have o : OrthogonalFamily ℝ (fun p => F p) (fun p => (F p).subtypeₗᵢ) :=
      (ht.orthogonalFamily_eigenspace_inf_eigenspace sym).comp
        (f := fun p : Eigenvalues R × Eigenvalues T => (p.1.val,p.2.val))
        (fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e)))
    have d : DirectSum.IsInternal F := by
      apply o.isInternal_iff.mpr
      rw [Submodule.orthogonal_eq_bot_iff]
      apply top_unique
      rw [← ht.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute sym hc.symm]
      refine iSup_le fun a => iSup_le fun b => ?_
      by_cases ha : HasEigenvalue T a
      · by_cases hb : HasEigenvalue R b
        · exact le_iSup F (⟨b,hb⟩,⟨a,ha⟩)
        · rw [hasEigenvalue_iff,not_not] at hb
          simp [hb]
      · rw [hasEigenvalue_iff,not_not] at ha
        simp [ha]
    let b := d.subordinateOrthonormalBasis rfl o
    refine ⟨b, fun i => ?_⟩
    let p := d.subordinateOrthonormalBasisIndex rfl i o
    have m : b i ∈ F p := d.subordinateOrthonormalBasis_subordinate rfl i o
    refine ⟨⟨p.2.val,mem_eigenspace_iff.mp m.1⟩,?_⟩
    have e : R (b i) = p.1.val • b i := mem_eigenspace_iff.mp m.2
    have s : p.1.val ^ 2 = 1 := by
      apply smul_left_injective ℝ (b.orthonormal.ne_zero i)
      dsimp only
      rw [one_smul,sq,mul_smul,← e,← map_smul,← e,rr]
    rcases sq_eq_one_iff.mp s with h | h <;> simp [e,h]

noncomputable def M (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(3*v 0+v 1)/4,(v 0+2*v 1+v 2)/4,(v 1+2*v 2+v 3)/4,(v 2+3*v 3)/4]

def Eigen (v : Fin 4 → ℝ) (a : ℝ) := v ≠ 0 ∧ M v = a • v

theorem example_four :
    Eigen ![1,1,1,1] 1 ∧ Eigen ![1,-1,-1,1] (1/2) ∧
    Eigen ![1,√2-1,1-√2,-1] ((2+√2)/4) ∧ Eigen ![1,-1-√2,1+√2,-1] ((2-√2)/4) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first | (intro h; have := congrFun h 0; norm_num at this) |
    (funext i; fin_cases i <;> norm_num [M] <;> nlinarith)

theorem certificate (T R : End ℝ V) (ht : T.IsSymmetric) (h : R^2 = 1)
    (hr : ∀ v w, ⟪R v, R w⟫ = ⟪v,w⟫) (hc : Commute R T) :
    (eigenspace R 1 ⊔ eigenspace R (-1) = ⊤ ∧
    (∀ v ∈ eigenspace R 1, ∀ w ∈ eigenspace R (-1), ⟪v,w⟫ = 0) ∧
    (∀ a : ℝ, ∀ v ∈ eigenspace R a, T v ∈ eigenspace R a) ∧
    ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i,
      (∃ a : ℝ, T (b i) = a • b i) ∧ (R (b i) = b i ∨ R (b i) = -b i)) ∧ (
    Eigen ![1,1,1,1] 1 ∧ Eigen ![1,-1,-1,1] (1/2) ∧
    Eigen ![1,√2-1,1-√2,-1] ((2+√2)/4) ∧ Eigen ![1,-1-√2,1+√2,-1] ((2-√2)/4)) :=
  ⟨general T R ht h hr hc, example_four⟩

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Mirror
