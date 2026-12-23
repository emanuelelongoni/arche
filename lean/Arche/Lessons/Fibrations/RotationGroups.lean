import Arche.Lessons.Fibrations.PlaneTurns
import Arche.Lessons.Fibrations.UnitaryGroups

/-! top.fibrations.rotation-groups.proof: the first two homotopy groups of the groups of rotations
and of the unitary groups. -/

namespace Arche.Lessons.Fibrations.RotationGroups
open Set Topology Matrix Boundary Consequences Frames
open scoped unitInterval Topology.Homotopy
noncomputable section

/-- `SO(2)` is a circle: `A` corresponds to the complex number in its first column. -/
def two : G ℝ 2 ≃ₜ Circle where
  toFun A := ⟨⟨A.1 0 0, -A.1 0 1⟩, by
    have h := mem_specialOrthogonalGroup_fin_two_iff.1 A.2
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    linear_combination h.2.2⟩
  invFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re],
    mem_specialOrthogonalGroup_fin_two_iff.2 ⟨rfl, rfl, by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      change (z : ℂ).re ^ 2 + (-(z : ℂ).im) ^ 2 = 1
      linear_combination this⟩⟩
  left_inv A := by
    have h := mem_specialOrthogonalGroup_fin_two_iff.1 A.2
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact neg_neg _
    · exact (congrArg Neg.neg h.2.1).trans (neg_neg _)
    · exact h.1
  right_inv z := Subtype.ext (Complex.ext rfl (neg_neg _))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have a := (continuous_subtypeVal (p := (· ∈ G ℝ 2))).matrix_elem 0 0
    have b := (continuous_subtypeVal (p := (· ∈ G ℝ 2))).matrix_elem 0 1
    exact Complex.equivRealProdCLM.symm.continuous.comp (a.prodMk b.neg)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- Two base points in a group give the same homotopy groups, by a translation. -/
def translate {X : Type*} [Group X] [TopologicalSpace X] [ContinuousMul X] (x : X) (n : ℕ) :
    π_ (n + 1) X x ≃* π_ (n + 1) X 1 :=
  homeo (Homeomorph.mulLeft x⁻¹) n (inv_mul_cancel x)

lemma det_bijective (n : ℕ) (A : UnitaryGroups.U (n + 1)) :
    Function.Bijective (HomotopyGroup.map (N := Fin 1) (x := A)
      ⟨UnitaryGroups.det, UnitaryGroups.det_continuous⟩ rfl) := by
  have h := (UnitaryGroups.det_bijective n).comp (translate A 0).bijective
  have e : (translate (UnitaryGroups.det A) 0) ∘ (HomotopyGroup.map (N := Fin 1) (x := A)
      ⟨UnitaryGroups.det, UnitaryGroups.det_continuous⟩ rfl) =
      HomotopyGroup.map ⟨UnitaryGroups.det, UnitaryGroups.det_continuous⟩
        (map_one UnitaryGroups.det) ∘ translate A 0 := by
    funext x
    induction x using Quotient.inductionOn with
    | h f =>
      refine congrArg cl (GenLoop.ext _ _ fun t => ?_)
      change (UnitaryGroups.det A)⁻¹ * UnitaryGroups.det (f t) = UnitaryGroups.det (A⁻¹ * f t)
      rw [map_mul, map_inv]
  rw [← e] at h
  exact (Function.Bijective.of_comp_iff' (translate _ 0).bijective _).1 h

/-- top.fibrations.rotation-groups.proof. The groups `G ℝ n = SO(n)`, `G ℂ n = SU(n)` and
`U n = U(n)` are sets of matrices with the topology of the entries.
(a) `π₁(SO(1))` is trivial, `π₁(SO(2)) ≅ ℤ`, and `π₁(SO(n)) ≅ ℤ/2` for `n ≥ 3`; for each pair
of orthonormal vectors in `ℝⁿ`, `n ≥ 3`, the full turn in their plane is not trivial.
(b) `π₁` and `π₂` of `SU(n)` are trivial, and `det` induces an isomorphism of `π₁(U(n))` with
`π₁(S¹) ≅ ℤ`.
(c) `π₂(SO(n))` is trivial. -/
theorem rotationGroups :
    ((∀ A, Subsingleton (π_ 1 (G ℝ 1) A)) ∧
      (∀ A, Nonempty (π_ 1 (G ℝ 2) A ≃* Multiplicative ℤ)) ∧
      ∀ n, 3 ≤ n → (∀ A, Nonempty (π_ 1 (G ℝ n) A ≃* Multiplicative (ZMod 2))) ∧
        ∀ (u v : Fin n → ℝ) (h : PlaneTurns.Pair u v), cl (PlaneTurns.planeLoop h) ≠ 1) ∧
    ((∀ n, 1 ≤ n → ∀ A, Subsingleton (π_ 1 (G ℂ n) A) ∧ Subsingleton (π_ 2 (G ℂ n) A)) ∧
      ∀ n, 1 ≤ n → ∀ A : UnitaryGroups.U n,
        (∃ φ : π_ 1 (UnitaryGroups.U n) A ≃* π_ 1 Circle (UnitaryGroups.det A),
          ∀ x, φ x = HomotopyGroup.map
            ⟨UnitaryGroups.det, UnitaryGroups.det_continuous⟩ rfl x) ∧
        Nonempty (π_ 1 Circle (UnitaryGroups.det A) ≃* Multiplicative ℤ)) ∧
    ∀ n, 1 ≤ n → ∀ A, Subsingleton (π_ 2 (G ℝ n) A) := by
  have p1 := UnitaryGroups.one_row (𝕜 := ℝ)
  refine ⟨⟨fun A => point_subsingleton 1 A, fun A => ⟨(homeo two 0 rfl).trans (circleOne _)⟩,
    fun n hn => ⟨fun A => ?_, fun u v h => PlaneTurns.planeLoop_ne hn h⟩⟩,
    ⟨fun n hn A => ?_, fun n hn A => ?_⟩, fun n hn A => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨(translate A 0).trans
      (mulEquivOfPrimeCardEq (p := 2) (Turns.largeRotations m).1 (by simp))⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := UnitaryGroups.special m 1 (.inl rfl)
    have h2 := UnitaryGroups.special m 2 (.inr rfl)
    exact ⟨(translate A 0).toEquiv.subsingleton, (translate A 1).toEquiv.subsingleton⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨⟨MulEquiv.ofBijective (HomotopyGroup.mapHom
      ⟨UnitaryGroups.det, UnitaryGroups.det_continuous⟩ rfl) (det_bijective m A), fun _ => rfl⟩,
      ⟨circleOne _⟩⟩
  · obtain rfl | rfl | h : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
    · exact point_subsingleton 2 A
    · have := circleHigher (two A) 0
      exact homeo_subsingleton two 2 A
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := (Turns.largeRotations m).2.2
      exact (translate A 1).toEquiv.subsingleton

end
end Arche.Lessons.Fibrations.RotationGroups
