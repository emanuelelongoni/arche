import Arche.Lessons.Fibrations.FirstColumn
import Arche.Lessons.Fibrations.Consequences
import Arche.Lessons.Fibrations.LowSpheres
import Arche.Lessons.Fibrations.Turns

/-! Step 3 of top.fibrations.rotation-groups.proof: the groups `SU(n)` and `U(n)`. -/

namespace Arche.Lessons.Fibrations.UnitaryGroups
open Set Topology Shared Matrix Boundary Sequence Consequences Frames FirstColumn
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ}

/-- The sphere in `ℂ^(n+1)` is the standard sphere of dimension `2n + 1`. -/
def complexSphere (n : ℕ) : Sph ℂ (n + 1) ≃ₜ Normalise.Std (2 * n + 1) :=
  have h : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1 + 1))) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1))),
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    ring
  let f : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1 + 1)) :=
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin (n + 1)))).reindex
      (finCongr (h.trans finrank_euclideanSpace_fin))).repr
  f.toHomeomorph.subtype fun q => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (f.norm_map q).symm ▸ Iff.rfl

theorem complexSphere_trivial {k : ℕ} (hk : 1 ≤ k) (h : k < 2 * n + 1) (x : Sph ℂ (n + 1)) :
    Subsingleton (π_ k (Sph ℂ (n + 1)) x) :=
  have := LowSpheres.lowSpheres hk h (complexSphere n x)
  homeo_subsingleton (complexSphere n) k x

/-- A group of matrices with one row has one element. -/
lemma one_row {𝕜 : Type*} [RCLike 𝕜] : Subsingleton (G 𝕜 1) := by
  have h (A : G 𝕜 1) : A = 1 := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have := (mem_specialUnitaryGroup_iff.1 A.2).2
    rw [det_fin_one] at this
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, this]
    rfl
  exact ⟨fun A B => (h A).trans (h B).symm⟩

/-- `π₁(SU(n))` and `π₂(SU(n))` are trivial for `n ≥ 1`. -/
theorem special (n k : ℕ) (hk : k = 1 ∨ k = 2) : Subsingleton (π_ k (G ℂ (n + 1)) 1) := by
  induction n with
  | zero =>
    have := one_row (𝕜 := ℂ)
    exact point_subsingleton k 1
  | succ n ih =>
    have := complexSphere_trivial (n := n + 1) (k := k) (by omega) (by omega) (first 1)
    exact (Turns.emb_surjective (𝕜 := ℂ) (n := n + 1) (k := k) (by omega)).subsingleton

/-- The unitary matrices. -/
abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ

/-- The determinant as a map to the circle. -/
def det : U n →* Circle where
  toFun A := ⟨A.1.det, mem_sphere_zero_iff_norm.2
    (CStarRing.norm_of_mem_unitary (det_of_mem_unitary A.2))⟩
  map_one' := Subtype.ext det_one
  map_mul' A B := Subtype.ext (det_mul A.1 B.1)

lemma det_continuous : Continuous (det : U n → Circle) :=
  Continuous.subtype_mk (continuous_subtypeVal.matrix_det) _

/-- The matrix `diag(z, 1, …, 1)`. -/
def dia (z : Circle) : U (n + 1) := ⟨diagonal (Function.update 1 0 (z : ℂ)), by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [Complex.mul_conj, Circle.normSq_coe]
  · simp [hj]⟩

lemma dia_one : (dia 1 : U (n + 1)) = 1 := Subtype.ext (by simp [dia])

lemma det_dia (z : Circle) : det (dia z : U (n + 1)) = z := by
  refine Subtype.ext ?_
  change (diagonal (Function.update (1 : Fin (n + 1) → ℂ) 0 (z : ℂ))).det = z
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

lemma dia_continuous : Continuous (dia : Circle → U (n + 1)) :=
  Continuous.subtype_mk (Continuous.matrix_diagonal
    (continuous_const.update _ continuous_subtypeVal)) _

instance {m : ℕ} : ContinuousInv (U m) where
  continuous_inv := continuous_subtypeVal.star.subtype_mk _

/-- The matrices of determinant one in `U(n)`. -/
def sub (A : U n) (h : det A = 1) : G ℂ n :=
  ⟨A.1, mem_specialUnitaryGroup_iff.2 ⟨A.2, congrArg Subtype.val h⟩⟩

def big (A : G ℂ n) : U n := ⟨A.1, A.2.1⟩

lemma big_sub (A : U n) (h : det A = 1) : big (sub A h) = A := rfl

lemma big_continuous : Continuous (big : G ℂ n → U n) := continuous_subtypeVal.subtype_mk _

lemma det_big (A : G ℂ n) : det (big A) = 1 := Subtype.ext (mem_specialUnitaryGroup_iff.1 A.2).2

/-- The homeomorphism `(z, A) ↦ diag(z, 1, …, 1) A` from `S¹ × SU(n)` to `U(n)`. -/
def splitU : Circle × G ℂ (n + 1) ≃ₜ U (n + 1) where
  toFun z := dia z.1 * big z.2
  invFun A := (det A, sub ((dia (det A))⁻¹ * A) (by
    rw [map_mul, map_inv, det_dia, inv_mul_cancel]))
  left_inv z := by
    have h : det (dia z.1 * big z.2) = z.1 := by rw [map_mul, det_dia, det_big, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    have h2 : (dia (det (dia z.1 * big z.2)))⁻¹ * (dia z.1 * big z.2) = big z.2 := by
      rw [h, inv_mul_cancel_left]
    exact congrArg (Subtype.val : U (n + 1) → _) h2
  right_inv A := by
    dsimp only
    rw [big_sub, mul_inv_cancel_left]
  continuous_toFun := (dia_continuous.comp continuous_fst).mul (big_continuous.comp continuous_snd)
  continuous_invFun := det_continuous.prodMk (Continuous.subtype_mk (continuous_subtypeVal.comp
    ((dia_continuous.comp det_continuous).inv.mul continuous_id)) _)

lemma det_splitU (z : Circle × G ℂ (n + 1)) : det (splitU z) = z.1 := by
  change det (dia z.1 * big z.2) = _
  rw [map_mul, det_dia, det_big, mul_one]

/-- The determinant induces an isomorphism of `π₁`. -/
theorem det_bijective (n : ℕ) : Function.Bijective (HomotopyGroup.map (N := Fin 1)
    (x := (1 : U (n + 1))) ⟨det, det_continuous⟩ (map_one det)) := by
  constructor
  · -- `diag(z, 1, …, 1)` gives a map in the other direction. The factor in `SU(n)` can be
    -- contracted.
    refine Function.LeftInverse.injective (g := HomotopyGroup.map ⟨dia, dia_continuous⟩ dia_one) ?_
    intro x
    induction x using Quotient.inductionOn with
    | h f => ?_
    have h1 : splitU (n := n) (1, 1) = 1 := by
      change dia 1 * big 1 = 1
      rw [dia_one, one_mul]
      rfl
    have hs : splitU.symm (1 : U (n + 1)) = (1, 1) := by rw [← h1, splitU.symm_apply_apply]
    let a : Ω^ (Fin 1) (G ℂ (n + 1)) 1 :=
      GenLoop.map ⟨fun A => (splitU.symm A).2, by fun_prop⟩ (congrArg Prod.snd hs) f
    have := special n 1 (.inl rfl)
    obtain ⟨H⟩ := cl_eq.1 (Subsingleton.elim (cl a) (cl GenLoop.const))
    refine (cl_eq.2 ⟨⟨⟨⟨fun z => splitU (det (f z.2), H z), splitU.continuous.comp
      ((det_continuous.comp (f.1.continuous.comp continuous_snd)).prodMk H.continuous)⟩, fun t => ?_, fun t => ?_⟩,
      fun s t ht => ?_⟩⟩).symm
    · change splitU (det (f t), H (0, t)) = f t
      rw [H.apply_zero]
      exact splitU.apply_symm_apply (f t)
    · change splitU (det (f t), H (1, t)) = dia (det (f t))
      rw [H.apply_one]
      exact mul_one _
    · change splitU (det (f t), H (s, t)) = f t
      rw [H.eq_fst s ht]
      exact splitU.apply_symm_apply (f t)
  · refine Function.RightInverse.surjective
      (g := HomotopyGroup.map ⟨dia, dia_continuous⟩ dia_one) fun x => ?_
    exact HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ (ContinuousMap.ext det_dia) x

end
end Arche.Lessons.Fibrations.UnitaryGroups
