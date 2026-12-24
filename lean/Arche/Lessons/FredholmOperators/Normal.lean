import Arche.Lessons.FredholmOperators.FalseStrong

noncomputable section
open Submodule Module
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators.Normal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Part (a), first direction: a compact operator does not change the index. -/
theorem index_of_invertible {T F : H →L[ℂ] H} (hT : Fredholm T) (hF : FiniteRank F)
    (h : IsUnit (T + F)) : index T = 0 := by
  rw [← (Perturbation.compact hT hF.compact).2]
  exact (fredholm_of_isUnit h).2

/-- Part (a), second direction: map the kernel onto the perpendicular complement of the image. -/
theorem correction {T : H →L[ℂ] H} (hT : Fredholm T) (h : index T = 0) :
    ∃ F : H →L[ℂ] H, FiniteRank F ∧ finrank ℂ F.range = finrank ℂ T.ker ∧ IsUnit (T + F) := by
  have := hT.ker
  have := hT.coker
  have closed : IsClosed (T.range : Set H) := (Atkinson.inverse hT).1
  have : CompleteSpace T.range := closed.completeSpace_coe
  let W := T.rangeᗮ
  let q : (H ⧸ T.range) ≃ₗ[ℂ] W := quotientEquivOfIsCompl _ _ T.range.isCompl_orthogonal
  have : FiniteDimensional ℂ W := q.finiteDimensional
  have dim : finrank ℂ T.ker = finrank ℂ W := by
    rw [← q.finrank_eq]
    unfold index at h
    omega
  let J : T.ker ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ dim
  let P : H →L[ℂ] T.ker := T.ker.orthogonalProjectionOnto
  let F : H →L[ℂ] H := W.subtypeL.comp (J.toLinearMap.toContinuousLinearMap.comp P)
  have hF (x : H) : F x = J (P x) := rfl
  have fix (k : T.ker) : P k = k := T.ker.orthogonalProjectionOnto_mem_subspace_eq_self k
  have ran : F.range = W := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (J (P x)).2
    · intro hy
      refine ⟨J.symm ⟨y, hy⟩, ?_⟩
      change F (J.symm ⟨y, hy⟩) = y
      rw [hF, fix, J.apply_symm_apply]
  have fr : FiniteRank F := by
    unfold FiniteRank
    rw [ran]
    infer_instance
  refine ⟨F, fr, by rw [ran, dim], isUnit_of_bijective ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    change T x + F x = 0 at hx
    -- `T x = -F x` lies in the image and in its complement
    have z : T x = 0 := by
      refine disjoint_def.mp T.range.orthogonal_disjoint _ ⟨x, rfl⟩ ?_
      rw [eq_neg_of_add_eq_zero_left hx]
      exact W.neg_mem (J (P x)).2
    rw [z, zero_add, hF, ZeroMemClass.coe_eq_zero, J.map_eq_zero_iff] at hx
    have e := congrArg Subtype.val (fix ⟨x, z⟩)
    exact e.symm.trans (congrArg Subtype.val hx)
  · intro y
    obtain ⟨_, ⟨v, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (T.range.sup_orthogonal_of_hasOrthogonalProjection ▸ mem_top : y ∈ T.range ⊔ T.rangeᗮ)
    -- choose `u` perpendicular to the kernel with `T u = T v`
    let u := v - (P v : H)
    have Tu : T u = T v := by
      change T (v - (P v : H)) = T v
      rw [map_sub, show T (P v : H) = 0 from (P v).2, sub_zero]
    have Pu : P u = 0 := by
      change P (v - (P v : H)) = 0
      rw [map_sub, fix, sub_self]
    let k := J.symm ⟨w, hw⟩
    refine ⟨u + k, ?_⟩
    change T (u + (k : H)) + F (u + (k : H)) = T v + w
    rw [map_add, show T (k : H) = 0 from k.2, add_zero, Tu, hF, map_add, Pu, zero_add, fix,
      J.apply_symm_apply]

/-- Part (b), the key step: a normal operator has the kernel of its adjoint, so a normal Fredholm
operator has the index 0. -/
theorem normal_index {N : H →L[ℂ] H} (hN : N * N† = N† * N) (hF : Fredholm N) : index N = 0 := by
  have norms (x : H) : ‖N x‖ ^ 2 = ‖(N†) x‖ ^ 2 := by
    have h : ⟪N x, N x⟫_ℂ = ⟪(N†) x, (N†) x⟫_ℂ := by
      calc ⟪N x, N x⟫_ℂ = ⟪(N† * N) x, x⟫_ℂ := (N.adjoint_inner_left x (N x)).symm
        _ = ⟪(N * N†) x, x⟫_ℂ := by rw [hN]
        _ = ⟪(N†) x, (N†) x⟫_ℂ := (N.adjoint_inner_right ((N†) x) x).symm
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  have ker : N.ker = (N†).ker := by
    ext x
    change N x = 0 ↔ (N†) x = 0
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norms, sq_eq_zero_iff, norm_eq_zero]
  unfold index
  rw [Index.codim_eq hF, ← ker, sub_self]

open FalseStrong (E)

/-- Part (b): the shift is not the sum of a normal and a compact operator. -/
theorem shift {S : E →L[ℂ] E} (first : ∀ a, S a 0 = 0) (next : ∀ a n, S a (n + 1) = a n) :
    ¬ ∃ N K : E →L[ℂ] E, N * N† = N† * N ∧ Compact K ∧ S = N + K := by
  -- the shift is the operator `T_0` of ana.fredholm.false-strong.witness
  have e : S = FalseStrong.T 0 := by
    ext a k
    rw [FalseStrong.T_apply]
    cases k with
    | zero => simpa using first a
    | succ k => simpa using next a k
  obtain ⟨hS, -, i⟩ := FalseStrong.T_index 0
  rw [← e] at hS i
  rintro ⟨N, K, hN, hK, rfl⟩
  obtain ⟨f, j⟩ := Perturbation.compact hS (show Compact (-K) from hK.neg)
  rw [add_neg_cancel_right] at f j
  rw [normal_index hN f, i] at j
  norm_num at j

/-- x.ana.fredholm.normal.solution, both parts. In (a) the operator `F` can be chosen with the rank
`dim ker T`. In (b) the shift exists and is not the sum of a normal and a compact operator. -/
theorem solution :
    (∀ T : H →L[ℂ] H, Fredholm T →
      (index T = 0 ↔ ∃ F : H →L[ℂ] H, FiniteRank F ∧ IsUnit (T + F)) ∧
      (index T = 0 → ∃ F : H →L[ℂ] H, FiniteRank F ∧ finrank ℂ F.range = finrank ℂ T.ker ∧
        IsUnit (T + F))) ∧
    ∃ S : E →L[ℂ] E, (∀ a, S a 0 = 0) ∧ (∀ a n, S a (n + 1) = a n) ∧
      ¬ ∃ N K : E →L[ℂ] E, N * N† = N† * N ∧ Compact K ∧ S = N + K := by
  refine ⟨fun T hT => ⟨⟨fun h => ?_, fun ⟨F, hF, u⟩ => index_of_invertible hT hF u⟩,
    correction hT⟩, FalseStrong.T 0, ?_, ?_, ?_⟩
  · obtain ⟨F, hF, -, u⟩ := correction hT h
    exact ⟨F, hF, u⟩
  · exact fun a => by simp [FalseStrong.T_apply]
  · exact fun a n => by simp [FalseStrong.T_apply]
  · exact shift (fun a => by simp [FalseStrong.T_apply]) fun a n => by simp [FalseStrong.T_apply]

end Arche.Lessons.FredholmOperators.Normal
