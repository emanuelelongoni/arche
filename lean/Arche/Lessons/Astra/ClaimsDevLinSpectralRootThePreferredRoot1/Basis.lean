import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Basis

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def roots (A : M) := {R : M | R.IsSymm ∧ R ^ 2 = A}

theorem transport (A : M) (e : M ≃⋆ₐ[ℝ] M) :
    roots (e A) = e '' roots A := by
  ext B
  obtain ⟨R,rfl⟩ := e.surjective B
  have inj : Function.Injective (fun x : M => e x) := e.injective
  have mem : e R ∈ e '' roots A ↔ R ∈ roots A := by
    simp only [Set.mem_image, inj.eq_iff, exists_eq_right]
  change e R ∈ roots (e A) ↔ e R ∈ e '' roots A
  rw [mem]
  change ((e R).IsSymm ∧ e R ^ 2 = e A) ↔ R.IsSymm ∧ R ^ 2 = A
  rw [← isHermitian_iff_isSymm, ← isHermitian_iff_isSymm,
    isHermitian_iff_isSelfAdjoint, isHermitian_iff_isSelfAdjoint]
  unfold IsSelfAdjoint
  rw [← map_star, ← map_pow, inj.eq_iff, inj.eq_iff]

theorem reduce (T : M) (h : T.PosSemidef) :
    let l := h.1.eigenvalues 0
    let m := h.1.eigenvalues 1
    let D := diagonal ![l,m]
    (roots T).ncard = (roots D).ncard ∧ ((roots T).Infinite ↔ (roots D).Infinite) := by
  intro l m D
  let e := Unitary.conjStarAlgAut ℝ M h.1.eigenvectorUnitary
  have eq : T = e D := by
    have hd : RCLike.ofReal (K := ℝ) ∘ h.1.eigenvalues = ![l,m] := by
      funext i
      fin_cases i <;> rfl
    have g := h.1.spectral_theorem
    rw [hd] at g
    exact g
  have hr : roots T = e '' roots D := congrArg roots eq |>.trans (transport D e)
  rw [hr]
  exact ⟨Set.ncard_image_of_injective _ e.injective, Set.infinite_image_iff e.injective.injOn⟩

end Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Basis
