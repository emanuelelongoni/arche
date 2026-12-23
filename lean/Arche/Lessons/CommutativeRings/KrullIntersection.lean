import Mathlib

namespace Arche.Lessons.CommutativeRings.KrullIntersection

variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- ring.comm.krull-intersection.proof (a). Degree zero adds only the top module. -/
theorem annihilator (I : Ideal R) :
    ∃ a ∈ I, ∀ x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M), (1 - a) • x = 0 := by
  let N := (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M)
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul N
  have cut (k : ℕ) : I ^ k • ⊤ ⊓ N = N := inf_eq_right.mpr (iInf_le _ k)
  have eq := hc (c+1) (by omega)
  rw [cut, cut, Nat.add_sub_cancel_left, pow_one] at eq
  have fg : N.FG := IsNoetherian.noetherian N
  obtain ⟨a, ha, h⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I N fg eq.le
  exact ⟨a, ha, fun x hx => by rw [sub_smul, one_smul, h x hx, sub_self]⟩

/-- ring.comm.krull-intersection.proof (b). -/
theorem radical (I : Ideal R) (h : ∀ J : Ideal R, J.IsMaximal → I ≤ J) :
    (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) = ⊥ := by
  obtain ⟨a, ha, kill⟩ := annihilator (M := M) I
  have u : IsUnit (1-a) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [← Ideal.jacobson_bot]
    rw [Ideal.jacobson, Ideal.mem_sInf]
    intro J hJ
    simpa using J.neg_mem (h J hJ.2 ha)
  exact bot_unique fun x hx => u.smul_eq_zero.mp (kill x hx)

/-- ring.comm.krull-intersection.proof (c). -/
theorem domain [IsDomain R] (I : Ideal R) (h : I ≠ ⊤) :
    (⨅ n : ℕ, I ^ n) = ⊥ := by
  obtain ⟨a, ha, kill⟩ := annihilator (M := R) I
  have ne : 1-a ≠ 0 := fun e => h ((Ideal.eq_top_iff_one I).mpr ((sub_eq_zero.mp e).symm ▸ ha))
  apply bot_unique
  intro x hx
  apply (mul_eq_zero.mp (kill x ?_)).resolve_left ne
  simpa [smul_eq_mul] using hx

/-- ring.comm.krull-intersection.proof. All three conclusions. -/
theorem certificate (I : Ideal R) :
    (∃ a ∈ I, ∀ x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M), (1-a) • x = 0) ∧
    ((∀ J : Ideal R, J.IsMaximal → I ≤ J) → (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) = ⊥) ∧
    (IsDomain R → I ≠ ⊤ → (⨅ n : ℕ, I ^ n) = ⊥) :=
  ⟨annihilator I, radical I, fun _ => domain I⟩

end Arche.Lessons.CommutativeRings.KrullIntersection
