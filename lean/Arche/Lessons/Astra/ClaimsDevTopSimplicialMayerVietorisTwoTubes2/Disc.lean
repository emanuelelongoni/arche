import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Disc
noncomputable section

/-- Cellular chains with a single vertex and one oriented loop w.
The loop's target and source have the same coefficient. -/
def endpoints : ℤ →ₗ[ℤ] ℤ := LinearMap.id - LinearMap.id
abbrev Cycles := LinearMap.ker endpoints

def turn : ℤ ≃ₗ[ℤ] Cycles where
  toFun n := ⟨n,by simp [endpoints]⟩
  invFun z := z.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def w := turn 1

/-- The disc contributes one two-cell. Subdivide its attaching path
into k successive traversals, all with the positive orientation. -/
def boundary (k : ℕ) : ℤ →ₗ[ℤ] Cycles where
  toFun n := ∑ _ : Fin k, n • w
  map_add' := by intros; simp only [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp only [smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

abbrev H₁ (k : ℕ) := Cycles ⧸ LinearMap.range (boundary k)

private theorem runs (k : ℕ) (n : ℤ) :
    boundary k n = turn ((k:ℤ)*n) := by
  change (∑ _ : Fin k, n • turn 1) = _
  simp only [← map_smul,← map_sum]
  simp

private theorem quotient (k : ℕ) :
    ∃ e : H₁ k ≃ₗ[ℤ] ZMod k, e (Submodule.Quotient.mk w) = 1 := by
  let f := (Int.castRingHom (ZMod k)).toAddMonoidHom.toIntLinearMap.comp turn.symm.toLinearMap
  have ker : LinearMap.range (boundary k) = LinearMap.ker f := by
    ext x
    obtain ⟨n,rfl⟩ := turn.surjective x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    have eq : f (turn n) = (n : ZMod k) := rfl
    rw [eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [runs,turn.injective.eq_iff]
    exact ⟨fun ⟨m,h⟩ => ⟨m,h.symm⟩,fun ⟨m,h⟩ => ⟨m,h.symm⟩⟩
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨turn n,rfl⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective sur),?_⟩
  change ((1 : ℤ) : ZMod k) = 1
  simp

private theorem count (k : ℕ) : Nat.card (H₁ k) = k :=
  (Nat.card_congr (quotient k).choose.toEquiv).trans (Nat.card_zmod k)

theorem certificate :
    (∃ e : ℤ ≃ₗ[ℤ] Cycles, e 1 = w) ∧
    (∀ k : ℕ, boundary k 1 = (k:ℤ) • w ∧
      (∀ z : Cycles, z ∈ LinearMap.range (boundary k) ↔ ∃ m : ℤ, z = (k*m) • w) ∧
      (∃ e : H₁ k ≃ₗ[ℤ] ZMod k, e (Submodule.Quotient.mk w) = 1)) ∧
    Nat.card (H₁ 1) = 1 ∧ Nat.card (H₁ 2) = 2 ∧ Nat.card (H₁ 5) = 5 := by
  refine ⟨⟨turn,rfl⟩,fun k => ⟨?_,?_,quotient k⟩,count 1,count 2,count 5⟩
  · rw [runs,w,← map_smul,smul_eq_mul]
  · intro z
    simp only [LinearMap.mem_range,runs,w,← map_smul,smul_eq_mul,mul_one]
    exact ⟨fun ⟨m,h⟩ => ⟨m,h.symm⟩,fun ⟨m,h⟩ => ⟨m,h.symm⟩⟩

end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Disc
