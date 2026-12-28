import Mathlib
import Arche.Lessons.First.W7Extensions.FalseFinite

namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Cube
open IntermediateField Module
noncomputable section

def r := (2 : ℝ) ^ (1/3 : ℝ)
abbrev L := ℚ⟮r⟯

lemma cube : r ^ 3 = 2 := by
  rw [r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma trivial (σ : L ≃ₐ[ℚ] L) : σ = 1 := by
  let g : L := AdjoinSimple.gen ℚ r
  have hg : g ^ 3 = 2 := Subtype.ext cube
  have hs : σ g ^ 3 = 2 := by rw [← map_pow, hg, map_ofNat]
  have hs' : (σ g : ℝ) ^ 3 = 2 := congrArg Subtype.val hs
  have he : σ g = g :=
    Subtype.ext ((Odd.strictMono_pow (by decide : Odd 3)).injective (hs'.trans cube.symm))
  have e : σ.toAlgHom = (1 : L ≃ₐ[ℚ] L).toAlgHom := by
    refine adjoin_algHom_ext ℚ fun x hx => ?_
    obtain rfl : x = r := hx
    exact he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun e x

theorem certificate (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] :
    Finite (E ≃ₐ[K] E) ∧
    (∀ (σ : E ≃ₐ[K] E) (x : K), σ (algebraMap K E x) = algebraMap K E x) ∧
    r ^ 3 = 2 ∧ FiniteDimensional ℚ L ∧ finrank ℚ L = 3 ∧
    (∀ σ : L ≃ₐ[ℚ] L, σ = 1) ∧ Nat.card (L ≃ₐ[ℚ] L) = 1 ∧
    fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) = ⊤ ∧
    (⊥ : IntermediateField ℚ L) < fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
  obtain ⟨hi,hd⟩ := Arche.Lessons.First.W7Extensions.FalseFinite.finrank_root
    (n := 3) Nat.prime_two (by decide) (x := r) (by exact_mod_cast cube)
  have hfin : FiniteDimensional ℚ L := adjoin.finiteDimensional hi
  have hsub : Subsingleton (L ≃ₐ[ℚ] L) := ⟨fun x y => (trivial x).trans (trivial y).symm⟩
  have he : (⊤ : Subgroup (L ≃ₐ[ℚ] L)) = ⊥ := by
    ext σ
    simp [trivial σ]
  have hf : fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) = ⊤ := by rw [he, fixedField_bot]
  refine ⟨inferInstance, fun σ x => σ.commutes x, cube, hfin, hd, trivial,
    Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩, hf, ?_⟩
  rw [hf]
  apply lt_of_le_of_ne bot_le
  intro h
  have h₁ := (IntermediateField.finrank_eq_one_iff (K := (⊤ : IntermediateField ℚ L))).mpr h.symm
  rw [IntermediateField.finrank_top', hd] at h₁
  omega

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Cube
