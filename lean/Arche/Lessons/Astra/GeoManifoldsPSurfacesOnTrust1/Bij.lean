import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Shared
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Ray
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Bij
noncomputable section
open Set Shared
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma bij (φ : E → ℝ) (hp : ContDiff ℝ ∞ φ) (U : Set E) (hz : (0:E) ∈ U)
    (hs : ∀ x, x ∈ U ↔ 0 < φ x)
    (hseg : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, 0 < φ (t • x)) :
    BijOn (fun x => rho φ x • x) U univ := by
  have aux (x y : E) (hy : y ∈ U) (he : rho φ x • x = rho φ y • y)
      (hle : rho φ y ≤ rho φ x) : x = y := by
    have ht : rho φ y / rho φ x ∈ Icc (0:ℝ) 1 :=
      ⟨(div_pos (pos φ y) (pos φ x)).le, (div_le_one (pos φ x)).mpr hle⟩
    have eq : (rho φ y / rho φ x) • y = x := by
      rw [div_eq_inv_mul, mul_smul, ← he, inv_smul_smul₀ (pos φ x).ne']
    have h := mono φ hp.continuous y (hseg y hy) ht (right_mem_Icc.mpr zero_le_one) ht.2
    simp only [eq, one_smul] at h
    rwa [le_antisymm h hle, div_self (pos φ y).ne', one_smul, eq_comm] at eq
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro x hx y hy e
    rcases le_total (rho φ y) (rho φ x) with h|h
    · exact aux x y hy e h
    · exact (aux y x hx e.symm h).symm
  · intro y _
    by_cases h : y = 0
    · exact ⟨0,hz,by simp [h]⟩
    have n := norm_pos_iff.mpr h
    obtain ⟨s,hs',ht,he⟩ := Ray.onto (fun t : ℝ => φ (t • y) / ‖y‖)
      ((hp.comp (contDiff_id.smul contDiff_const)).div_const _) (by
        simpa using div_pos ((hs 0).mp hz) n)
    refine ⟨s • y, (hs _).mpr (by simpa using (lt_div_iff₀ n).mp (ht s (right_mem_Icc.mpr hs'.1))), ?_⟩
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, intervalIntegral.integral_const_mul, mul_pow] at he
    change rho φ (s • y) • s • y = y
    rw [← mul_smul,scale,he,one_smul]
end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Bij
