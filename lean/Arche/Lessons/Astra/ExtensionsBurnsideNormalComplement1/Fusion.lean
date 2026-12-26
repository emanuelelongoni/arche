import Mathlib
namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Fusion
open Subgroup MulAction
noncomputable section

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Conjugate the two Sylow subgroups inside C(y) and retain the correcting
element in C(y) as well as the resulting normalizer element. -/
lemma correct (P : Sylow p G) [IsMulCommutative P] (x y g : G)
    (hx : x ∈ P) (hy : y ∈ P) (h : y = g*x*g⁻¹) :
    ∃ c ∈ centralizer ({y} : Set G), c*g ∈ normalizer P ∧ y = (c*g)*x*(c*g)⁻¹ := by
  let C := centralizer ({y} : Set G)
  have a : (P : Subgroup G) ≤ C := by
    intro w hw
    exact mem_centralizer_singleton_iff.mpr ((P.le_centralizer hy) w hw)
  have b : ((g • P : Sylow p G) : Subgroup G) ≤ C := by
    rintro _ ⟨w,hw,rfl⟩
    rw [show C = centralizer ({y} : Set G) from rfl,mem_centralizer_singleton_iff]
    change (g*w*g⁻¹) * y = y * (g*w*g⁻¹)
    have e : w*x = x*w := (P.le_centralizer hx) w hw
    rw [h]
    exact (map_mul (MulAut.conj g) w x).symm.trans
      ((congrArg (MulAut.conj g) e).trans (map_mul (MulAut.conj g) x w))
  obtain ⟨c,hc⟩ := exists_smul_eq C ((g • P).subtype b) (P.subtype a)
  rw [Sylow.smul_subtype] at hc
  have fixed : (c.val*g) • P = P := by
    rw [mul_smul]
    exact Sylow.subtype_injective hc
  refine ⟨c.val,c.property,Sylow.smul_eq_iff_mem_normalizer.mp fixed,?_⟩
  have comm : y*c.val = c.val*y := c.property y rfl
  rw [show c.val*g*x*(c.val*g)⁻¹ = c.val*(g*x*g⁻¹)*c.val⁻¹ by group,
    ←h,←comm,mul_inv_cancel_right]

theorem certificate (P : Sylow p G) [IsMulCommutative P] (x y : G)
    (hx : x ∈ P) (hy : y ∈ P) (h : ∃ g : G, y = g*x*g⁻¹) :
    ∃ u ∈ normalizer P, y = u*x*u⁻¹ := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨c,_,hu,e⟩ := correct P x y g hx hy hg
  exact ⟨c*g,hu,e⟩

end
end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Fusion
