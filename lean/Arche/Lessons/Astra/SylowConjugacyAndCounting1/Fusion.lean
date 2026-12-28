import Arche.Lessons.Astra.SylowConjugacyAndCounting1.Example

set_option autoImplicit false
namespace Arche.Lessons.Astra.SylowConjugacyAndCounting1.Fusion
noncomputable section

open Subgroup MulAction
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Generalize ExtensionsBurnsideNormalComplement1.Fusion.correct to
centralizing elements which need not lie in the Sylow subgroup. -/
lemma correct (P : Sylow p G) (x y g : G)
    (hx : x ∈ centralizer P) (hy : y ∈ centralizer P) (h : y = g*x*g⁻¹) :
    ∃ c ∈ centralizer ({y} : Set G), c*g ∈ normalizer P ∧ y = (c*g)*x*(c*g)⁻¹ := by
  let C := centralizer ({y} : Set G)
  have a : (P : Subgroup G) ≤ C := fun w hw => mem_centralizer_singleton_iff.mpr (hy w hw)
  have b : ((g • P : Sylow p G) : Subgroup G) ≤ C := by
    rintro _ ⟨w,hw,rfl⟩
    apply mem_centralizer_singleton_iff.mpr
    rw [h]
    exact (map_mul (MulAut.conj g) w x).symm.trans
      ((congrArg (MulAut.conj g) (hx w hw)).trans (map_mul (MulAut.conj g) x w))
  obtain ⟨c,hc⟩ := exists_smul_eq C ((g • P).subtype b) (P.subtype a)
  rw [Sylow.smul_subtype] at hc
  have fixed : (c.val*g) • P = P := by
    rw [mul_smul]
    exact Sylow.subtype_injective hc
  refine ⟨c.val,c.property,Sylow.smul_eq_iff_mem_normalizer.mp fixed,?_⟩
  have comm : y*c.val = c.val*y := c.property y rfl
  rw [show c.val*g*x*(c.val*g)⁻¹ = c.val*(g*x*g⁻¹)*c.val⁻¹ by group,
    ←h,←comm,mul_inv_cancel_right]

theorem fusion (P : Sylow p G) (x y : G) (h : ∃ g : G, y = g*x*g⁻¹) :
    (x ∈ centralizer P → y ∈ centralizer P → ∃ u ∈ normalizer P, y = u*x*u⁻¹) ∧
    (IsMulCommutative P → x ∈ P → y ∈ P → ∃ u ∈ normalizer P, y = u*x*u⁻¹) := by
  obtain ⟨g,hg⟩ := h
  have main (hx : x ∈ centralizer P) (hy : y ∈ centralizer P) :
      ∃ u ∈ normalizer P, y = u*x*u⁻¹ := by
    obtain ⟨c,_,hu,e⟩ := correct P x y g hx hy hg
    exact ⟨c*g,hu,e⟩
  exact ⟨main,fun _ hx hy => main (P.le_centralizer hx) (P.le_centralizer hy)⟩
theorem certificate (P : Sylow p G) :
    (∀ x y : G, x ∈ centralizer P → y ∈ centralizer P → (∃ g : G, y = g*x*g⁻¹) →
      ∃ u ∈ normalizer P, y = u*x*u⁻¹) ∧
    (IsMulCommutative P → ∀ x y : G, x ∈ P → y ∈ P → (∃ g : G, y = g*x*g⁻¹) →
      ∃ u ∈ normalizer P, y = u*x*u⁻¹) ∧
    (type_of% Example.certificate) :=
  ⟨fun x y hx hy h => (fusion P x y h).1 hx hy,
   fun comm x y hx hy h => (fusion P x y h).2 comm hx hy,
   Example.certificate⟩

end
end Arche.Lessons.Astra.SylowConjugacyAndCounting1.Fusion
