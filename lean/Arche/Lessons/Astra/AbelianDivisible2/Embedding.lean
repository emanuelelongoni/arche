import Arche.Lessons.Astra.AbelianDivisible1.Prufer
import Arche.Lessons.Astra.AbelianDivisible1.Extension

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Embedding

open Arche.Lessons.Astra.AbelianDivisible1 Shared
open Function AddSubgroup QuotientAddGroup

universe u
variable (G : Type u) [AddCommGroup G]

def Claim (G : Type u) [AddCommGroup G] : Prop :=
  ∃ E : Type u, ∃ _ : AddCommGroup E, Divisible E ∧ ∃ H : AddSubgroup E, Nonempty (G ≃+ H)

theorem presentation : Claim G := by
  let π : (G →₀ ℤ) →+ G := Finsupp.liftAddHom (zmultiplesHom G)
  have sur : Surjective π := fun x =>
    ⟨Finsupp.single x 1,(Finsupp.liftAddHom_apply_single _ _ _).trans (one_smul ℤ x)⟩
  let j : (G →₀ ℤ) →+ (G →₀ ℚ) := Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom
  have inj : Injective j := by
    intro v w h
    ext i
    have e : (v i : ℚ) = w i := DFunLike.congr_fun h i
    exact_mod_cast e
  let R := π.ker.map j
  let f := (mk' R).comp j
  have ker : π.ker = f.ker := by
    ext x
    change x ∈ π.ker ↔ ((j x : G →₀ ℚ) : (G →₀ ℚ) ⧸ R) = 0
    rw [eq_zero_iff]
    exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,hy,e⟩ => inj e ▸ hy⟩
  refine ⟨(G →₀ ℚ) ⧸ R,inferInstance,Closure.quotient R ?_,f.range,
    ⟨(quotientKerEquivOfSurjective π sur).symm.trans
      ((quotientAddEquivOfEq ker).trans (quotientKerEquivRange f))⟩⟩
  intro n hn x
  refine ⟨(n : ℚ)⁻¹ • x,?_⟩
  change n • ((n : ℚ)⁻¹ • x) = x
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

end Arche.Lessons.Astra.AbelianDivisible2.Embedding
