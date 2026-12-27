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

open Prufer

private lemma separate (x : G) (hx : x ≠ 0) : ∃ g : G →+ Q, g x ≠ 0 := by
  let n := if addOrderOf x = 0 then 2 else addOrderOf x
  have hn : 1 < n := by
    have h : addOrderOf x ≠ 1 := mt AddMonoid.addOrderOf_eq_one_iff.mp hx
    unfold n
    split_ifs <;> omega
  have dn : n ∣ addOrderOf x := by
    unfold n
    split_ifs with h
    · rw [h];exact dvd_zero _
    · exact dvd_refl _
  let r : Q := ((1 / (n : ℚ) : ℚ) : Q)
  have ord : addOrderOf r = n := by
    simpa [r] using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℚ))
      (m := 1) (n := n) (by omega) (by simp)
  let j := zmultiplesHom G x
  let f := zmultiplesHom Q r
  have ker : j.rangeRestrict.ker ≤ f.ker := by
    intro a h
    have e : a • x = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp h)
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp
      ((Int.natCast_dvd_natCast.mpr (ord.symm ▸ dn : addOrderOf r ∣ addOrderOf x)).trans
        (addOrderOf_dvd_iff_zsmul_eq_zero.mpr e))
  let ψ := j.rangeRestrict.liftOfSurjective j.rangeRestrict_surjective ⟨f,ker⟩
  have hψ : ψ (j.rangeRestrict 1) = f 1 :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  obtain ⟨g,hg⟩ := Extension.extend (Closure.rat_quotient (zmultiples (1 : ℚ))) j.range ψ
  have eq : g ((1 : ℤ) • x : G) = (1 : ℤ) • r := (hg (j.rangeRestrict 1)).trans hψ
  rw [one_smul,one_smul] at eq
  exact ⟨g,fun h => hn.ne ((ord.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr (eq.symm.trans h))).symm)⟩

theorem characters : Claim G := by
  let I := {x : G // x ≠ 0}
  choose χ hχ using fun x : I => separate G x.1 x.2
  let Φ : G →+ I → Q := AddMonoidHom.pi χ
  have inj : Injective Φ := by
    apply (injective_iff_map_eq_zero Φ).mpr
    intro x hx
    by_contra h
    exact hχ ⟨x,h⟩ (congrFun hx ⟨x,h⟩)
  exact ⟨I → Q,inferInstance,(Closure.product (fun _ : I => Q)).mpr
    (fun _ => Closure.rat_quotient (zmultiples 1)),Φ.range,⟨AddMonoidHom.ofInjective inj⟩⟩

end Arche.Lessons.Astra.AbelianDivisible2.Embedding
