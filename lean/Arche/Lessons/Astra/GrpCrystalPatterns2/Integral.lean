import Arche.Lessons.Astra.GrpCrystalPatterns2.Frames
import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundBase

/-! Writing the point group in a short integral frame. The first theorem supplies
the simultaneous real and integral basis, and the catalogue changes it unimodularly. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Integral

open Arche.Lessons.Crystals.Bieberbach Module Matrix Shared RoundBase
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
variable {n : ℕ}

def matrixEquiv (g : IntGL n) : Vec n ≃ₗ[ℝ] Vec n where
  toFun := linAct g
  invFun := linAct g⁻¹
  left_inv x := by rw [← linAct_mul, inv_mul_cancel, linAct_one]
  right_inv x := by rw [← linAct_mul, mul_inv_cancel, linAct_one]
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' c x := Matrix.mulVec_smul _ _ _

lemma matrix_integral (g : IntGL n) (x : Vec n) :
    linAct g x ∈ Set.range embedZ ↔ x ∈ Set.range embedZ := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_,(linAct_int g⁻¹ z).symm.trans (by rw [h,← linAct_mul, inv_mul_cancel,linAct_one])⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(linAct_int g z).symm⟩

lemma faithful {a b : IntGL n} (h : ∀ x, linAct a x = linAct b x) : a = b := by
  have e : realMat a = realMat b := Matrix.mulVec_injective (funext h)
  apply Units.ext
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun m => m i j) e)

lemma basis_comb (b : Basis (Fin n) ℝ V) (z : ZVec n) :
    b.equivFun.symm (embedZ z) = ∑ i, z i • b i := by
  simp only [Basis.equivFun_symm_apply, embedZ, Int.cast_smul_eq_zsmul]

lemma basis_integral (b : Basis (Fin n) ℝ V) (x : V) :
    b.equivFun x ∈ Set.range embedZ ↔ x ∈ Submodule.span ℤ (Set.range b) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun z => ?_
  rw [← basis_comb, b.equivFun.symm_apply_eq]

lemma basis_matrix (b : Basis (Fin n) ℝ V) (A : V ≃ₗᵢ[ℝ] V) (g : IntGL n)
    (h : ∀ j, A (b j) = ∑ i, g.val i j • b i) (x : V) :
    b.equivFun (A x) = linAct g (b.equivFun x) := by
  have e : b.equivFun.toLinearMap.comp A.toLinearEquiv.toLinearMap =
      (matrixEquiv g).toLinearMap.comp b.equivFun.toLinearMap := by
    apply b.ext
    intro j
    change b.equivFun (A (b j)) = realMat g *ᵥ b.equivFun (b j)
    have col : b.equivFun (b j) = Pi.single j (1 : ℝ) := by
      funext i; simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
    rw [col, Matrix.mulVec_single_one]
    apply b.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, h]
    exact (basis_comb b (g.val.col j)).symm
  exact LinearMap.congr_fun e x

structure Frame (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (H : Subgroup (IntGL n)) where
  F : V ≃ₗ[ℝ] Vec n
  matrices : pointGroup Γ ≃* H
  integral : ∀ x, F x ∈ Set.range embedZ ↔ x ∈ lattice Γ
  acts : ∀ (A : pointGroup Γ) (x : V),
    F ((A : V ≃ₗᵢ[ℝ] V) x) = linAct (matrices A) (F x)

lemma group_frame (f : pointGroup Γ →* IntGL n) (hi : Function.Injective f)
    {H : Subgroup (IntGL n)} (U : IntGL n)
    (hu : ∀ g, g ∈ f.range ↔ U⁻¹ * g * U ∈ H) :
    ∃ m : pointGroup Γ ≃* H, ∀ A, (m A : IntGL n) = U⁻¹ * f A * U := by
  let m : pointGroup Γ →* H :=
    { toFun := fun A => ⟨_,(hu (f A)).mp ⟨A,rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have bij : Function.Bijective m := by
    constructor
    · intro a b e
      have q : U⁻¹ * f a * U = U⁻¹ * f b * U := congrArg Subtype.val e
      exact hi (mul_left_cancel (mul_right_cancel q))
    · intro g
      have mem : U * (g : IntGL n) * U⁻¹ ∈ f.range := by
        rw [hu]; simp [mul_assoc]
      obtain ⟨a,ha⟩ := mem
      refine ⟨a,Subtype.ext ?_⟩
      change U⁻¹ * f a * U = _
      rw [ha]; simp [mul_assoc]
  exact ⟨MulEquiv.ofBijective m bij, fun _ => rfl⟩

theorem coordinates [FiniteDimensional ℝ V] (hn : finrank ℝ V = n)
    (h : IsCrystallographic Γ) {S : Set (Subgroup (IntGL n))} (cat : Catalogue S) :
    ∃ H ∈ S, Nonempty (Frame Γ H) := by
  obtain ⟨⟨b,hb,_,f,hi,c⟩,⟨fin,_⟩,_⟩ := bieberbach.{u,u} hn h
  have fr : Finite f.range := by
    have := fin
    exact Finite.of_surjective _ f.rangeRestrict_surjective
  obtain ⟨H,m,U,hu⟩ := cat.2.2 f.range fr
  obtain ⟨p,hp⟩ := group_frame f hi U hu
  refine ⟨H,m,⟨⟨b.equivFun.trans (matrixEquiv U⁻¹), p, ?_, ?_⟩⟩⟩
  · intro x
    exact (matrix_integral _ _).trans ((basis_integral b x).trans (hb x).symm)
  · intro A x
    change linAct U⁻¹ (b.equivFun ((A : V ≃ₗᵢ[ℝ] V) x)) =
      linAct (p A) (linAct U⁻¹ (b.equivFun x))
    rw [basis_matrix b _ (f A) (c A), hp, ← linAct_mul, ← linAct_mul, mul_inv_cancel_right]

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Integral
