import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Sign
abbrev P := ℤ × ℤ
def relations := Submodule.span ℤ ({(1,-1),(1,1)} : Set P)
def parity : P →ₗ[ℤ] ZMod 2 where
  toFun v := ((v.1+v.2 : ℤ) : ZMod 2)
  map_add' x y := by simp; ring
  map_smul' k x := by simp [zsmul_eq_mul]

theorem certificate : Nat.card (P ⧸ relations) = 2 := by
  have h : relations = LinearMap.ker parity := by
    ext ⟨x,y⟩
    rw [relations,Submodule.mem_span_pair,LinearMap.mem_ker]
    change _ ↔ ((x+y : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Prod.mk.injEq,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_neg,
      Nat.cast_ofNat]
    constructor
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨b,by ring⟩
    · rintro ⟨b,hb⟩
      exact ⟨x-b,b,by omega,by omega⟩
  have onto : Function.Surjective parity := by
    intro x
    refine ⟨(x.val,0),?_⟩
    simp [parity]
  let e := (Submodule.quotEquivOfEq _ _ h).trans (parity.quotKerEquivOfSurjective onto)
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Sign
