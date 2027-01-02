import Mathlib

namespace Arche.Lessons.Astra.FreeRank1.Squares

open Subgroup

noncomputable section

def sq (G : Type*) [Group G] := closure (Set.range (fun g : G => g ^ 2))

instance normal (G : Type*) [Group G] : (sq G).Normal := by
  apply normalizer_eq_top_iff.mp
  apply top_unique
  apply le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩
  exact subset_closure ⟨h*g*h⁻¹,conj_pow⟩

lemma map_sq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (sq G).map e.toMonoidHom = sq H := by
  rw [sq,sq,MonoidHom.map_closure]
  congr 1
  ext h
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨e g,(map_pow e g 2).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨g,rfl⟩ := e.surjective x
    exact ⟨_,⟨g,rfl⟩,map_pow e g 2⟩

abbrev Q (X : Type*) := FreeGroup X ⧸ sq (FreeGroup X)
abbrev V (X : Type*) := Additive (Q X)

variable {X Y : Type*}

lemma exponent (u : Q X) : u^2 = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact subset_closure ⟨g,rfl⟩

lemma self_inv (u : Q X) : u⁻¹ = u := by
  exact inv_eq_of_mul_eq_one_right ((pow_two u).symm.trans (exponent u))

local instance comm (X : Type*) : CommGroup (Q X) where
  toGroup := inferInstance
  mul_comm u v := by
    calc
      u*v = (u*v)⁻¹ := (self_inv _).symm
      _ = v*u := by rw [mul_inv_rev,self_inv,self_inv]

local instance space (X : Type*) : Module (ZMod 2) (V X) :=
  AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    exact (show x.toMul*x.toMul = 1 from (pow_two _).symm.trans (exponent _)))

def proj (X : Type*) := QuotientGroup.mk' (sq (FreeGroup X))
def gen (x : X) : V X := Additive.ofMul (proj X (FreeGroup.of x))

lemma spans : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (gen (X := X))) := by
  let S := Submodule.span (ZMod 2) (Set.range (gen (X := X)))
  intro z _
  obtain ⟨w,hw⟩ := QuotientGroup.mk_surjective z.toMul
  change proj X w = z.toMul at hw
  change Additive.ofMul z.toMul ∈ S
  rw [← hw]
  clear hw
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact S.zero_mem
  | of x => exact Submodule.subset_span ⟨x,rfl⟩
  | inv_of x ih => rw [map_inv]; exact S.neg_mem ih
  | mul x y hx hy => rw [map_mul]; exact S.add_mem hx hy

def parity (X : Type*) : FreeGroup X →* Multiplicative (X →₀ ZMod 2) :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (Finsupp.single x 1)

lemma kills (X : Type*) : sq (FreeGroup X) ≤ (parity X).ker := by
  rw [sq,closure_le]
  rintro _ ⟨g,rfl⟩
  change parity X (g^2) = 1
  rw [map_pow,pow_two]
  change (parity X g).toAdd + (parity X g).toAdd = 0
  rw [← two_smul (ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul]

def coords (X : Type*) : V X →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  AddMonoidHom.toZModLinearMap 2
    (MonoidHom.toAdditiveLeft (QuotientGroup.lift _ (parity X) (kills X)))

lemma coords_gen (x : X) : coords X (gen x) = Finsupp.single x 1 := by
  change (parity X (FreeGroup.of x)).toAdd = _
  rw [parity,FreeGroup.lift_apply_of]
  rfl

def basis (X : Type*) : Module.Basis X (ZMod 2) (V X) := by
  refine Module.Basis.mk (LinearIndependent.of_comp (coords X) ?_) spans
  rw [show coords X ∘ gen = fun x => Finsupp.single x 1 from funext coords_gen]
  exact Finsupp.linearIndependent_single_one _ _

theorem certificate (e : FreeGroup X ≃* FreeGroup Y) : Nonempty (X ≃ Y) := by
  let d : Q X ≃* Q Y := QuotientGroup.congr _ _ e (map_sq e)
  let a := MulEquiv.toAdditive d
  let l : V X ≃ₗ[ZMod 2] V Y := LinearEquiv.ofBijective
    (AddMonoidHom.toZModLinearMap 2 a.toAddMonoidHom) a.bijective
  exact ⟨((basis X).map l).indexEquiv (basis Y)⟩

end


end Arche.Lessons.Astra.FreeRank1.Squares
