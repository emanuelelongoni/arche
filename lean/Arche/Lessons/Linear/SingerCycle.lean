import Mathlib

namespace Arche.Lessons.Linear.SingerCycle
noncomputable section
open Module Matrix

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

-- dimension: Module.natCard_eq_pow_finrank counts coefficient tuples.
theorem dimension [Finite F] [Finite K] (n : ℕ) (h : Nat.card K = Nat.card F ^ n) :
    finrank F K = n := by
  have hf : 1 < Nat.card F := Finite.one_lt_card
  exact pow_right_injective₀ (Nat.zero_lt_of_lt hf) hf.ne'
    ((Module.natCard_eq_pow_finrank (K := F) (V := K)).symm.trans h)

-- linear
def left (a : Kˣ) : K →ₗ[F] K where
  toFun x := a.val * x
  map_add' _ _ := mul_add ..
  map_smul' c x := by
    change a.val * (c • x) = c • (a.val * x)
    simp only [Algebra.smul_def, mul_left_comm]

theorem compose (a b : Kˣ) (x : K) :
    left F K a (left F K b x) = left F K (a*b) x := (mul_assoc ..).symm

theorem identity (x : K) : left F K 1 x = x := one_mul x

def multiplication : Kˣ →* (K ≃ₗ[F] K) where
  toFun a :=
    { left F K a with
      invFun := left F K a⁻¹
      left_inv := fun x => by exact (compose F K a⁻¹ a x).trans (by rw [inv_mul_cancel, identity])
      right_inv := fun x => by exact (compose F K a a⁻¹ x).trans (by rw [mul_inv_cancel, identity]) }
  map_one' := by ext x; exact identity F K x
  map_mul' a b := by ext x; exact (compose F K a b x).symm

theorem linear : Function.Injective (multiplication F K) := by
  intro a b h
  apply Units.ext
  have e := congrArg (fun f : K ≃ₗ[F] K => f 1) h
  change a.val * 1 = b.val * 1 at e
  simpa using e

abbrev S := (multiplication F K).range

-- cyclic-image: Mathlib isCyclic_of_injective_ringHom for finite field units.
theorem cyclicImage [Finite K] (n : ℕ) (h : Nat.card K = Nat.card F ^ n) :
    IsCyclic (S F K) ∧ Nat.card (S F K) = Nat.card F ^ n - 1 := by
  let e := MonoidHom.ofInjective (linear F K)
  exact ⟨isCyclic_of_surjective e e.surjective,
    (Nat.card_congr e.symm.toEquiv).trans (by rw [Nat.card_units, h])⟩

-- regular: solve for the multiplier before passing to the image.
theorem solution (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃! a : Kˣ, a.val * x = y := by
  refine ⟨Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx)), ?_, ?_⟩
  · exact inv_mul_cancel_right₀ hx y
  · intro b hb
    apply Units.ext
    change b.val = y * x⁻¹
    rw [← hb, mul_inv_cancel_right₀ hx]

def Regular (H : Subgroup (K ≃ₗ[F] K)) : Prop :=
  (∀ x y : K, x ≠ 0 → y ≠ 0 → ∃! s : H, s.val x = y) ∧
  (∀ x y : K, x ≠ 0 → y ≠ 0 → ∃ s : H, s.val x = y) ∧
  (∀ s : H, ∀ x : K, x ≠ 0 → s.val x = x → s = 1)

theorem regular : Regular F K (S F K) := by
  have unique (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
      ∃! s : S F K, s.val x = y := by
    obtain ⟨a,ha,hu⟩ := solution K x y hx hy
    refine ⟨⟨_,a,rfl⟩, ha, ?_⟩
    rintro ⟨_,b,rfl⟩ hb
    exact Subtype.ext (congrArg (multiplication F K) (hu b hb))
  exact ⟨unique, fun x y hx hy => (unique x y hx hy).exists,
    fun s x hx hs => (unique x x hx hx).unique hs (show (1 : S F K).val x = x from rfl)⟩

-- matrices: conjugate by β, then identify coordinate automorphisms with GL
-- by Matrix.GeneralLinearGroup.toLin and LinearMap.GeneralLinearGroup.generalLinearEquiv.
variable {F K} {n : ℕ}
local notation "V" => (Fin n → F)
local notation "G" => Matrix.GeneralLinearGroup (Fin n) F

def conjugate (β : V ≃ₗ[F] K) : (K ≃ₗ[F] K) ≃* (V ≃ₗ[F] V) where
  toFun h := (β.trans h).trans β.symm
  invFun f := (β.symm.trans f).trans β
  left_inv h := by ext x; simp
  right_inv f := by ext x i; simp
  map_mul' h k := by ext x i; simp

def coords : G ≃* (V ≃ₗ[F] V) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

def represent (b : Basis (Fin n) F K) : (K ≃ₗ[F] K) ≃* G :=
  (conjugate b.equivFun.symm).trans coords.symm

abbrev image (b : Basis (Fin n) F K) := (S F K).map (represent b).toMonoidHom

def MatrixResult (b : Basis (Fin n) F K) : Prop :=
  IsCyclic (image b) ∧ Nat.card (image b) = Nat.card F ^ n - 1 ∧
  (∀ v w : V, v ≠ 0 → w ≠ 0 → ∃! s : image b, s.val.val *ᵥ v = w) ∧
  ∃ g : G, orderOf g = Nat.card F ^ n - 1

theorem matrices [Finite F] (b : Basis (Fin n) F K)
    (hc : IsCyclic (S F K)) (ho : Nat.card (S F K) = Nat.card F ^ n - 1)
    (hr : Regular F K (S F K)) : MatrixResult b := by
  let e := (represent b).subgroupMap (S F K)
  have hc' : IsCyclic (image b) := isCyclic_of_surjective e e.surjective
  have ho' : Nat.card (image b) = Nat.card F ^ n - 1 :=
    (Nat.card_congr e.symm.toEquiv).trans ho
  refine ⟨hc',ho',?_,?_⟩
  · intro v w hv hw
    let β := b.equivFun.symm
    have transport (h : S F K) : (e h).val.val *ᵥ v = w ↔ h.val (β v) = β w := by
      change coords (coords.symm (conjugate β h.val)) v = w ↔ _
      rw [MulEquiv.apply_symm_apply]
      exact β.symm_apply_eq
    obtain ⟨h,hh,hu⟩ := hr.1 _ _ (β.map_ne_zero_iff.mpr hv)
      (β.map_ne_zero_iff.mpr hw)
    refine ⟨e h,(transport h).mpr hh,?_⟩
    intro t ht
    obtain ⟨k,rfl⟩ := e.surjective t
    exact congrArg e (hu k ((transport k).mp ht))
  · obtain ⟨s,hs⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc'
    exact ⟨s.val, (Subgroup.orderOf_coe s).trans (hs.trans ho')⟩

theorem singerCycle [Finite F] [Finite K] (h : Nat.card K = Nat.card F ^ n) :
    finrank F K = n ∧ Function.Injective (multiplication F K) ∧
    IsCyclic (S F K) ∧ Nat.card (S F K) = Nat.card F ^ n - 1 ∧
    Regular F K (S F K) ∧ (∀ b : Basis (Fin n) F K, MatrixResult b) ∧
    ∃ g : G, orderOf g = Nat.card F ^ n - 1 := by
  have hd := dimension F K n h
  have hi := linear F K
  obtain ⟨hc,ho⟩ := cyclicImage F K n h
  have hr := regular F K
  have hm := fun b : Basis (Fin n) F K => matrices b hc ho hr
  exact ⟨hd,hi,hc,ho,hr,hm,(hm (Module.finBasisOfFinrankEq F K hd)).2.2.2⟩

end
end Arche.Lessons.Linear.SingerCycle
