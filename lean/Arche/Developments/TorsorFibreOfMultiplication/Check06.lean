import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check06

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-06`.

The check is about an arbitrary torsor `X` for `S₃`. It is certified here for the model torsor
`X = S₃ = Equiv.Perm (Fin 3)`, with `S₃` acting by left multiplication and base point `x₀ = 1`.
The transfer to an arbitrary `S₃`-torsor goes through the equivariant bijection of that torsor
with this model; it is not formalised here.

A map `f : S₃ → S₃` is equivariant when `∀ g x, f (g * x) = g * f x`. The certificate states:

* row 1: there are exactly 6 equivariant maps (counted with `Fintype.card` of a subtype, through an
  explicit equivalence with `S₃`, `f ↦ f 1`, inverse `c ↦ (x ↦ x * c)`), and every one is bijective;
* row 2: exactly one equivariant map fixes `x₀ = 1`, namely the identity;
* row 3: the only `g` for which `x ↦ g * x` is equivariant is `g = 1`.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- Equivariance of a self-map of the model torsor `S₃` (left multiplication action). -/
def Equivariant (f : S3 → S3) : Prop := ∀ g x : S3, f (g * x) = g * f x

instance (f : S3 → S3) : Decidable (Equivariant f) := by
  unfold Equivariant; infer_instance

/-- An equivariant map is determined by its value at `1`: `f x = x * f 1`. -/
theorem eq_mul_apply_one (f : S3 → S3) (hf : Equivariant f) (x : S3) : f x = x * f 1 := by
  have := hf x 1
  simpa using this

/-- Right multiplication by `c` is equivariant. -/
theorem equivariant_mul_right (c : S3) : Equivariant (fun x => x * c) := by
  intro g x
  simp [mul_assoc]

/-- The equivalence between equivariant maps and `S₃`, `f ↦ f 1`. -/
def equivSubtype : {f : S3 → S3 // Equivariant f} ≃ S3 where
  toFun f := f.1 1
  invFun c := ⟨fun x => x * c, equivariant_mul_right c⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact (eq_mul_apply_one f.1 f.2 x).symm
  right_inv c := by simp

/-- Row 1: the count is 6 (`Nat.card`, via the equivalence with `S₃`). -/
theorem card_equivariant : Nat.card {f : S3 → S3 // Equivariant f} = 6 := by
  rw [Nat.card_congr equivSubtype, Nat.card_eq_fintype_card]
  decide

/-- Row 1: the count is 6 (`Fintype.card`, using classical decidability for the subtype). -/
theorem fintype_card_equivariant :
    haveI := Classical.decPred (fun f : S3 → S3 => Equivariant f)
    Fintype.card {f : S3 → S3 // Equivariant f} = 6 := by
  rw [Fintype.card_eq_nat_card]
  exact card_equivariant

/-- Every equivariant map is bijective. -/
theorem equivariant_bijective (f : S3 → S3) (hf : Equivariant f) : Function.Bijective f := by
  have h : f = fun x => x * f 1 := funext (eq_mul_apply_one f hf)
  rw [h]
  exact ⟨fun a b hab => mul_right_cancel hab, fun y => ⟨y * (f 1)⁻¹, by simp⟩⟩

/-- Row 2: an equivariant map fixing `1` is the identity. -/
theorem equivariant_fix_eq_id (f : S3 → S3) (hf : Equivariant f) (h1 : f 1 = 1) : f = id := by
  funext x
  rw [eq_mul_apply_one f hf x, h1]
  simp

/-- Row 2: the identity is equivariant and fixes `1`. -/
theorem id_equivariant_fix : Equivariant (id : S3 → S3) ∧ (id : S3 → S3) 1 = 1 :=
  ⟨fun _ _ => rfl, rfl⟩

/-- Row 3: left multiplication by `g` is equivariant exactly for `g = 1`. -/
theorem central_iff_one : ∀ g : S3, (∀ h x : S3, g * (h * x) = h * (g * x)) ↔ g = 1 := by
  intro g
  constructor
  · intro h
    revert h g
    decide
  · rintro rfl h x
    simp

/-- The certificate. -/
theorem certificate :
    (Nat.card {f : S3 → S3 // ∀ g x : S3, f (g * x) = g * f x} = 6 ∧
      (haveI := Classical.decPred (fun f : S3 → S3 => ∀ g x : S3, f (g * x) = g * f x)
       Fintype.card {f : S3 → S3 // ∀ g x : S3, f (g * x) = g * f x} = 6) ∧
      ∀ f : S3 → S3, (∀ g x : S3, f (g * x) = g * f x) → Function.Bijective f) ∧
    ((∀ f : S3 → S3, (∀ g x : S3, f (g * x) = g * f x) → f 1 = 1 → f = id) ∧
      ((∀ g x : S3, (id : S3 → S3) (g * x) = g * (id : S3 → S3) x) ∧ (id : S3 → S3) 1 = 1)) ∧
    (∀ g : S3, (∀ h x : S3, g * (h * x) = h * (g * x)) ↔ g = 1) :=
  ⟨⟨card_equivariant, fintype_card_equivariant, equivariant_bijective⟩,
    ⟨equivariant_fix_eq_id, id_equivariant_fix⟩, central_iff_one⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check06
