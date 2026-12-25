import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.W6Modules.Natural

universe u

variable {R : Type u} [Ring R]

variable (R) in
/-- mod.first.natural, an additive map `t_M : M → M` for each left `R`-module `M`. -/
abbrev Family := ∀ (M : Type u) [AddCommGroup M] [Module R M], M →+ M

/-- mod.first.natural, the family is respected by all linear maps. -/
def Respected (t : Family R) : Prop :=
  ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : M), f (t M m) = t N (f m)

/-- mod.first.natural, the family is multiplication by `r`. -/
def ActsAs (t : Family R) (r : R) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] (m : M), t M m = r • m

/-- mod.first.natural.proof step 1, the linear map `φ : R → M` with `φ(x) = xm`. -/
def through {M : Type u} [AddCommGroup M] [Module R M] (m : M) : R →ₗ[R] M where
  toFun x := x • m
  map_add' x y := add_smul x y m
  map_smul' x y := mul_smul x y m

/-- mod.first.natural.proof step 1, `φ(1) = m`. -/
theorem through_one {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    through (R := R) m 1 = m := one_smul R m

/-- mod.first.natural.proof step 1, the chain of equalities. Additivity of the maps is not
assumed, as the note on the hypotheses says. -/
theorem value (t : ∀ (M : Type u) [AddCommGroup M] [Module R M], M → M)
    (ht : ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (f : M →ₗ[R] N) (m : M), f (t M m) = t N (f m))
    (M : Type u) [AddCommGroup M] [Module R M] (m : M) : t M m = t R (1 : R) • m :=
  calc
    t M m = t M (through (R := R) m 1) := by rw [through_one]
    _ = through m (t R (1 : R)) := (ht R M (through m) 1).symm
    _ = t R (1 : R) • m := rfl

/-- mod.first.natural.proof step 1, no other element has the property. -/
theorem only (t : Family R) (r : R) (h : ActsAs t r) : r = t R (1 : R) :=
  calc
    r = r * 1 := (mul_one r).symm
    _ = t R (1 : R) := (h R 1).symm

/-- mod.first.natural.proof step 2, the additive maps `m ↦ rm`. -/
def mult (r : R) : Family R := fun _ _ _ =>
  { toFun := fun m => r • m
    map_zero' := smul_zero r
    map_add' := smul_add r }

/-- mod.first.natural.proof step 2, linear maps respect them. -/
theorem mult_respected (r : R) : Respected (mult r) :=
  fun _ _ _ _ _ _ f m => map_smul f r m

/-- mod.first.natural.proof step 2, the sum of two families. -/
def sum (t t' : Family R) : Family R := fun M _ _ => t M + t' M

/-- mod.first.natural.proof step 2, the composite of two families, `t` after `t'`. -/
def composite (t t' : Family R) : Family R := fun M _ _ => (t M).comp (t' M)

/-- mod.first.natural.proof step 2, sums of families are sums in `R`. -/
theorem sum_acts (t t' : Family R) (r s : R) (h : ActsAs t r) (h' : ActsAs t' s) :
    ActsAs (sum t t') (r + s) := fun M _ _ m =>
  calc
    t M m + t' M m = r • m + s • m := by rw [h M m, h' M m]
    _ = (r + s) • m := (add_smul r s m).symm

/-- mod.first.natural.proof step 2, composites of families are products in `R`. -/
theorem composite_acts (t t' : Family R) (r s : R) (h : ActsAs t r) (h' : ActsAs t' s) :
    ActsAs (composite t t') (r * s) := fun M _ _ m =>
  calc
    t M (t' M m) = r • s • m := by rw [h' M m, h M]
    _ = (r * s) • m := (mul_smul r s m).symm

/-- mod.first.natural via mod.first.natural.proof steps 1–2: the unique element, the converse,
and the correspondence of sums and composites with sums and products. -/
theorem natural (R : Type u) [Ring R] :
    (∀ t : Family R, Respected t → ∃! r : R, ActsAs t r) ∧
    (∀ r : R, Respected (mult r) ∧ ActsAs (mult r) r) ∧
    (∀ (t t' : Family R) (r s : R), ActsAs t r → ActsAs t' s →
      ActsAs (sum t t') (r + s) ∧ ActsAs (composite t t') (r * s)) :=
  ⟨fun t ht => ⟨t R (1 : R), fun M _ _ m => value (fun M _ _ => t M) ht M m, only t⟩,
    fun r => ⟨mult_respected r, fun _ _ _ _ => rfl⟩,
    fun t t' r s h h' => ⟨sum_acts t t' r s h h', composite_acts t t' r s h h'⟩⟩

end Arche.Lessons.First.W6Modules.Natural
