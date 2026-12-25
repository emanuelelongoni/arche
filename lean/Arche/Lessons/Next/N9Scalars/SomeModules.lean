import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Rules for only some of the modules

Certificate for `mod.scalars.some-modules.proof`.  A class of `R`-modules is a predicate on
`ModuleCat R`.  For `I m = 0` the product `r m` with `r ∈ R/I` is `act h r`, the value at `r` of the
linear map `φ : R/I → M`, `x + I ↦ x m`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.SomeModules

universe u

variable {R : Type u} [CommRing R]

/-- `I m = 0`. -/
def Kills (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M] (m : M) : Prop :=
  ∀ x ∈ I, x • m = 0

/-- The hypotheses on the set `F` of ideals and on the class `C` of modules. -/
structure Admissible (F : Set (Ideal R)) (C : ModuleCat.{u} R → Prop) : Prop where
  nonempty : F.Nonempty
  inter : ∀ I ∈ F, ∀ J ∈ F, I ⊓ J ∈ F
  quotient : ∀ I ∈ F, C (ModuleCat.of R (R ⧸ I))
  killed : ∀ M, C M → ∀ m : M, ∃ I ∈ F, Kills I m

/-- To each module of the class `C` a map (of sets) from the module to itself is assigned. -/
abbrev Maps (C : ModuleCat.{u} R → Prop) : Type (u + 1) := ∀ M : ModuleCat.{u} R, C M → M → M

/-- The maps respect all linear maps between modules of the class. -/
def Natural {C : ModuleCat.{u} R → Prop} (t : Maps C) : Prop :=
  ∀ (M N : ModuleCat.{u} R) (hM : C M) (hN : C N) (f : M →ₗ[R] N) (m : M),
    f (t M hM m) = t N hN (f m)

section act

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If `I m = 0`, the linear map `φ : R/I → M`, `x + I ↦ x m`; so `act h r` is `r m`. -/
def act {I : Ideal R} {m : M} (h : Kills I m) : (R ⧸ I) →ₗ[R] M :=
  Submodule.liftQ I (LinearMap.toSpanSingleton R M m) fun x hx => h x hx

/-- The class of `x` acts on `m` as `x`. -/
theorem act_mk {I : Ideal R} {m : M} (h : Kills I m) (x : R) :
    act h (Submodule.Quotient.mk x) = x • m := rfl

theorem act_one {I : Ideal R} {m : M} (h : Kills I m) :
    act h (Submodule.Quotient.mk 1) = m := by rw [act_mk, one_smul]

end act

/-- `t_M(m) = r_I m` whenever `M` is in the class, `I ∈ F` and `I m = 0`. -/
def Given {F : Set (Ideal R)} {C : ModuleCat.{u} R → Prop} (t : Maps C)
    (r : ∀ I : F, R ⧸ (I : Ideal R)) : Prop :=
  ∀ (M : ModuleCat.{u} R) (hM : C M) (m : M) (I : F) (h : Kills (I : Ideal R) m),
    t M hM m = act h (r I)

/-- For `I ⊆ J` in `F` the map `R/I → R/J` sends `r_I` to `r_J`. -/
def Fits {F : Set (Ideal R)} (r : ∀ I : F, R ⧸ (I : Ideal R)) : Prop :=
  ∀ (I J : F) (h : (I : Ideal R) ≤ J), Submodule.factor h (r I) = r J

variable {F : Set (Ideal R)} {C : ModuleCat.{u} R → Prop}

/-- The element `r_I = t_{R/I}(1 + I)`. -/
def value (hC : Admissible F C) (t : Maps C) (I : F) : R ⧸ (I : Ideal R) :=
  t (ModuleCat.of R (R ⧸ (I : Ideal R))) (hC.quotient I I.2) (Submodule.Quotient.mk 1)

/-- Step 1, existence: `t_M(m) = t_M(φ(1 + I)) = φ(t_{R/I}(1 + I)) = r_I m`. -/
theorem given_value (hC : Admissible F C) {t : Maps C} (ht : Natural t) :
    Given t (value hC t) := by
  intro M hM m I h
  have key := ht (ModuleCat.of R (R ⧸ (I : Ideal R))) M (hC.quotient I I.2) hM (act h)
    (Submodule.Quotient.mk 1)
  rw [act_one] at key
  exact key.symm

/-- `I` kills `1 + I`. -/
theorem kills_one (I : Ideal R) : Kills I (Submodule.Quotient.mk 1 : R ⧸ I) := by
  intro x hx
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  exact (Submodule.Quotient.mk_eq_zero I).2 hx

/-- On `1 + I` the element `r ∈ R/I` acts by giving `r`. -/
theorem act_kills_one (I : Ideal R) (r : R ⧸ I) : act (kills_one I) r = r := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I r
  rw [act_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- Step 1, uniqueness: take `M = R/I` and `m = 1 + I`. -/
theorem eq_value (hC : Admissible F C) {t : Maps C} {r : ∀ I : F, R ⧸ (I : Ideal R)}
    (h : Given t r) : r = value hC t := by
  funext I
  have := h (ModuleCat.of R (R ⧸ (I : Ideal R))) (hC.quotient I I.2) (Submodule.Quotient.mk 1) I
    (kills_one _)
  exact (act_kills_one _ (r I)).symm.trans this.symm

/-- Step 2: the linear map `π : R/I → R/J` sends `1 + I` to `1 + J`, so `r_I` to `r_J`. -/
theorem fits_value (hC : Admissible F C) {t : Maps C} (ht : Natural t) : Fits (value hC t) := by
  intro I J h
  have key := ht (ModuleCat.of R (R ⧸ (I : Ideal R))) (ModuleCat.of R (R ⧸ (J : Ideal R)))
    (hC.quotient I I.2) (hC.quotient J J.2) (Submodule.factor h) (Submodule.Quotient.mk 1)
  exact key

section step3

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- If `K ⊆ I` and `r_K` goes to `r_I`, then `r_K m = r_I m`. -/
theorem act_factor {K I : Ideal R} (hKI : K ≤ I) {m : M} (hK : Kills K m) (hI : Kills I m)
    (r : R ⧸ K) : act hI (Submodule.factor hKI r) = act hK r := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K r
  rfl

/-- Step 3: the value `r_I m` does not depend on `I`; compare with `K = I ∩ J`. -/
theorem independent (hC : Admissible F C) {r : ∀ I : F, R ⧸ (I : Ideal R)} (hr : Fits r) {m : M}
    (I J : F) (hI : Kills (I : Ideal R) m) (hJ : Kills (J : Ideal R) m) :
    act hI (r I) = act hJ (r J) := by
  let K : F := ⟨(I : Ideal R) ⊓ J, hC.inter I I.2 J J.2⟩
  have hK : Kills (K : Ideal R) m := fun x hx => hI x hx.1
  have h1 : act hI (r I) = act hK (r K) := by
    rw [← hr K I inf_le_left, act_factor _ hK]
  have h2 : act hJ (r J) = act hK (r K) := by
    rw [← hr K J inf_le_right, act_factor _ hK]
  rw [h1, h2]

end step3

/-- The maps `t_M(m) = r_I m`, for any `I ∈ F` with `I m = 0`. -/
noncomputable def ofFamily (hC : Admissible F C) (r : ∀ I : F, R ⧸ (I : Ideal R)) : Maps C :=
  fun M hM m =>
    act (hC.killed M hM m).choose_spec.2
      (r ⟨(hC.killed M hM m).choose, (hC.killed M hM m).choose_spec.1⟩)

/-- Step 3: well defined. -/
theorem given_ofFamily (hC : Admissible F C) {r : ∀ I : F, R ⧸ (I : Ideal R)} (hr : Fits r) :
    Given (ofFamily hC r) r := fun M hM m I h =>
  independent hC hr ⟨_, (hC.killed M hM m).choose_spec.1⟩ I (hC.killed M hM m).choose_spec.2 h

/-- Step 3: additive.  The ideal `K = I ∩ J` kills `m`, `n` and `m + n`. -/
theorem additive (hC : Admissible F C) {t : Maps C} {r : ∀ I : F, R ⧸ (I : Ideal R)}
    (h : Given t r) (M : ModuleCat.{u} R) (hM : C M) (m n : M) :
    t M hM (m + n) = t M hM m + t M hM n := by
  obtain ⟨I, hI, hIm⟩ := hC.killed M hM m
  obtain ⟨J, hJ, hJn⟩ := hC.killed M hM n
  let K : F := ⟨I ⊓ J, hC.inter I hI J hJ⟩
  have km : Kills (K : Ideal R) m := fun x hx => hIm x hx.1
  have kn : Kills (K : Ideal R) n := fun x hx => hJn x hx.2
  have kmn : Kills (K : Ideal R) (m + n) := fun x hx => by
    rw [smul_add, km x hx, kn x hx, add_zero]
  rw [h M hM (m + n) K kmn, h M hM m K km, h M hM n K kn]
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (r K)
  rw [← hx, act_mk, act_mk, act_mk, smul_add]

/-- Step 3: the maps respect linear maps, since `I m = 0` gives `I f(m) = 0`. -/
theorem natural (hC : Admissible F C) {t : Maps C} {r : ∀ I : F, R ⧸ (I : Ideal R)}
    (h : Given t r) : Natural t := by
  intro M N hM hN f m
  obtain ⟨I, hI, hIm⟩ := hC.killed M hM m
  have hIf : Kills I (f m) := fun x hx => by rw [← map_smul, hIm x hx, map_zero]
  rw [h M hM m ⟨I, hI⟩ hIm, h N hN (f m) ⟨I, hI⟩ hIf]
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (r ⟨I, hI⟩)
  rw [← hx, act_mk, act_mk, map_smul]

/-- **`mod.scalars.some-modules.proof`.**
(a) If the maps `t_M` respect all linear maps, there is exactly one family `(r_I)` with
`t_M(m) = r_I m` whenever `I m = 0`, and this family fits together.
(b) Each family that fits together gives in this way exactly one system of maps `t_M`; the maps
respect all linear maps and are additive.  The maps in (a) are additive too. -/
theorem some_modules (F : Set (Ideal R)) (C : ModuleCat.{u} R → Prop) (hC : Admissible F C) :
    (∀ t : Maps C, Natural t →
      (∃! r : ∀ I : F, R ⧸ (I : Ideal R), Given t r) ∧
      (∀ r : ∀ I : F, R ⧸ (I : Ideal R), Given t r → Fits r) ∧
      ∀ (M : ModuleCat.{u} R) (hM : C M) (m n : M),
        t M hM (m + n) = t M hM m + t M hM n) ∧
    (∀ r : ∀ I : F, R ⧸ (I : Ideal R), Fits r →
      (∃! t : Maps C, Given t r) ∧
      ∀ t : Maps C, Given t r →
        Natural t ∧ ∀ (M : ModuleCat.{u} R) (hM : C M) (m n : M),
        t M hM (m + n) = t M hM m + t M hM n) := by
  refine ⟨fun t ht => ⟨⟨value hC t, given_value hC ht, fun r h => eq_value hC h⟩, ?_, ?_⟩,
    fun r hr => ⟨⟨ofFamily hC r, given_ofFamily hC hr, ?_⟩, fun t h =>
      ⟨natural hC h, additive hC h⟩⟩⟩
  · intro r h
    rw [eq_value hC h]
    exact fits_value hC ht
  · exact additive hC (given_value hC ht)
  · intro t h
    funext M hM m
    obtain ⟨I, hI, hIm⟩ := hC.killed M hM m
    rw [h M hM m ⟨I, hI⟩ hIm, given_ofFamily hC hr M hM m ⟨I, hI⟩ hIm]

end Arche.Lessons.Next.N9Scalars.SomeModules
