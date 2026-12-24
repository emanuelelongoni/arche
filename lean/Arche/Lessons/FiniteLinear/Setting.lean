import Arche.Lessons.Characters.Frobenius
import Arche.Lessons.Induction.Support
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The group of invertible two by two matrices over a finite field

Definitions of `grp.finite-linear.setting` and `grp.finite-linear.classes`, for all files of the
cluster `grp-finite-linear`. `F` is a finite field with `q = Nat.card F` elements, and `E` is a
field with an `F`-basis `b` of two elements, so that `E` has `q ^ 2` elements.
A character of `F ∖ {0}` is a homomorphism `Fˣ →* ℂˣ`, and one of `E ∖ {0}` is a homomorphism
`Eˣ →* ℂˣ`. The inner product is `pair` of `Arche.Lessons.Characters.Frobenius`; for characters it
is `pr` of `Arche.Lessons.Induction.Support` (`pair_eq_pr`).
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Setting
open Matrix Module Representation
open Arche.Lessons.Induction.Support Arche.Lessons.Characters.Frobenius
open Arche.Lessons.Characters.Shared (conjugate)
open scoped Classical ComplexConjugate MatrixGroups
attribute [local instance 2000] Fintype.ofFinite

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The matrix `a · 1`. -/
def sc (a : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, (a : F)] (by simp [det_fin_two])

/-- The matrix `u_a`. -/
def uu (a : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), 1; 0, (a : F)] (by simp [det_fin_two])

/-- The matrix `d_{a,b}`. -/
def dg (a b : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, (b : F)] (by simp [det_fin_two])

/-- The matrix `u(x)`. -/
def uni (x : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [det_fin_two])

/-- The matrix `m_z` of the multiplication by `z` in the basis `b`. -/
def mz (b : Basis (Fin 2) F E) : Eˣ →* GL (Fin 2) F :=
  Units.map (Algebra.leftMulMatrix b).toRingHom.toMonoidHom

/-- `z` is not in `F`. -/
def Out (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] (z : Eˣ) : Prop :=
  (z : E) ∉ Set.range (algebraMap F E)

@[simp] lemma sc_val (a : Fˣ) : (sc a).val = !![(a : F), 0; 0, (a : F)] := rfl
@[simp] lemma uu_val (a : Fˣ) : (uu a).val = !![(a : F), 1; 0, (a : F)] := rfl
@[simp] lemma dg_val (a b : Fˣ) : (dg a b).val = !![(a : F), 0; 0, (b : F)] := rfl
@[simp] lemma uni_val (x : F) : (uni x).val = !![1, x; 0, 1] := rfl
@[simp] lemma mz_val (b : Basis (Fin 2) F E) (z : Eˣ) :
    (mz b z).val = Algebra.leftMulMatrix b (z : E) := rfl

lemma gl_ext {x y : GL (Fin 2) F} (h : x.val = y.val) : x = y := Units.ext h

lemma uni_add (x y : F) : uni x * uni y = uni (x + y) :=
  gl_ext (by simp [add_comm])

lemma uni_zero : uni (0 : F) = 1 := gl_ext (by simp [one_fin_two])

lemma sc_one : sc (1 : Fˣ) = 1 := gl_ext (by simp [one_fin_two])

lemma uu_one : uu (1 : Fˣ) = uni 1 := gl_ext (by simp)

/-- The group `B` of the upper triangular matrices. -/
def B (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    simp [coe_units_inv, inv_def, adjugate_fin_two, hx]

/-- The group `Z` of the scalar matrices. -/
def Z (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) :=
  MonoidHom.range ({ toFun := sc, map_one' := sc_one, map_mul' := fun a b => gl_ext (by simp) } :
    Fˣ →* GL (Fin 2) F)

/-- The homomorphism `x ↦ u(x)`. -/
def uniHom (F : Type*) [Field F] : Multiplicative F →* GL (Fin 2) F where
  toFun x := uni x.toAdd
  map_one' := uni_zero
  map_mul' _ _ := (uni_add _ _).symm

/-- The group `U` of the matrices `u(x)`. -/
def U (F : Type*) [Field F] : Subgroup (GL (Fin 2) F) := (uniHom F).range

/-- The group `K` of all matrices `m_z`. -/
def K (b : Basis (Fin 2) F E) : Subgroup (GL (Fin 2) F) := (mz b).range

lemma mem_B {g : GL (Fin 2) F} : g ∈ B F ↔ g.val 1 0 = 0 := Iff.rfl

lemma mem_Z {g : GL (Fin 2) F} : g ∈ Z F ↔ ∃ a, sc a = g := Iff.rfl

lemma mem_U {g : GL (Fin 2) F} : g ∈ U F ↔ ∃ x, uni x = g := Iff.rfl

lemma mem_K {b : Basis (Fin 2) F E} {g : GL (Fin 2) F} : g ∈ K b ↔ ∃ z, mz b z = g := Iff.rfl

lemma det_B {g : GL (Fin 2) F} (h : g ∈ B F) : g.val 0 0 * g.val 1 1 ≠ 0 := by
  have := GeneralLinearGroup.det_ne_zero g
  rw [det_fin_two, mem_B.mp h, mul_zero, sub_zero] at this
  exact this

/-- The two diagonal entries of an upper triangular matrix. -/
def diagB (F : Type*) [Field F] : B F →* Fˣ × Fˣ where
  toFun g := (Units.mk0 (g.1.val 0 0) (left_ne_zero_of_mul (det_B g.2)),
    Units.mk0 (g.1.val 1 1) (right_ne_zero_of_mul (det_B g.2)))
  map_one' := by ext <;> simp
  map_mul' x y := by
    have := mem_B.mp x.2
    have := mem_B.mp y.2
    ext <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two]

/-- The representation of degree `1` on `ℂ` that belongs to a homomorphism to `ℂ ∖ {0}`. -/
def lin {H : Type*} [Group H] (χ : H →* ℂˣ) : Representation ℂ H ℂ :=
  (algebraMap ℂ (End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

@[simp] lemma lin_apply {H : Type*} [Group H] (χ : H →* ℂˣ) (h : H) (v : ℂ) :
    lin χ h v = (χ h : ℂ) * v := by simp [lin, Module.algebraMap_end_apply]

@[simp] lemma lin_char {H : Type*} [Group H] (χ : H →* ℂˣ) (h : H) :
    (lin χ).character h = (χ h : ℂ) := by
  simp [character, lin, Algebra.algebraMap_eq_smul_one]

/-- The character `(a x; 0 b) ↦ α(a) β(b)` of `B`. -/
def chB (α β : Fˣ →* ℂˣ) : B F →* ℂˣ := (MonoidHom.coprod α β).comp (diagB F)

lemma chB_apply (α β : Fˣ →* ℂˣ) (g : B F) :
    chB α β g = α (diagB F g).1 * β (diagB F g).2 := rfl

/-- The representation `I(α, β)` of the principal series. -/
def I (α β : Fˣ →* ℂˣ) : Representation ℂ (GL (Fin 2) F) (coindV (B F).subtype (lin (chB α β))) :=
  coind (B F).subtype (lin (chB α β))

/-- `α ∘ det` as a homomorphism. -/
def dt (α : Fˣ →* ℂˣ) : GL (Fin 2) F →* ℂˣ := α.comp GeneralLinearGroup.det

section Finite
variable [Finite F]

instance : Finite (GL (Fin 2) F) := inferInstance

lemma card_two : 2 ≤ Nat.card F := Finite.one_lt_card

omit [Finite F] in
lemma card_units : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F

lemma card_G : Nat.card (GL (Fin 2) F) =
    (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
  have := Matrix.card_GL_field (𝔽 := F) 2
  simpa [Fin.prod_univ_two, Nat.card_eq_fintype_card] using this

/-- `|G| = q (q - 1)² (q + 1)`, in a field. -/
lemma card_G' {k : Type*} [CommRing k] : (Nat.card (GL (Fin 2) F) : k) =
    Nat.card F * (Nat.card F - 1) ^ 2 * (Nat.card F + 1) := by
  have h := card_two (F := F)
  rw [card_G, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
    Nat.cast_sub (Nat.le_self_pow two_ne_zero _)]
  push_cast; ring

/-- For characters the two inner products agree. -/
lemma pair_eq_pr {G V W : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G V) (ρ : Representation ℂ G W) :
    pair σ.character ρ.character = pr σ.character ρ.character := by
  unfold pair pr
  simp only [conjugate, Nat.card_eq_fintype_card]

/-- The number of the characters of `F ∖ {0}`. -/
lemma card_dual {A : Type*} [CommGroup A] [Finite A] : Nat.card (A →* ℂˣ) = Nat.card A :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ

/-- The values of a character have the inverse as the conjugate. -/
lemma conj_ch {A : Type*} [Group A] [Finite A] (χ : A →* ℂˣ) (a : A) :
    conj (χ a : ℂ) = ((χ a)⁻¹ : ℂˣ) := by
  have := conjugate (lin χ) a
  simpa using this

/-- Orthogonality: the sum of the values of a character. -/
lemma sum_ch {A : Type*} [CommGroup A] [Finite A] (χ : A →* ℂˣ) :
    ∑ a : A, (χ a : ℂ) = if χ = 1 then (Nat.card A : ℂ) else 0 := by
  have h := sum_hom_units ((Units.coeHom ℂ).comp χ)
  have e : (Units.coeHom ℂ).comp χ = 1 ↔ χ = 1 := by
    constructor
    · intro h; ext a; exact congrArg (fun f : A →* ℂ => f a) h
    · rintro rfl; ext; simp
  simp only [e, Nat.card_eq_fintype_card] at h ⊢
  exact_mod_cast h

/-- Orthogonality: the inner sum of two characters. -/
lemma sum_ch_conj {A : Type*} [CommGroup A] [Finite A] (χ ψ : A →* ℂˣ) :
    ∑ a : A, (χ a : ℂ) * conj (ψ a : ℂ) = if χ = ψ then (Nat.card A : ℂ) else 0 := by
  have h := sum_ch (χ * ψ⁻¹)
  have e : χ * ψ⁻¹ = 1 ↔ χ = ψ := by
    simp only [DFunLike.ext_iff, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
      mul_inv_eq_one]
  rw [← if_congr e rfl rfl, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_ch]; simp

end Finite

section Pairs
variable {ι κ : Type*} [Finite ι] (s : ι → ι) (f : ι → κ)

/-- A map that takes each value exactly at `i` and `s i ≠ i`. -/
lemma sum_two {M : Type*} [AddCommMonoid M] (hs : ∀ i, s i ≠ i)
    (hf : ∀ i j, f i = f j ↔ j = i ∨ j = s i) (g : κ → M) :
    ∑ i, g (f i) = 2 • ∑ c ∈ Finset.univ.image f, g c := by
  rw [Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f)
    (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  have : Finset.univ.filter (fun j => f j = f i) = {i, s i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm, hf]
  rw [this, Finset.sum_pair (hs i).symm, (hf i (s i)).mpr (Or.inr rfl), two_smul]

/-- So there are half as many values. -/
lemma card_two_to_one (hs : ∀ i, s i ≠ i) (hf : ∀ i j, f i = f j ↔ j = i ∨ j = s i) :
    2 * (Set.range f).ncard = Nat.card ι := by
  have := sum_two s f hs hf (fun _ => 1)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ] at this
  have e : Set.range f = (Finset.univ.image f : Finset κ) := by simp
  rw [Nat.card_eq_fintype_card, e, Set.ncard_coe_finset]
  simpa using this.symm

end Pairs
end Arche.Lessons.FiniteLinear.Setting
