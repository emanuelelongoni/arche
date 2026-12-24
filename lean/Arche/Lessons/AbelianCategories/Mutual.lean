import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Arche.Lessons.AbelianCategories.JordanHoelder

/-! Two objects, each of which embeds into the other. -/

namespace Arche.Lessons.AbelianCategories.Mutual

open CategoryTheory CategoryTheory.Limits JordanHoelder

universe v u

/-- Every finite increasing chain of subobjects from `0` to `X` is refined by a finite chain with
simple quotients: its terms occur among those of a composition series. -/
def ChainsRefine {C : Type u} [Category.{v} C] [Abelian C] (X : C) : Prop :=
  ∀ (n : ℕ) (Y : Fin (n + 1) → Subobject X), Monotone Y → Y 0 = ⊥ → Y (Fin.last n) = ⊤ →
    ∃ (m : ℕ) (s : CompositionSeries X m), ∀ i, ∃ j, s.obj j = Y i

section a

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The condition for the chain with the two terms `0` and `X`. -/
lemma ChainsRefine.finiteLength {X : C} (h : ChainsRefine X) : FiniteLength X := by
  obtain ⟨m, s, -⟩ := h 1 ![⊥, ⊤] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all) rfl rfl
  exact ⟨m, ⟨s⟩⟩

lemma isIso_of_length {A B : C} (i : A ⟶ B) [Mono i] (hB : FiniteLength B)
    (h : length (cokernel i) = 0) : IsIso i := by
  have hz := isZero_of_length (length_mono i hB).2.1 h
  have : Epi i := Preadditive.epi_of_isZero_cokernel _ hz
  exact isIso_of_mono_of_epi i

/-- Part (a): both cokernels have the length `0`. -/
lemma part_a {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) [Mono f] [Mono g] (hX : ChainsRefine X) :
    IsIso f ∧ IsIso g := by
  have hX := hX.finiteLength
  obtain ⟨hY, -, h1⟩ := length_mono g hX
  obtain ⟨-, -, h2⟩ := length_mono f hY
  exact ⟨isIso_of_length f hY (by omega), isIso_of_length g hX (by omega)⟩

end a

/-! ### Part (b) -/

/-- The direct sum of the groups `Mₙ = ℤ/4`. -/
abbrev X := ℕ →₀ ZMod 4

/-- `ℤ/2 ⊕ X`. -/
abbrev Y := ZMod 2 × X

/-- The homomorphism `ℤ/2 → ℤ/4` that sends `1` to `2`. -/
def twice : ZMod 2 →+ ZMod 4 := ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩

lemma twice_one : twice 1 = 2 := by decide

lemma twice_injective : Function.Injective twice := by decide

/-- The inclusion `X → Y`. -/
noncomputable def incl : X →+ Y := AddMonoidHom.inr (ZMod 2) X

/-- `Y → X` sends `1 ∈ ℤ/2` to `2 ∈ M₀` and `Mₙ` identically to `Mₙ₊₁`. -/
noncomputable def shift : Y →+ X :=
  ((Finsupp.singleAddHom 0).comp twice).coprod (Finsupp.mapDomain.addMonoidHom Nat.succ)

lemma shift_zero (y : Y) : shift y 0 = twice y.1 := by
  have : Finsupp.mapDomain Nat.succ y.2 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp [shift, this]

lemma shift_succ (y : Y) (n : ℕ) : shift y (n + 1) = y.2 n := by
  have : Finsupp.mapDomain Nat.succ y.2 (n + 1) = y.2 n :=
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective _ _
  simp [shift, this]

lemma shift_injective : Function.Injective shift := by
  intro y z h
  refine Prod.ext (twice_injective ?_) (Finsupp.ext fun n => ?_)
  · rw [← shift_zero, ← shift_zero, h]
  · rw [← shift_succ, ← shift_succ, h]

/-- In `X` each `x` with `2x = 0` is `2x'`, because this holds in `ℤ/4`. -/
lemma halves (x : X) (h : 2 • x = 0) : ∃ x' : X, x = 2 • x' := by
  have h4 : ∀ z : ZMod 4, 2 • z = 0 → z = 2 • (if z = 2 then (1 : ZMod 4) else 0) := by decide
  refine ⟨x.mapRange (fun z => if z = 2 then 1 else 0) (by decide), Finsupp.ext fun n => ?_⟩
  simpa using h4 (x n) (by simpa using DFunLike.congr_fun h n)

/-- In `Y` the element `(1, 0)` is killed by `2` and is not in `2Y`. -/
lemma no_half : 2 • ((1, 0) : Y) = 0 ∧ ¬ ∃ y : Y, ((1, 0) : Y) = 2 • y := by
  refine ⟨Prod.ext (by decide) (by simp), fun ⟨y, hy⟩ => ?_⟩
  have h2 : ∀ a : ZMod 2, 1 ≠ 2 • a := by decide
  exact h2 y.1 (congrArg Prod.fst hy)

lemma not_iso : IsEmpty (X ≃+ Y) := by
  refine ⟨fun e => no_half.2 ?_⟩
  obtain ⟨x, hx⟩ := halves (e.symm (1, 0)) (by rw [← map_nsmul, no_half.1, map_zero])
  exact ⟨e x, by rw [← map_nsmul, ← hx, e.apply_symm_apply]⟩

/-- x.cat.abelian.mutual.solution. Part (a) for every abelian category, and in (b) abelian groups
`X = ⨁ₙ ℤ/4` and `Y = ℤ/2 ⊕ X` with monomorphisms both ways that are not isomorphic. -/
theorem mutual_embeddings :
    (∀ (C : Type u) [Category.{v} C] [Abelian C] (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      Mono f → Mono g → ChainsRefine X → IsIso f ∧ IsIso g) ∧
    (∃ (f : AddCommGrpCat.of X ⟶ AddCommGrpCat.of Y) (g : AddCommGrpCat.of Y ⟶ AddCommGrpCat.of X),
      Mono f ∧ Mono g ∧ IsEmpty (AddCommGrpCat.of X ≅ AddCommGrpCat.of Y)) := by
  refine ⟨fun C _ _ X Y f g _ _ hX => part_a f g hX,
    AddCommGrpCat.ofHom incl, AddCommGrpCat.ofHom shift, ?_, ?_, ⟨fun e => ?_⟩⟩
  · exact (AddCommGrpCat.mono_iff_injective _).2 fun a b h => congrArg Prod.snd h
  · exact (AddCommGrpCat.mono_iff_injective _).2 shift_injective
  · exact not_iso.elim e.addCommGroupIsoToAddEquiv

end Arche.Lessons.AbelianCategories.Mutual
