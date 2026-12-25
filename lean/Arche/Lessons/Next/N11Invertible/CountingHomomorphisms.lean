import Arche.Lessons.Next.N11Invertible.AbelianImage
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Closure

/-!
# How many homomorphisms can leave the invertible matrices over a finite field?
-/

namespace Arche.Lessons.Next.N11Invertible.CountingHomomorphisms

open Matrix
open Arche.Lessons.Next.N11Invertible.AbelianImage

/-! ### Part (a) -/

/-- A slide: ones on the diagonal and at most one other entry that is not zero. -/
def IsSlide {R : Type*} [Zero R] [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, M i i = 1) ∧
    ∀ i j k l, (i ≠ j ∧ M i j ≠ 0) ∧ (k ≠ l ∧ M k l ≠ 0) → i = k ∧ j = l

/-- The product over the integers, with the two partial products. -/
lemma product_int :
    (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 1, 1] ∧
    (!![1, 2; 0, 1] * !![1, 0; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![7, 2; 3, 1] ∧
    (!![2, 1; 1, 1] * !![7, 2; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![17, 5; 10, 3] := by
  decide

/-- Modulo `5` the four slides multiply to the given matrix. -/
lemma product_mod :
    (!![1, 1; 0, 1] * !![1, 0; 1, 1] * !![1, 2; 0, 1] * !![1, 0; 3, 1] :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) = !![2, 0; 0, 3] := by
  decide

lemma four_slides :
    IsSlide (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∧
    IsSlide (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∧
    IsSlide (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∧
    IsSlide (!![1, 0; 3, 1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  simp [IsSlide, Fin.forall_fin_two]

/-! ### Outside the exceptional case -/

variable {F : Type*} [Field F] {n : ℕ}

/-- The homomorphisms `g ↦ ψ (det g)` are all of them, each for exactly one `ψ`. -/
lemma card_through_det (hn : 1 ≤ n) (hF : n ≠ 2 ∨ 2 < ENat.card F) (A : Type*) [CommGroup A] :
    Nat.card (GL (Fin n) F →* A) = Nat.card (Fˣ →* A) := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun ψ : Fˣ →* A => ψ.comp GeneralLinearGroup.det) ⟨fun ψ χ h => ?_, fun φ => ?_⟩)).symm
  · exact (through_det hn hF (ψ.comp GeneralLinearGroup.det)).unique (fun _ => rfl)
      fun g => DFunLike.congr_fun h g
  · obtain ⟨ψ, hψ, _⟩ := through_det hn hF φ
    exact ⟨ψ, MonoidHom.ext fun g => (hψ g).symm⟩

/-- A homomorphism from a finite cyclic group is known from the image `z` of a generator, and every
`z` whose power to the order of the group is `1` is allowed. -/
lemma card_from_cyclic (C A : Type*) [Group C] [IsCyclic C] [CommGroup A] :
    Nat.card (C →* A) = Nat.card {z : A // z ^ Nat.card C = 1} := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
  refine Nat.card_congr (Equiv.ofBijective
    (fun ψ : C →* A => (⟨ψ c, by rw [← map_pow, pow_card_eq_one', map_one]⟩ :
      {z : A // z ^ Nat.card C = 1})) ⟨fun ψ χ h => ?_, fun z => ?_⟩)
  · have h : ψ c = χ c := congrArg Subtype.val h
    ext x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hc x)
    rw [map_zpow, map_zpow, h]
  · have ho : orderOf z.1 ∣ orderOf c := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hc]
      exact orderOf_dvd_of_pow_eq_one z.2
    exact ⟨monoidHomOfForallMemZpowers hc ho,
      Subtype.ext (monoidHomOfForallMemZpowers_apply_gen hc ho)⟩

lemma card_unit_group [Finite F] : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F

/-- Both signs satisfy `z ^ m = 1` if `m` is even. -/
lemma signs_even {m : ℕ} (hm : Even m) : Nat.card {z : ℤˣ // z ^ m = 1} = 2 := by
  have : ∀ z : ℤˣ, z ^ m = 1 := fun z => by
    rcases Int.units_eq_one_or z with rfl | rfl
    · exact one_pow m
    · exact hm.neg_one_pow
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_eq_fintype_card]
  rfl

/-- Only `1` satisfies `z ^ m = 1` if `m` is odd. -/
lemma signs_odd {m : ℕ} (hm : Odd m) : Nat.card {z : ℤˣ // z ^ m = 1} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨1, one_pow m⟩⟩
  have : ∀ z : ℤˣ, z ^ m = 1 → z = 1 := fun z hz => by
    rcases Int.units_eq_one_or z with rfl | rfl
    · rfl
    · rwa [hm.neg_one_pow] at hz
  rw [this _ x.2, this _ y.2]

/-! ### The exceptional case -/

/-- For two elements in `F`, `GL 2 F` permutes the three non-zero vectors in all six ways. -/
lemma perm_bijective (hF : Nat.card F = 2) : Function.Bijective (perm F) := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  have inj : Function.Injective (perm F) := by
    intro g h hgh
    have key : ∀ v : Vec F, g.1 *ᵥ v.1 = h.1 *ᵥ v.1 := fun v => by
      rw [← perm_apply, ← perm_apply, hgh]
    refine Units.ext (Matrix.ext fun i j => ?_)
    have h1 := congrFun (key e₁) i
    have h2 := congrFun (key e₂) i
    fin_cases j
    · simpa [e₁, mulVec, dotProduct, Fin.sum_univ_two] using h1
    · simpa [e₂, mulVec, dotProduct, Fin.sum_univ_two] using h2
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
  have hq : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card, hF]
  rw [Matrix.card_GL_field, Nat.card_eq_fintype_card, Fintype.card_perm,
    (exception hF).2.2.1, hq]
  decide

/-- All exchanges are conjugate and generate, so a homomorphism from the permutations to the signs
is known from one value on them. -/
lemma perm_homs {X : Type*} [Finite X] [DecidableEq X] {a b : X} (hab : a ≠ b)
    {φ χ : Equiv.Perm X →* ℤˣ} (h : φ (Equiv.swap a b) = χ (Equiv.swap a b)) : φ = χ := by
  have same : ∀ (θ : Equiv.Perm X →* ℤˣ) {x y : X}, x ≠ y →
      θ (Equiv.swap x y) = θ (Equiv.swap a b) := fun θ x y hxy =>
    isConj_iff_eq.1 (θ.map_isConj (Equiv.Perm.isConj_swap hxy hab))
  refine MonoidHom.eq_of_eqOn_dense Equiv.Perm.closure_isSwap ?_
  rintro _ ⟨x, y, hxy, rfl⟩
  rw [same φ hxy, same χ hxy, h]

/-- In the exceptional case there are two homomorphisms, the constant one and the sign. -/
lemma card_exception (hF : Nat.card F = 2) : Nat.card (GL (Fin 2) F →* ℤˣ) = 2 := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite F
  let e : GL (Fin 2) F ≃* Equiv.Perm (Vec F) := MulEquiv.ofBijective _ (perm_bijective hF)
  have hs : Equiv.Perm.sign (Equiv.swap (e₁ : Vec F) e₂) = -1 := Equiv.Perm.sign_swap e₁_ne_e₂
  rw [Nat.card_congr (e.monoidHomCongrLeftEquiv (N := ℤˣ)),
    Nat.card_eq_two_iff' (1 : Equiv.Perm (Vec F) →* ℤˣ)]
  refine ⟨Equiv.Perm.sign, fun h => ?_, fun φ hφ => ?_⟩
  · rw [h] at hs
    rw [MonoidHom.one_apply] at hs
    exact absurd hs (by decide)
  · refine perm_homs e₁_ne_e₂ ?_
    rw [hs]
    refine (Int.units_eq_one_or _).resolve_left fun h1 => hφ (perm_homs e₁_ne_e₂ ?_)
    rw [h1, MonoidHom.one_apply]

/-! ### The counts -/

/-- Outside the case `n = q = 2` the theorem on abelian images applies. -/
lemma usual [Finite F] (h : ¬ (n = 2 ∧ Nat.card F = 2)) : n ≠ 2 ∨ 2 < ENat.card F := by
  by_cases hn : n = 2
  · right
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    have h2 : 2 < Nat.card F := by
      have : Nat.card F ≠ 2 := fun e => h ⟨hn, e⟩
      omega
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast h2
  · exact .inl hn

/-- Part (b). -/
theorem count_signs [Finite F] (hn : 1 ≤ n) :
    (Odd (Nat.card F) → Nat.card (GL (Fin n) F →* ℤˣ) = 2) ∧
    (Even (Nat.card F) → ¬ (n = 2 ∧ Nat.card F = 2) → Nat.card (GL (Fin n) F →* ℤˣ) = 1) ∧
    (n = 2 → Nat.card F = 2 → Nat.card (GL (Fin n) F →* ℤˣ) = 2) := by
  have h1 : 1 < Nat.card F := Finite.one_lt_card
  refine ⟨fun hq => ?_, fun hq h => ?_, ?_⟩
  · have h : ¬ (n = 2 ∧ Nat.card F = 2) := fun h => by rw [h.2] at hq; exact absurd hq (by decide)
    rw [card_through_det hn (usual h), card_from_cyclic, card_unit_group]
    exact signs_even (Nat.Odd.sub_odd hq odd_one)
  · rw [card_through_det hn (usual h), card_from_cyclic, card_unit_group]
    exact signs_odd (Nat.Even.sub_odd h1.le hq odd_one)
  · rintro rfl hF
    exact card_exception hF

/-- Part (c). -/
theorem count_units [Finite F] (hn : 1 ≤ n) :
    Nat.card (GL (Fin n) F →* Fˣ) = Nat.card F - 1 := by
  by_cases h : n = 2 ∧ Nat.card F = 2
  · -- `Fˣ` has one element, so there is one homomorphism.
    have one : Nat.card Fˣ = 1 := by rw [card_unit_group, h.2]
    have := (Nat.card_eq_one_iff_unique.1 one).1
    rw [h.2, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ χ => MonoidHom.ext fun g => Subsingleton.elim _ _⟩, ⟨1⟩⟩
  · rw [card_through_det hn (usual h), card_from_cyclic,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun z : Fˣ => pow_card_eq_one'), card_unit_group]

/-- Certifies `x.grp.invertible.counting-homomorphisms.solution`. (a) Over the field with five
elements, `diag(2, 3)` is the product of the four slides of the text. For a field `F` with `q`
elements and `n ≥ 1`: (b) the number of homomorphisms from `GL n F` to `{1, -1}` is two for odd
`q`, one for even `q` unless `n = q = 2`, and two for `n = q = 2`; (c) the number of homomorphisms
from `GL n F` to `Fˣ` is `q - 1`. -/
theorem countingHomomorphisms :
    (∃ A B C D : Matrix (Fin 2) (Fin 2) (ZMod 5),
      A = !![1, 1; 0, 1] ∧ B = !![1, 0; 1, 1] ∧ C = !![1, 2; 0, 1] ∧ D = !![1, 0; 3, 1] ∧
      IsSlide A ∧ IsSlide B ∧ IsSlide C ∧ IsSlide D ∧ A * B * C * D = !![2, 0; 0, 3]) ∧
    ∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 1 ≤ n →
      ((Odd (Nat.card F) → Nat.card (GL (Fin n) F →* ℤˣ) = 2) ∧
        (Even (Nat.card F) → ¬ (n = 2 ∧ Nat.card F = 2) →
          Nat.card (GL (Fin n) F →* ℤˣ) = 1) ∧
        (n = 2 → Nat.card F = 2 → Nat.card (GL (Fin n) F →* ℤˣ) = 2)) ∧
      Nat.card (GL (Fin n) F →* Fˣ) = Nat.card F - 1 :=
  ⟨⟨_, _, _, _, rfl, rfl, rfl, rfl, four_slides.1, four_slides.2.1, four_slides.2.2.1,
    four_slides.2.2.2, product_mod⟩, fun _ _ _ _ hn => ⟨count_signs hn, count_units hn⟩⟩

end Arche.Lessons.Next.N11Invertible.CountingHomomorphisms
