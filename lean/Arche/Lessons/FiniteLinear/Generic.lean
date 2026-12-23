import Arche.Lessons.FiniteLinear.Table
import Mathlib.FieldTheory.Finite.Extension

/-!
# Every large representation once

`x.grp.finite-linear.generic.solution`. A character `ψ` of the additive group `F` is a
homomorphism `Multiplicative F →* ℂˣ`. The multiplicity of an irreducible `ρ` in a representation
`σ` is the dimension of the space of the homomorphisms from `ρ` to `σ`.
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Generic
open Matrix Module Representation
open Arche.Lessons.Induction.Support hiding splitChars splitSimple splitTrace
open Arche.Lessons.FiniteLinear.Setting Arche.Lessons.FiniteLinear.Classes
open Arche.Lessons.FiniteLinear.Steinberg Arche.Lessons.FiniteLinear.Table
open scoped Classical MatrixGroups
attribute [local instance 2000] Fintype.ofFinite

variable {F : Type*} [Field F]

lemma uniHom_injective : Function.Injective (uniHom F) := fun x y h => by
  have h := congrArg (fun g : GL (Fin 2) F => g.val 0 1) h
  exact h

/-- The group `U` is a copy of the additive group `F`. -/
def eU (F : Type*) [Field F] : Multiplicative F ≃* U F := MonoidHom.ofInjective uniHom_injective

/-- `ψ` as a character of `U`. -/
def psU (ψ : Multiplicative F →* ℂˣ) : U F →* ℂˣ := ψ.comp (eU F).symm.toMonoidHom

/-- `ψ(u(x)) = ψ(x)`. -/
lemma psU_apply (ψ : Multiplicative F →* ℂˣ) (x : F) :
    psU ψ ⟨uni x, x, rfl⟩ = ψ (.ofAdd x) :=
  congrArg ψ ((eU F).symm_apply_eq.mpr rfl)

/-- The representation `Ind_U^G ψ`. -/
def Gen (ψ : Multiplicative F →* ℂˣ) :
    Representation ℂ (GL (Fin 2) F) (coindV (U F).subtype (lin (psU ψ))) :=
  coind (U F).subtype (lin (psU ψ))

/-- For `x ≠ 0` the matrix `u(x)` is conjugate to `u₁`, by a diagonal matrix. -/
lemma uni_conj {x : F} (hx : x ≠ 0) : IsConj (uu 1) (uni x) := by
  refine isConj_iff.mpr ⟨dg (Units.mk0 x hx) 1, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact gl_ext (by simp)

variable [Finite F] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The multiplicity of `ρ` in `Ind_U^G ψ`. -/
def mult (ψ : Multiplicative F →* ℂˣ) (ρ : Representation ℂ (GL (Fin 2) F) V) : ℕ :=
  finrank ℂ (ρ.IntertwiningMap (Gen ψ))

/-- Step 1: the multiplicity of `χ` is `(χ(1) - χ(u₁)) / q`. -/
lemma mult_eq {ψ : Multiplicative F →* ℂˣ} (hψ : ψ ≠ 1)
    (ρ : Representation ℂ (GL (Fin 2) F) V) :
    (mult ψ ρ : ℂ) = (Nat.card F : ℂ)⁻¹ * (ρ.character 1 - ρ.character (uu 1)) := by
  have r := reciprocity (U F).subtype (lin (psU ψ)).character ρ.character
    fun g x => char_conj _ x g
  rw [mult, ← pr_char, Gen, coind_character, r]
  unfold pr
  have c : Nat.card (U F) = Nat.card F := (Nat.card_congr (eU F).toEquiv).symm
  have s : ∑ g : U F, (lin (psU ψ)).character g * ρ.character ((U F).subtype g⁻¹) =
      ∑ x : F, (ψ (.ofAdd x) : ℂ) * ρ.character (uni (-x)) := by
    rw [← ((Multiplicative.ofAdd (α := F)).trans (eU F).toEquiv).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : (lin (psU ψ)).character (eU F (.ofAdd x)) = ψ (.ofAdd x) := by
      rw [lin_char]; exact congrArg _ (psU_apply ψ x)
    have e2 : (U F).subtype (eU F (.ofAdd x))⁻¹ = uni (-x) := by
      rw [← map_inv]; rfl
    exact congrArg₂ _ e1 (congrArg _ e2)
  have v (x : F) (hx : x ≠ 0) : ρ.character (uni (-x)) = ρ.character (uu 1) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (uni_conj (neg_ne_zero.mpr hx))
    rw [← hg, char_conj]
  have z : ∑ x : F, (ψ (.ofAdd x) : ℂ) = 0 := (sum_ch ψ).trans (ite_eq_right hψ)
  have z' : ∑ x ∈ Finset.univ.erase (0 : F), (ψ (.ofAdd x) : ℂ) = -1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)] at z
    simp only [ofAdd_zero, map_one, Units.val_one] at z
    linear_combination z
  rw [s, c, ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), Finset.sum_congr rfl
    fun x hx => by rw [v x (Finset.ne_of_mem_erase hx)], ← Finset.sum_mul, z', neg_zero, uni_zero]
  simp only [ofAdd_zero, map_one, Units.val_one]
  ring

/-- There is a field with `q²` elements that contains `F`. -/
lemma exists_field (F : Type*) [Field F] [Finite F] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E), Nonempty (Basis (Fin 2) F E) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact ⟨FiniteField.Extension F p 2, inferInstance, inferInstance,
    ⟨finBasisOfFinrankEq F _ (FiniteField.finrank_extension F p 2)⟩⟩

section Rows
variable {E : Type*} [Field E] [Algebra F E] (b : Basis (Fin 2) F E)

/-- Step 2: the multiplicity is `0` for `α ∘ det` and `1` for the other rows of the table. -/
lemma mult_row {ψ : Multiplicative F →* ℂˣ} (hψ : ψ ≠ 1)
    (ρ : Representation ℂ (GL (Fin 2) F) V) {i : Fin 4} (h : ρ.character ∈ Row b i) :
    mult ψ ρ = if i = 0 then 0 else 1 := by
  have m := mult_eq hψ ρ
  have q0 : (Nat.card F : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have q1 : ((Nat.card F - 1 : ℕ) : ℂ) = Nat.card F - 1 := by
    rw [Nat.cast_sub Nat.card_pos, Nat.cast_one]
  rw [row_deg b h, row_uu b h] at m
  have : (mult ψ ρ : ℂ) = ((if i = 0 then 0 else 1 : ℕ) : ℂ) := by
    rw [m]
    fin_cases i <;> simp [deg, q0, q1, -Nat.card_eq_fintype_card]
  exact_mod_cast this

lemma dim_row {ρ : Representation ℂ (GL (Fin 2) F) V} {i : Fin 4} (h : ρ.character ∈ Row b i) :
    finrank ℂ V = deg F i := by
  have := row_deg b h
  rw [char_one] at this
  exact_mod_cast this

end Rows

/-- `x.grp.finite-linear.generic.solution`, part (a) for `q ≥ 3`, with the formula for the
multiplicity, and part (b) for `q = 2`. -/
theorem generic {ψ : Multiplicative F →* ℂˣ} (hψ : ψ ≠ 1) :
    -- the answer to (a): the multiplicity as a value of the character
    (∀ (n : ℕ) (ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)),
      Representation.IsIrreducible ρ →
      (mult ψ ρ : ℂ) = (ρ.character 1 - ρ.character (uu 1)) / Nat.card F) ∧
    -- (a)
    (3 ≤ Nat.card F → ∀ (n : ℕ) (ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)),
      Representation.IsIrreducible ρ → (1 < n → mult ψ ρ = 1) ∧ (n = 1 → mult ψ ρ = 0)) ∧
    -- (b)
    (Nat.card F = 2 →
      -- there is one cuspidal representation, and it has the degree `1`
      (∃ π : Representation ℂ (GL (Fin 2) F) (Fin 1 → ℂ),
        Representation.IsIrreducible π ∧ IsCuspidal π ∧
        (∀ (n : ℕ) (ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)),
          Representation.IsIrreducible ρ → IsCuspidal ρ → Nonempty (π.Equiv ρ)) ∧
        -- it occurs once, the Steinberg representation once, the trivial one not at all
        mult ψ π = 1 ∧ mult ψ (StT (F := F) 1) = 1 ∧
        mult ψ (lin (1 : GL (Fin 2) F →* ℂˣ)) = 0 ∧
        -- and these are all irreducible representations
        ∀ (n : ℕ) (ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)),
          Representation.IsIrreducible ρ → Nonempty (π.Equiv ρ) ∨
            Nonempty ((StT (F := F) 1).Equiv ρ) ∨
            Nonempty ((lin (1 : GL (Fin 2) F →* ℂˣ)).Equiv ρ))) := by
  obtain ⟨E, _, _, ⟨b⟩⟩ := exists_field F
  have := fin_E b
  refine ⟨fun n ρ _ => by rw [mult_eq hψ, div_eq_inv_mul], fun q n ρ hρ => ?_, fun q => ?_⟩
  · obtain ⟨i, hi⟩ := row_of_irr b ρ
    have d := dim_row b hi
    rw [finrank_fin_fun] at d
    rw [mult_row b hψ ρ hi]
    fin_cases i <;> simp [deg, -Nat.card_eq_fintype_card] at d ⊢ <;> omega
  · obtain ⟨_, _, _, c3⟩ := row_card b
    have c3 : (Row b 3).ncard = 1 := by rw [c3, q]
    obtain ⟨χ, hχ⟩ := Set.ncard_eq_one.mp c3
    have mχ : χ ∈ Row b 3 := by rw [hχ]; rfl
    obtain ⟨n, π, hπ, e⟩ := row_irr b mχ
    have mπ : π.character ∈ Row b 3 := by rw [e]; exact mχ
    have d := dim_row b mπ
    rw [finrank_fin_fun] at d
    obtain rfl : n = 1 := by rw [d]; simp [deg, q, -Nat.card_eq_fintype_card]
    have triv (α : Fˣ →* ℂˣ) : α = 1 := by
      have : Subsingleton Fˣ := (Nat.card_eq_one_iff_unique.mp (by rw [card_units, q])).1
      ext a; rw [Subsingleton.elim a 1, map_one, map_one]
    have dt1 : dt (1 : Fˣ →* ℂˣ) = 1 := by ext; rfl
    have m0 : (lin (1 : GL (Fin 2) F →* ℂˣ)).character ∈ Row b 0 := ⟨1, by simp only [dt1]⟩
    have i0 := lin_irr (1 : GL (Fin 2) F →* ℂˣ)
    have i1 := StT_irr b (1 : Fˣ →* ℂˣ)
    have to3 {n : ℕ} {ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)}
        (h : ρ.character ∈ Row b 3) : Nonempty (π.Equiv ρ) := by
      rw [hχ, Set.mem_singleton_iff, ← e] at h
      exact iso_of_char π ρ h
    refine ⟨π, hπ, cuspidal_of_row b π mπ, fun n ρ hρ cu => ?_, ?_, ?_, ?_, fun n ρ hρ => ?_⟩
    · obtain ⟨i, hi⟩ := row_of_irr b ρ
      by_cases h3 : i = 3
      · exact to3 (h3 ▸ hi)
      · exact absurd cu ((occurs_iff b ρ).mp (occurs_of_row b ρ h3 hi))
    · rw [mult_row b hψ π mπ]; rfl
    · rw [mult_row b hψ _ (i := 1) ⟨1, rfl⟩]; rfl
    · rw [mult_row b hψ _ m0]; rfl
    · obtain ⟨i, hi⟩ := row_of_irr b ρ
      fin_cases i
      · obtain ⟨α, h⟩ := hi
        have h : (lin (dt α)).character = ρ.character := h
        rw [triv α, dt1] at h
        exact Or.inr (Or.inr (iso_of_char (lin (1 : GL (Fin 2) F →* ℂˣ)) ρ h.symm))
      · obtain ⟨α, h⟩ := hi
        have h : (StT α).character = ρ.character := h
        rw [triv α] at h
        exact Or.inr (Or.inl (iso_of_char (StT (F := F) 1) ρ h.symm))
      · obtain ⟨p, _⟩ := hi
        exact absurd ((triv p.1.1).trans (triv p.1.2).symm) p.2
      · exact Or.inl (to3 hi)

end Arche.Lessons.FiniteLinear.Generic
