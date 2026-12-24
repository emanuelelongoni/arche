import Mathlib
import Arche.Lessons.Characters.Frobenius
noncomputable section
namespace Arche.Lessons.Characters.Mackey
open Representation
open scoped Classical ComplexConjugate
open InducedFormula (extChar same formula)
open Shared (conjugate)
open Frobenius (pair byFormula)
variable {G W : Type*} [Group G] [Fintype G] (H : Subgroup G)
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ H W)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ G V)

open scoped ComplexOrder

lemma dimension {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ G U) :
    pair σ.character τ.character = (Module.finrank ℂ (σ.IntertwiningMap τ) : ℂ) := by
  unfold pair
  simp_rw [conjugate]
  rw [← Nat.card_eq_fintype_card, ← card_inv_mul_sum_char_mul_char_eq_finrank σ τ]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  simp [mul_comm]

open scoped MonoidAlgebra
open Module
lemma norm_one : IsIrreducible σ ↔ pair σ.character σ.character = 1 := by
  constructor
  · intro h
    unfold pair
    simp_rw [conjugate]
    rw [← Nat.card_eq_fintype_card, char_orthonormal]
    simp
    exact ⟨Representation.Equiv.refl σ⟩
  intro h
  rw [dimension, (IntertwiningMap.equivLinearMapAsModule σ σ).finrank_eq] at h
  let M := σ.asModule
  have hd : finrank ℂ (M →ₗ[ℂ[G]] M) = 1 := by exact_mod_cast h
  have hn : Nontrivial (M →ₗ[ℂ[G]] M) := (finrank_pos_iff (R := ℂ)).mp (hd.symm ▸ Nat.zero_lt_one)
  have hm : Nontrivial M := by
    by_contra! hsub
    exact not_nontrivial _ hn
  rw [irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  change IsSimpleOrder (Submodule ℂ[G] M)
  constructor
  intro p
  by_cases hp : p = ⊥
  · exact Or.inl hp
  right
  obtain ⟨q,hq⟩ := exists_isCompl p
  have hs := (finrank_eq_one_iff_of_ne_zero (K := ℂ) (LinearMap.id : M →ₗ[ℂ[G]] M)
    (by exact one_ne_zero)).mp hd
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show p.projection q hq ∈ Submodule.span ℂ {(LinearMap.id : M →ₗ[ℂ[G]] M)} by rw [hs]; trivial)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have he : a • x = x := by
    simpa [Submodule.projection_apply_of_mem_left hq hx] using LinearMap.congr_fun ha x
  have ha1 : a = 1 := (smul_left_injective ℂ hne) (he.trans (one_smul ℂ x).symm)
  subst a
  apply eq_top_iff.mpr
  intro y _
  have hy : y = p.projection q hq y := by simpa using LinearMap.congr_fun ha y
  rw [hy]
  exact (p.projectionOnto q hq y).property

def intersection (g : G) : Subgroup H :=
  H.comap ((MulAut.conj g).toMonoidHom.comp H.subtype)

def twist (g : G) : intersection H g →* H :=
  (((MulAut.conj g).toMonoidHom.comp H.subtype).comp (intersection H g).subtype).codRestrict H
    (fun y => y.property)

def term (g : G) := ∑ y : H, extChar H ρ (g*y.val*g⁻¹) * conj (ρ.character y)

lemma positive (g : G) : ∃ n : ℕ, term H ρ g = (n : ℂ) := by
  let K := intersection H g
  let A : Representation ℂ K W := ρ.comp (twist H g)
  let B : Representation ℂ K W := ρ.comp K.subtype
  refine ⟨Fintype.card K * finrank ℂ (A.IntertwiningMap B), ?_⟩
  rw [Nat.cast_mul, ← dimension]
  unfold pair term
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul,
    ← Fintype.sum_subtype_add_sum_subtype (fun y : H => y ∈ K)]
  have out : ∀ y : {y : H // y ∉ K}, g*y.val.val*g⁻¹ ∉ H := fun y => y.property
  simp only [extChar, out, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro y _
  rw [dite_eq_left (show g*y.val.val*g⁻¹ ∈ H from y.property)]
  rfl

lemma normSum : pair (coind H.subtype ρ).character (coind H.subtype ρ).character =
    (Fintype.card H : ℂ)⁻¹ * ((Fintype.card H : ℂ)⁻¹ * ∑ g, term H ρ g) := by
  rw [byFormula]
  unfold pair term
  simp_rw [formula, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma inside [IsIrreducible ρ] (h : H) : term H ρ h.val = Fintype.card H := by
  have hh := (norm_one ρ).mp inferInstance
  unfold pair at hh
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one] at hh
  unfold term
  simp_rw [same]
  simpa [extChar] using hh

/-- grp.chars.mackey.proof, arbitrary subgroups. -/
theorem criterion [IsIrreducible ρ] :
    IsIrreducible (coind H.subtype ρ) ↔ ∀ g : G, g ∉ H → term H ρ g = 0 := by
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [norm_one, normSum, inv_mul_eq_iff_eq_mul₀ hn, inv_mul_eq_iff_eq_mul₀ hn, mul_one,
    ← Fintype.sum_subtype_add_sum_subtype (fun g => g ∈ H)]
  have hi : ∑ h : H, term H ρ h.val = (Fintype.card H : ℂ) * Fintype.card H := by
    simp_rw [inside]; simp [nsmul_eq_mul]
  rw [hi, add_eq_left]
  choose n hn' using positive H ρ
  simp_rw [hn']
  rw [← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Subtype.forall]
/-- grp.chars.mackey.proof, normal subgroup specialization. -/
theorem normal [H.Normal] [IsIrreducible ρ] :
    IsIrreducible (coind H.subtype ρ) ↔
      ∀ g : G, g ∉ H → (fun y : H => ρ.character (MulAut.conjNormal g y)) ≠ ρ.character := by
  rw [criterion]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  let e : MulAut H := MulAut.conjNormal g
  let A : Representation ℂ H W := ρ.comp e.toMonoidHom
  have ha : A.character = fun y => ρ.character (e y) := rfl
  have hi : IsIrreducible A := by
    rw [norm_one, ha]
    have h := (norm_one ρ).mp inferInstance
    unfold pair at *
    rw [← h]
    congr 1
    exact Equiv.sum_comp e.toEquiv (fun y => ρ.character y * conj (ρ.character y))
  have ht : pair A.character ρ.character = (Fintype.card H : ℂ)⁻¹ * term H ρ g := by
    unfold pair term
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rw [extChar, dite_eq_left (show g*y.val*g⁻¹ ∈ H from (e y).property)]
    rfl
  have hz : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ ↔ A.character ≠ ρ.character
  constructor
  · intro h he
    rw [he, (norm_one ρ).mp inferInstance, h, mul_zero] at ht
    exact one_ne_zero ht
  intro h
  have hn : ¬ Nonempty (ρ.Equiv A) := fun ⟨f⟩ => h (Representation.char_iso f).symm
  have ho : pair A.character ρ.character = 0 := by
    unfold pair
    simp_rw [conjugate]
    rw [← Nat.card_eq_fintype_card, char_orthonormal]
    simp [hn]
  rw [ht, mul_eq_zero] at ho
  exact ho.resolve_left (inv_ne_zero hz)
