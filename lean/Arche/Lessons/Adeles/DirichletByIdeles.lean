import Mathlib.Tactic
import Arche.Lessons.Adeles.Finiteness

/-! Dirichlet's unit theorem from the theorem on `S`-units
(`nt.units.dirichlet.proof-by-ideles`). -/

open IsDedekindDomain NumberField
open Arche.Lessons.Adeles.Shared
namespace Arche.Lessons.Adeles.DirichletByIdeles

variable {K : Type*} [Field K] [NumberField K]

/-- Step 1. `|N(u)|` is the number of residues modulo `u𝒪`, and this is `1` exactly if
`u𝒪 = 𝒪`. -/
theorem unit_iff (u : 𝓞 K) : IsUnit u ↔ Algebra.norm ℤ u = 1 ∨ Algebra.norm ℤ u = -1 := by
  have h : (Algebra.norm ℤ u).natAbs = Nat.card (𝓞 K ⧸ Ideal.span {u}) := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have e : (Algebra.norm ℤ u = 1 ∨ Algebra.norm ℤ u = -1) ↔ (Algebra.norm ℤ u).natAbs = 1 := by omega
  rw [e, h, ← Ideal.span_singleton_eq_top]
  constructor
  · intro e
    rw [e, Nat.card_eq_one_iff_unique]
    exact ⟨Ideal.Quotient.subsingleton_iff.2 rfl, inferInstance⟩
  · intro e
    exact Ideal.Quotient.subsingleton_iff.1 (Nat.card_eq_one_iff_unique.1 e).1

/-- A unit of the ring of integers as an element of `Kˣ`. -/
abbrev incl : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom

lemma norm_le_one_iff (v : FinPlace K) (x : K) :
    ‖(x : v.adicCompletion K)‖ ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, v.valuedAdicCompletion_eq_valuation']

/-- Step 2, the identification: when `S` consists of the infinite places, the `S`-units are the
units of the ring of integers. -/
theorem sunits_eq (x : Kˣ) :
    (∀ v ∉ (∅ : Finset (FinPlace K)), ‖((x : K) : v.adicCompletion K)‖ = 1) ↔
      ∃ u : (𝓞 K)ˣ, incl u = x := by
  have inv (v : FinPlace K) : ‖(((x⁻¹ : Kˣ) : K) : v.adicCompletion K)‖ =
      ‖((x : K) : v.adicCompletion K)‖⁻¹ := by
    rw [← norm_inv, Units.val_inv_eq_inv_val]
    exact congrArg norm (map_inv₀ (FinitePlace.embedding v) _)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K) fun v =>
      (norm_le_one_iff v _).1 (h v (Finset.notMem_empty v)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K) fun v =>
      (norm_le_one_iff v _).1 (by rw [inv, h v (Finset.notMem_empty v), inv_one])
    have ab : a * b = 1 := by
      apply RingOfIntegers.coe_injective
      rw [map_mul, ha, hb, map_one, x.mul_inv]
    exact ⟨⟨a, b, ab, by rw [mul_comm, ab]⟩, Units.ext ha⟩
  · rintro ⟨u, rfl⟩ v _
    have l1 : ‖((incl u : K) : v.adicCompletion K)‖ ≤ 1 := FinitePlace.norm_le_one K v (u : 𝓞 K)
    have l2 : ‖(((incl u)⁻¹ : Kˣ) : v.adicCompletion K)‖ ≤ 1 := by
      rw [← map_inv]; exact FinitePlace.norm_le_one K v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
    have pos : 0 < ‖((incl u : K) : v.adicCompletion K)‖ :=
      norm_pos_iff.2 ((map_ne_zero (FinitePlace.embedding v)).2 (incl u).ne_zero)
    rw [inv, inv_le_one₀ pos] at l2
    exact le_antisymm l1 l2

/-- nt.units.dirichlet.proof-by-ideles. The numbers `r₁` and `r₂` count the real homomorphisms and
the pairs of the other homomorphisms to `ℂ`. -/
theorem dirichlet (r₁ r₂ : ℕ)
    (h₁ : Nat.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} = r₁)
    (h₂ : Nat.card {φ : K →+* ℂ // ¬ ComplexEmbedding.IsReal φ} = 2 * r₂) :
    (∀ u : 𝓞 K, IsUnit u ↔ Algebra.norm ℤ u = 1 ∨ Algebra.norm ℤ u = -1) ∧
    (Finite (CommGroup.torsion Kˣ) ∧ IsCyclic (CommGroup.torsion Kˣ)) ∧
    ∃ b : Fin (r₁ + r₂ - 1) → (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃! zk : Kˣ × (Fin (r₁ + r₂ - 1) → ℤ),
      zk.1 ∈ CommGroup.torsion Kˣ ∧ incl u = zk.1 * ∏ i, incl (b i) ^ zk.2 i := by
  classical
  obtain ⟨-, tor, fin⟩ := Finiteness.finiteness K
  refine ⟨unit_iff, tor, ?_⟩
  have count : Fintype.card (InfinitePlace K) + (∅ : Finset (FinPlace K)).card - 1 =
      r₁ + r₂ - 1 := by
    rw [Nat.card_eq_fintype_card, InfinitePlace.card_real_embeddings] at h₁
    rw [Nat.card_eq_fintype_card, InfinitePlace.card_complex_embeddings] at h₂
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, Finset.card_empty]
    omega
  have s := fin ∅
  rw [count] at s
  obtain ⟨b, hb, h⟩ := s
  choose c hc using fun i => (sunits_eq (b i)).1 (hb i)
  refine ⟨c, fun u => ?_⟩
  simp_rw [hc]
  exact h (incl u) ((sunits_eq _).2 ⟨u, rfl⟩)

end Arche.Lessons.Adeles.DirichletByIdeles
