import Arche.Lessons.DedekindZeta.QuadraticCharacter
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! The zeta function of a quadratic field: `nt.dedekind-zeta.quadratic.proof`. Steps 1 and 2 are
in `QuadraticCharacter.lean`; here are steps 3 and 4 and the theorem. -/

namespace Arche.Lessons.DedekindZeta.Quadratic
open NumberField Module Complex Filter Units
open Arche.Lessons.AnalyticPrimes Arche.Lessons.DedekindZeta.SharedCharacters
open Arche.Lessons.DedekindZeta.SharedPrimes Arche.Lessons.DedekindZeta.SharedQuadratic
open Arche.Lessons.DedekindZeta.QuadraticCharacter
open scoped Topology LSeries.notation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2)

include h2 in
/-- Steps 1 and 2: the character exists and has the properties of part (a). -/
lemma exists_char : ∃ χ : DirichletCharacter ℂ (discr K).natAbs,
    (∀ n : ℕ, 0 < n → χ n = chi K n) ∧ Primitive χ ∧ χ ≠ 1 ∧
    χ (-1) = if 0 < discr K then 1 else -1 := by
  let M := CyclotomicField (discr K).natAbs ℚ
  have : NeZero ((discr K).natAbs : ℚ) := ⟨by exact_mod_cast NeZero.ne _⟩
  have : IsCyclotomicExtension {(discr K).natAbs} ℚ M := CyclotomicField.isCyclotomicExtension _ _
  have : NumberField M := IsCyclotomicExtension.numberField {(discr K).natAbs} ℚ M
  obtain ⟨f⟩ := embed h2 M
  let _ : Algebra K M := f.toRingHom.toAlgebra
  exact ⟨char h2 M, fun n hn => char_eq h2 M hn, char_primitive h2 M, char_ne_one h2 M,
    char_neg_one h2 M⟩

section Zeta
variable {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : ∀ n : ℕ, 0 < n → χ n = chi K n)
include h2 hχ

/-- Step 3. Compare the factors of the Euler products at every prime number. -/
theorem zeta_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * LSeries ↗χ s := by
  refine (hasProd_primes K hs).unique ?_
  refine ((riemannZeta_eulerProduct_hasProd hs).mul (Characters.product χ hs).2.1).congr_fun ?_
  intro p
  rw [localFactor_eq h2 p.2, hχ p p.2.pos, chi_prime K p.2]

/-- Step 4, the limit of `(s - 1) ζ_K(s)`. -/
theorem value_at_one [NeZero m] (h1 : χ ≠ 1) :
    χ.LFunction 1 = (dedekindZeta_residue K : ℂ) := by
  have right : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s * χ.LFunction s) (𝓝[>] 1)
      (𝓝 (1 * χ.LFunction 1)) := by
    have c : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : s ≠ 1 := ne_of_gt hs
        exact fun h => this (ofReal_eq_one.mp h)
    exact (riemannZeta_residue_one.comp c).mul
      (((DirichletCharacter.differentiable_LFunction h1).continuous.tendsto 1).comp
        (c.mono_right nhdsWithin_le_nhds))
  refine (one_mul _).symm.trans (tendsto_nhds_unique right ?_)
  refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq h2 hχ hs', χ.LFunction_eq_LSeries hs', mul_assoc]
end Zeta

section Invariants
include h2

lemma places_pos (hD : 0 < discr K) :
    InfinitePlace.nrRealPlaces K = 2 ∧ InfinitePlace.nrComplexPlaces K = 0 := by
  have a := InfinitePlace.card_add_two_mul_card_eq_rank K
  have b := sign_discr K
  rw [Int.sign_eq_one_of_pos hD] at b
  rw [h2] at a
  have : InfinitePlace.nrComplexPlaces K = 0 ∨ InfinitePlace.nrComplexPlaces K = 1 := by omega
  rcases this with h | h
  · exact ⟨by omega, h⟩
  · rw [h] at b; norm_num at b

lemma places_neg (hD : discr K < 0) :
    InfinitePlace.nrRealPlaces K = 0 ∧ InfinitePlace.nrComplexPlaces K = 1 := by
  have a := InfinitePlace.card_add_two_mul_card_eq_rank K
  have b := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hD] at b
  rw [h2] at a
  have : InfinitePlace.nrComplexPlaces K = 0 ∨ InfinitePlace.nrComplexPlaces K = 1 := by omega
  rcases this with h | h
  · rw [h] at b; norm_num at b
  · exact ⟨by omega, h⟩

/-- For `D < 0` there is one infinite place, and the regulator is `1`. -/
lemma regulator_neg (hD : discr K < 0) : regulator K = 1 := by
  classical
  obtain ⟨a, b⟩ := places_neg h2 hD
  have c := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  rw [a, b] at c
  have r : rank K = 0 := by rw [rank, c]
  have : IsEmpty (Fin (rank K)) := by rw [r]; infer_instance
  let w : InfinitePlace K := Classical.arbitrary _
  have e : {v // v ≠ w} ≃ Fin (rank K) := Fintype.equivOfCardEq (by simp [c, r])
  have : IsEmpty {v // v ≠ w} := e.isEmpty
  rw [regulator_eq_det K w e, Matrix.det_isEmpty, abs_one]

/-- For `D > 0` the regulator is `ln ε` for the fundamental unit `ε > 1`. -/
lemma regulator_pos (hD : 0 < discr K) (φ : K →+* ℝ) (ε : (𝓞 K)ˣ) (h1 : 1 < φ ε)
    (gen : ∀ u : (𝓞 K)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n) : regulator K = Real.log (φ ε) := by
  classical
  obtain ⟨a, b⟩ := places_pos h2 hD
  have c := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  rw [a, b] at c
  have r : rank K = 1 := by rw [rank, c]
  -- `ε` generates the units up to roots of unity
  have top : Subgroup.closure (Set.range fun _ : Fin (rank K) => ε) ⊔ torsion K = ⊤ := by
    refine (Subgroup.eq_top_iff' _).mpr fun u => ?_
    have hε : ε ∈ Subgroup.closure (Set.range fun _ : Fin (rank K) => ε) :=
      Subgroup.subset_closure ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := gen u
    · exact Subgroup.mem_sup_left (zpow_mem hε n)
    · rw [← neg_one_mul]
      exact mul_mem (Subgroup.mem_sup_right neg_one_mem_torsion)
        (Subgroup.mem_sup_left (zpow_mem hε n))
  have key := regOfFamily_div_regulator (fun _ : Fin (rank K) => ε)
  rw [top, Subgroup.index_top, Nat.cast_one, div_eq_one_iff_eq (regulator_ne_zero K)] at key
  -- the place of `φ` and the other place
  let v : InfinitePlace K := InfinitePlace.mk (ofRealHom.comp φ)
  have hv (x : K) : v x = |φ x| := by
    rw [InfinitePlace.apply]; simp
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace K, w ≠ v := by
    have : Nontrivial (InfinitePlace K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne v
  have e : {x // x ≠ w} ≃ Fin (rank K) := Fintype.equivOfCardEq (by simp [c, r])
  have hr : InfinitePlace.IsReal v := by
    rw [InfinitePlace.isReal_mk_iff]
    rw [ComplexEmbedding.isReal_iff]
    ext x; simp [ComplexEmbedding.conjugate]
  have card1 : Fintype.card {x // x ≠ w} = 1 := by simp [c]
  have := Fintype.card_le_one_iff_subsingleton.mp card1.le
  let i : {x // x ≠ w} := ⟨v, hw.symm⟩
  let _ : Unique {x // x ≠ w} := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
  rw [← key, regOfFamily_eq_det _ w e, Matrix.det_unique, Matrix.of_apply]
  change |((i.1.mult : ℝ) * Real.log (v (ε : K)))| = _
  rw [show i.1.mult = 1 from InfinitePlace.mult_isReal ⟨v, hr⟩, hv, abs_of_pos (zero_lt_one.trans h1),
    Nat.cast_one, one_mul, abs_of_pos (Real.log_pos h1)]
end Invariants

/-- nt.dedekind-zeta.quadratic.proof. All parts of the theorem for every number field `K` of
degree `2`. The first three clauses say that `chi K` is the function `χ_D` of the statement. -/
theorem quadratic (K : Type*) [Field K] [NumberField K] (h2 : finrank ℚ K = 2) :
    -- the function `χ_D`
    (∀ p : ℕ, p.Prime → (Splits K p ∧ chi K p = 1) ∨ (Inert K p ∧ chi K p = -1) ∨
      (Ramifies K p ∧ chi K p = 0)) ∧
    chi K 1 = 1 ∧ (∀ k n : ℕ, 0 < k → 0 < n → chi K (k * n) = chi K k * chi K n) ∧
    -- (a)
    (∃! χ : DirichletCharacter ℂ (discr K).natAbs, ∀ n : ℕ, 0 < n → χ n = chi K n) ∧
    ∀ χ : DirichletCharacter ℂ (discr K).natAbs, (∀ n : ℕ, 0 < n → χ n = chi K n) →
      Primitive χ ∧ χ ≠ 1 ∧ (0 < discr K → χ (-1) = 1) ∧ (discr K < 0 → χ (-1) = -1) ∧
      -- (b)
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * LSeries ↗χ s) ∧
      -- (c)
      (0 < discr K → ∀ (φ : K →+* ℝ) (ε : (𝓞 K)ˣ), 1 < φ ε →
        (∀ u : (𝓞 K)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n) →
        χ.LFunction 1 = ((2 * classNumber K * Real.log (φ ε) / √(discr K) : ℝ) : ℂ)) ∧
      (discr K < 0 → χ.LFunction 1 =
        ((2 * Real.pi * classNumber K / (torsionOrder K * √|(discr K : ℝ)|) : ℝ) : ℂ)) := by
  obtain ⟨χ₀, h0, prim, ne1, neg1⟩ := exists_char h2
  refine ⟨fun p hp => ?_, chi_one K, fun k n hk hn => chi_mul K hk.ne' hn.ne',
    ⟨χ₀, h0, fun ψ hψ => char_unique fun n hn => (hψ n hn).trans (h0 n hn).symm⟩, ?_⟩
  · rw [chi_prime K hp]
    rcases cases h2 hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]
  intro χ hχ
  obtain rfl : χ = χ₀ := char_unique fun n hn => (hχ n hn).trans (h0 n hn).symm
  refine ⟨prim, ne1, fun h => by rw [neg1, ite_eq_left h], fun h => by rw [neg1, ite_eq_right h.not_gt],
    fun s hs => zeta_eq h2 hχ hs, fun hD φ ε h1 gen => ?_, fun hD => ?_⟩
  · obtain ⟨a, b⟩ := places_pos h2 hD
    rw [value_at_one h2 hχ ne1, dedekindZeta_residue_def, a, b, regulator_pos h2 hD φ ε h1 gen,
      torsionOrder_eq_two_of_nrRealPlaces_pos (by omega),
      abs_of_pos (show (0 : ℝ) < discr K by exact_mod_cast hD)]
    congr 1
    push_cast
    have : √(discr K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hD)).ne'
    field_simp
  · obtain ⟨a, b⟩ := places_neg h2 hD
    rw [value_at_one h2 hχ ne1, dedekindZeta_residue_def, a, b, regulator_neg h2 hD]
    congr 1
    ring

end
end Arche.Lessons.DedekindZeta.Quadratic
