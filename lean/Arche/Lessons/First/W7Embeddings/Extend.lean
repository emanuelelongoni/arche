import Arche.Lessons.First.W7Embeddings.OneRoot
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Embeddings extend where the polynomials split

Certifies `fld.embeddings.extend.proof`: one generator after the other, by
`fld.embeddings.one-root`. Mathlib's theorems on extending homomorphisms are not used.
-/

namespace Arche.Lessons.First.W7Embeddings.Extend

open Polynomial IntermediateField W7Extensions.OneElement W7Extensions.MinimalPolynomial

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L]

/-- Step 1. If `τ : E → Ω` extends `σ`, and `f^σ` is a product of polynomials of degree 1, then `τ`
extends to `E(a)` for a root `a` of `f`. The field `E(a)` is written as the join `F`. -/
theorem step1 {σ : K →+* Ω} (E : IntermediateField K L) (τ : E →+* Ω)
    (hτ : ∀ c, τ (algebraMap K E c) = σ c) {a : L} {f : K[X]} (hf : 0 < f.natDegree)
    (hfa : aeval a f = 0) (hs : (f.map σ).Splits) {F : IntermediateField K L}
    (hF : F = E ⊔ adjoin K {a}) :
    ∃ τ' : F →+* Ω, ∀ (x : E) (hx : (x : L) ∈ F), τ' ⟨x, hx⟩ = τ x := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hfE : aeval a (f.map (algebraMap K E)) = 0 := by rw [aeval_map_algebraMap, hfa]
  have ha : IsAlgebraic E a := ⟨_, (Polynomial.map_ne_zero_iff (algebraMap K E).injective).2 hf0, hfE⟩
  have hm := generates_minpoly ha
  -- `f = m h`, so `f^σ = f^τ = m^τ h^τ`
  obtain ⟨h, hh⟩ := (hm.2 _).1 hfE
  have carried : f.map σ = (minpoly E a).map τ * h.map τ := by
    rw [← Polynomial.map_mul, ← hh, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun c => (hτ c).symm
  -- so `m^τ` is a product of polynomials of degree 1 and has a root
  have hsm : ((minpoly E a).map τ).Splits :=
    hs.of_dvd ((Polynomial.map_ne_zero_iff σ.injective).2 hf0) ⟨_, carried⟩
  have hdeg : ((minpoly E a).map τ).degree ≠ 0 := by
    rw [degree_map]
    exact fun h0 => not_unit hm (isUnit_iff_degree_eq_zero.2 h0)
  obtain ⟨b, hb⟩ := hsm.exists_eval_eq_zero hdeg
  obtain ⟨τ', -⟩ := OneRoot.occurs ha hb
  have eq : E⟮a⟯.restrictScalars K = F := by rw [hF, restrictScalars_adjoin_eq_sup]
  subst eq
  exact ⟨τ'.1, fun x _ => τ'.2 x⟩

section Steps

variable {r : ℕ} (a : Fin r → L) (f : Fin r → K[X])

/-- The field `M(a_1, …, a_i)`. -/
def stage (M : IntermediateField K L) (i : ℕ) : IntermediateField K L :=
  M ⊔ adjoin K (a '' {j | (j : ℕ) < i})

theorem stage_zero (M : IntermediateField K L) : stage a M 0 = M := by simp [stage]

theorem stage_succ (M : IntermediateField K L) {i : ℕ} (hi : i < r) :
    stage a M (i + 1) = stage a M i ⊔ adjoin K {a ⟨i, hi⟩} := by
  have : {j : Fin r | (j : ℕ) < i + 1} =
      ({j | (j : ℕ) < i} ∪ {⟨i, hi⟩} : Set (Fin r)) := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  rw [stage, stage, this, Set.image_union, Set.image_singleton, adjoin_union, sup_assoc]

theorem le_stage (M : IntermediateField K L) (i : ℕ) : M ≤ stage a M i := le_sup_left

variable {a f}

/-- Steps 2 and 3. The first step is applied to `E = M, M(a_1), …` in turn. -/
theorem steps {σ : K →+* Ω} (hf : ∀ i, 0 < (f i).natDegree) (hfa : ∀ i, aeval (a i) (f i) = 0)
    (hs : ∀ i, ((f i).map σ).Splits) (M : IntermediateField K L) (τ : M →+* Ω)
    (hτ : ∀ c, τ (algebraMap K M c) = σ c) (i : ℕ) (hi : i ≤ r) :
    ∃ τ' : stage a M i →+* Ω, ∀ x : M, τ' ⟨x, le_stage a M i x.2⟩ = τ x := by
  induction i with
  | zero =>
    exact ⟨τ.comp (IntermediateField.inclusion (stage_zero a M).le).toRingHom, fun x => rfl⟩
  | succ i ih =>
    obtain ⟨ρ, hρ⟩ := ih (by omega)
    obtain ⟨ρ', hρ'⟩ := step1 (σ := σ) (stage a M i) ρ
      (fun c => (hρ (algebraMap K M c)).trans (hτ c)) (hf ⟨i, hi⟩) (hfa _) (hs _)
      (stage_succ a M hi)
    exact ⟨ρ', fun x => (hρ' ⟨x, le_stage a M i x.2⟩ _).trans (hρ x)⟩

/-- Step 3. An embedding of a middle field `M` extends to `L`. -/
theorem middle {σ : K →+* Ω} (gen : adjoin K (Set.range a) = ⊤) (hf : ∀ i, 0 < (f i).natDegree)
    (hfa : ∀ i, aeval (a i) (f i) = 0) (hs : ∀ i, ((f i).map σ).Splits)
    (M : IntermediateField K L) (τ : M →+* Ω) (hτ : ∀ c, τ (algebraMap K M c) = σ c) :
    ∃ τ' : L →+* Ω, ∀ x : M, τ' x = τ x := by
  obtain ⟨ρ, hρ⟩ := steps hf hfa hs M τ hτ r le_rfl
  have top : stage a M r = ⊤ := by
    have : {j : Fin r | (j : ℕ) < r} = Set.univ := Set.eq_univ_of_forall fun j => j.2
    rw [stage, this, Set.image_univ, gen, sup_top_eq]
  have mem (y : L) : y ∈ stage a M r := top ▸ mem_top
  exact ⟨ρ.comp ((RingHom.id L).codRestrict (stage a M r) mem), hρ⟩

/-- Step 2. The embedding `σ` extends to `L`, from the field `K_0 = K`. -/
theorem base {σ : K →+* Ω} (gen : adjoin K (Set.range a) = ⊤) (hf : ∀ i, 0 < (f i).natDegree)
    (hfa : ∀ i, aeval (a i) (f i) = 0) (hs : ∀ i, ((f i).map σ).Splits) :
    ∃ τ : L →+* Ω, ∀ c, τ (algebraMap K L c) = σ c := by
  have h0 (c : K) : botEquiv K L (algebraMap K (⊥ : IntermediateField K L) c) = c :=
    botEquiv_def c
  obtain ⟨τ, hτ⟩ := middle gen hf hfa hs ⊥ (σ.comp (botEquiv K L).toRingEquiv.toRingHom)
    fun c => congrArg σ (h0 c)
  exact ⟨τ, fun c => (hτ (algebraMap K _ c)).trans (congrArg σ (h0 c))⟩

end Steps

/-- The example: a finite extension of `ℚ` is generated by a basis, whose elements are roots of
their minimal polynomials, and polynomials over `ℂ` split. -/
theorem number_field (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] :
    Nonempty (L →+* ℂ) := by
  let b := Module.finBasis ℚ L
  have int (i) : IsIntegral ℚ (b i) := Algebra.IsIntegral.isIntegral _
  obtain ⟨τ, -⟩ := base (σ := algebraMap ℚ ℂ) (a := b) (f := fun i => minpoly ℚ (b i))
    (by
      rw [eq_top_iff]
      intro x _
      rw [← b.sum_repr x]
      exact sum_mem fun i _ => IntermediateField.smul_mem _ (subset_adjoin ℚ _ (Set.mem_range_self i)))
    (fun i => minpoly.natDegree_pos (int i)) (fun i => minpoly.aeval _ _)
    (fun i => IsAlgClosed.splits _)
  exact ⟨τ⟩

/-- `fld.embeddings.extend.proof`: the extension from `K`, the extension from a middle field `M`,
and the example. -/
theorem extend :
    (∀ {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] (σ : K →+* Ω) (r : ℕ)
      (a : Fin r → L) (f : Fin r → K[X]), adjoin K (Set.range a) = ⊤ →
      (∀ i, 0 < (f i).natDegree) → (∀ i, aeval (a i) (f i) = 0) →
      (∀ i, ((f i).map σ).Splits) →
      (∃ τ : L →+* Ω, ∀ c, τ (algebraMap K L c) = σ c) ∧
      ∀ (M : IntermediateField K L) (τ : M →+* Ω), (∀ c, τ (algebraMap K M c) = σ c) →
        ∃ τ' : L →+* Ω, ∀ x : M, τ' x = τ x) ∧
    (∀ (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L], Nonempty (L →+* ℂ)) :=
  ⟨fun _ _ _ _ gen hf hfa hs => ⟨base gen hf hfa hs, middle gen hf hfa hs⟩, number_field⟩

end Arche.Lessons.First.W7Embeddings.Extend
