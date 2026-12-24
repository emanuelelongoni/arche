import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Linear maps and the values on a basis

Certificates of `lin.bases.free.proof`, `lin.bases.map-on-basis.proof` and
`lin.bases.additive-not-linear.proof`. A family is a basis if it is independent
(`LinearIndependent K b`) and spans (`span K (range b) = ⊤`). That a linear map can be prescribed on a
basis in exactly one way (`lin.maps.extension`) is taken from Mathlib.
-/

open Set Function Submodule Module

namespace Arche.Lessons.First.L1Bases.Maps

universe u v w x

variable {K : Type u} {V : Type v} {I : Type x} [Field K] [AddCommGroup V] [Module K V]

/-! ### Bases and free choice -/

/-- Step 1: for a basis every family of values belongs to exactly one linear map. -/
lemma free_step1 {b : I → V} (hli : LinearIndependent K b) (hsp : span K (range b) = ⊤)
    (Y : Type w) [AddCommGroup Y] [Module K Y] :
    Bijective (fun (T : V →ₗ[K] Y) (i : I) => T (b i)) := by
  let B : Basis I K V := Basis.mk hli hsp.ge
  have hB : ∀ i, B i = b i := fun i => Basis.mk_apply hli hsp.ge i
  constructor
  · intro S T h
    exact B.ext fun i => by rw [hB]; exact congrFun h i
  · intro y
    refine ⟨B.constr K y, funext fun i => ?_⟩
    have := B.constr_basis K y i
    rwa [hB] at this

/-- Step 2: the map with the value `1` at `b_j` and `0` at the other `b_i` reads off `c_j`. -/
lemma free_step2 {b : I → V} (h : Surjective (fun (T : V →ₗ[K] K) (i : I) => T (b i))) :
    LinearIndependent K b := by
  classical
  rw [linearIndependent_iff']
  intro s c zero j hj
  obtain ⟨T, hT⟩ := h fun i => if i = j then 1 else 0
  have hT' : ∀ i, T (b i) = if i = j then 1 else 0 := fun i => congrFun hT i
  calc c j = ∑ i ∈ s, c i * T (b i) := by simp [hT', hj]
    _ = T (∑ i ∈ s, c i • b i) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = 0 := by rw [zero, map_zero]

/-- Step 3: the projection to `V/U` and the zero map have the same values at all `b_i`. -/
lemma free_step3 {b : I → V}
    (h : Injective (fun (T : V →ₗ[K] V ⧸ span K (range b)) (i : I) => T (b i))) :
    span K (range b) = ⊤ := by
  have same : (span K (range b)).mkQ = 0 := h <| funext fun i => by
    simpa using subset_span (mem_range_self i)
  calc span K (range b) = LinearMap.ker (span K (range b)).mkQ := (ker_mkQ _).symm
    _ = ⊤ := by rw [same, LinearMap.ker_zero]

/-- Certifies `lin.bases.free.proof`. The map `E_Y` is `T ↦ (T(b_i))_i`. It is linear for every family;
(a) it is bijective for every `Y` if `b` is a basis; (b) if it is bijective for every `Y`, then `b` is a
basis (it is enough that `Y` runs through the spaces in the universes of `K` and of `V`); then the two
sharper claims, with `Y = K` and with `Y = V/⟨b⟩`. -/
theorem free (b : I → V) :
    (∀ (Y : Type w) [AddCommGroup Y] [Module K Y],
      IsLinearMap K (fun (T : V →ₗ[K] Y) (i : I) => T (b i))) ∧
    (LinearIndependent K b ∧ span K (range b) = ⊤ →
      ∀ (Y : Type w) [AddCommGroup Y] [Module K Y],
        Bijective (fun (T : V →ₗ[K] Y) (i : I) => T (b i))) ∧
    ((∀ (Y : Type u) [AddCommGroup Y] [Module K Y],
        Bijective (fun (T : V →ₗ[K] Y) (i : I) => T (b i))) →
      (∀ (Y : Type v) [AddCommGroup Y] [Module K Y],
        Bijective (fun (T : V →ₗ[K] Y) (i : I) => T (b i))) →
      LinearIndependent K b ∧ span K (range b) = ⊤) ∧
    (Surjective (fun (T : V →ₗ[K] K) (i : I) => T (b i)) → LinearIndependent K b) ∧
    (Injective (fun (T : V →ₗ[K] V ⧸ span K (range b)) (i : I) => T (b i)) →
      span K (range b) = ⊤) :=
  ⟨fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun h Y _ _ => free_step1 h.1 h.2 Y,
    fun h h' => ⟨free_step2 (h K).2, free_step3 (h' _).1⟩, free_step2, free_step3⟩

/-! ### Properties of a map seen on a basis -/

variable {Y : Type w} [AddCommGroup Y] [Module K Y]

/-- The idea: `∑ c_i T(b_i) = T(∑ c_i b_i)`. -/
lemma image_combination (b : I → V) (T : V →ₗ[K] Y) (c : I →₀ K) :
    (c.sum fun i a => a • T (b i)) = T (c.sum fun i a => a • b i) := by
  simp only [Finsupp.sum, map_sum, map_smul]

/-- Every vector is a combination of the members of a basis. -/
lemma expand (b : Basis I K V) (v : V) : ((b.repr v).sum fun i a => a • b i) = v :=
  b.linearCombination_repr v

/-- Step 1. -/
lemma injective_iff (b : Basis I K V) (T : V →ₗ[K] Y) :
    Injective T ↔ LinearIndependent K (fun i => T (b i)) := by
  rw [linearIndependent_iff]
  simp only [Finsupp.linearCombination_apply]
  constructor
  · intro inj c hc
    rw [image_combination] at hc
    have zero : (c.sum fun i a => a • b i) = 0 := inj (hc.trans (map_zero T).symm)
    exact linearIndependent_iff.mp b.linearIndependent c zero
  · intro ind
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have coeff : b.repr v = 0 := ind _ (by rw [image_combination, expand, hv])
    rw [← expand b v, coeff, Finsupp.sum_zero_index]

/-- Step 2: the image of `T` is the span of the images. -/
lemma surjective_iff (b : Basis I K V) (T : V →ₗ[K] Y) :
    Surjective T ↔ span K (range fun i => T (b i)) = ⊤ := by
  have im : LinearMap.range T = span K (range fun i => T (b i)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [← expand b v, ← image_combination]
      exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
  rw [← im, LinearMap.range_eq_top]

/-- Certifies `lin.bases.map-on-basis.proof`: parts (a), (b) and (c). An isomorphism is a linear map that
has a linear inverse. -/
theorem map_on_basis (b : Basis I K V) (T : V →ₗ[K] Y) :
    (Injective T ↔ LinearIndependent K (fun i => T (b i))) ∧
    (Surjective T ↔ span K (range fun i => T (b i)) = ⊤) ∧
    ((∃ e : V ≃ₗ[K] Y, (e : V →ₗ[K] Y) = T) ↔
      LinearIndependent K (fun i => T (b i)) ∧ span K (range fun i => T (b i)) = ⊤) := by
  refine ⟨injective_iff b T, surjective_iff b T, ?_⟩
  -- Step 3
  rw [← injective_iff, ← surjective_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.injective, e.surjective⟩
  · intro h
    exact ⟨LinearEquiv.ofBijective T h, rfl⟩

/-! ### Additive and not a multiple -/

/-- Step 1: a relation with `b ≠ 0` would make `√2` rational. -/
lemma sqrt_two_step1 (a b : ℚ) (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply irrational_sqrt_two
    refine ⟨-(a / b), ?_⟩
    push_cast
    field_simp
    linarith
  subst hb
  exact ⟨by simpa using h, rfl⟩

/-- Step 2: complete `{1, √2}` to a basis, and send `1` to `1` and the other members to `0`. -/
lemma sqrt_two_step2 : ∃ f : ℝ →ₗ[ℚ] ℝ, f 1 = 1 ∧ f √2 = 0 := by
  classical
  have ne : √2 ≠ 1 := fun h => irrational_sqrt_two ⟨1, by rw [h, Rat.cast_one]⟩
  have pair : LinearIndependent ℚ ![(1 : ℝ), √2] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact sqrt_two_step1 a b (by simpa [Rat.smul_def] using h)
  have ind : LinearIndepOn ℚ id (range ![(1 : ℝ), √2]) := pair.linearIndepOn_id
  have spans : (⊤ : Submodule ℚ ℝ) ≤ span ℚ (univ : Set ℝ) := by rw [span_univ]
  let B := Basis.extendLe ind (subset_univ _) spans
  have mem : ∀ r ∈ range ![(1 : ℝ), √2], ∃ i, B i = r := by
    intro r hr
    exact Basis.subset_extendLe ind (subset_univ _) spans hr
  obtain ⟨i, hi⟩ := mem 1 ⟨0, rfl⟩
  obtain ⟨j, hj⟩ := mem √2 ⟨1, rfl⟩
  let w : _ → ℝ := fun k => if k = i then 1 else 0
  have ji : j ≠ i := by
    rintro rfl
    exact ne (hj.symm.trans hi)
  have value_i := B.constr_basis ℚ w i
  have value_j := B.constr_basis ℚ w j
  rw [hi] at value_i
  rw [hj] at value_j
  exact ⟨B.constr ℚ w, value_i.trans (ite_eq_left rfl), value_j.trans (ite_eq_right ji)⟩

/-- Certifies `lin.bases.additive-not-linear.proof`: a map `ℝ → ℝ` that respects sums, with `f(1) = 1`
and `f(√2) = 0`, is not a multiple of the identity. -/
theorem additive_not_linear :
    ∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧ (¬ ∃ c : ℝ, ∀ x, f x = c * x) ∧
      f 1 = 1 ∧ f √2 = 0 := by
  obtain ⟨f, h1, h2⟩ := sqrt_two_step2
  refine ⟨f, f.map_add, ?_, h1, h2⟩
  -- Step 3
  rintro ⟨c, hc⟩
  have c1 : c = 1 := by rw [← h1, hc 1, mul_one]
  have : √2 = 0 := by rw [← h2, hc, c1, one_mul]
  exact (Real.sqrt_pos.mpr two_pos).ne' this

/-- The remark: a continuous map that respects sums agrees with `x ↦ f(1)x` at the rational numbers, and
so everywhere. -/
theorem continuous_additive {f : ℝ → ℝ} (add : ∀ x y, f (x + y) = f x + f y) (cont : Continuous f)
    (x : ℝ) : f x = f 1 * x := by
  have rational : ∀ q : ℚ, f q = f 1 * q := by
    intro q
    have := map_rat_smul (AddMonoidHom.mk' f add) q (1 : ℝ)
    simpa [Rat.smul_def, mul_comm] using this
  exact congrFun (Rat.denseRange_cast.equalizer cont (by fun_prop) (funext rational)) x

end Arche.Lessons.First.L1Bases.Maps
