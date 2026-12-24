import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Tactic
import Arche.Lessons.Linear.BasisExtension

namespace Arche.Lessons.MissingAlgebra.Linear.DoubleDual
open Module

universe u v w
variable {K : Type*} {V : Type w} [Field K] [AddCommGroup V] [Module K V]

/-- The functional that sends a vector to the sum of its coefficients. -/
noncomputable def total {I : Type*} (b : Basis I K V) : Dual K V := b.constr K fun _ => (1 : K)

lemma total_basis {I : Type*} (b : Basis I K V) (i : I) : total b (b i) = 1 := by
  simp [total]

/-- The functional `s` and the coordinate functionals, as one family. -/
noncomputable def family {I : Type*} (b : Basis I K V) : Option I → Dual K V
  | none => total b
  | some i => b.coord i

/-- The first claim: the functionals `s` and `bᵢ*` are independent if the basis is infinite. -/
lemma independent {I : Type*} [Infinite I] (b : Basis I K V) :
    LinearIndependent K (family b) := by
  classical
  rw [linearIndependent_iff]
  intro c hc
  -- The relation `c s + ∑ cᵢ bᵢ* = 0`, evaluated at `b k`.
  have value (k : I) : c none + c (some k) = 0 := by
    have h := LinearMap.congr_fun hc (b k)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_option_index_smul, LinearMap.add_apply,
      Finsupp.sum, LinearMap.sum_apply] at h
    simp only [family, LinearMap.smul_apply, total_basis, smul_eq_mul, mul_one, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, mul_ite, mul_zero, LinearMap.zero_apply] at h
    rw [Finset.sum_ite_eq' c.some.support k] at h
    by_cases hk : k ∈ c.some.support
    · rw [ite_eq_left hk] at h; exact h
    · rw [ite_eq_right hk] at h
      rw [show c (some k) = 0 from Finsupp.notMem_support_iff (f := c.some).mp hk]; exact h
  -- As `I` is infinite, some coefficient `c k` is zero.
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset c.some.support
  have zero : c none = 0 := by
    have := value k
    rwa [show c (some k) = 0 from Finsupp.notMem_support_iff (f := c.some).mp hk, add_zero] at this
  ext x
  cases x with
  | none => exact zero
  | some i => have := value i; rwa [zero, zero_add] at this

/-- Prescribe a functional on an independent family: extend it to a basis, then extend linearly. -/
lemma prescribe {W ι : Type*} [AddCommGroup W] [Module K W] {f : ι → W}
    (h : LinearIndependent K f) (a : ι → K) : ∃ φ : W →ₗ[K] K, ∀ i, φ (f i) = a i := by
  classical
  let B := Basis.sumExtend h
  obtain ⟨φ, hφ, _⟩ := Arche.BasisExtension.uniqueExtension B (Sum.elim a fun _ => 0)
  refine ⟨φ, fun i => ?_⟩
  have := hφ (.inl i)
  rwa [show B (.inl i) = f i by simp [B, Basis.sumExtend]; rfl] at this

/-- Evaluation is not surjective, for every space with an infinite basis. -/
lemma notSurjective {I : Type*} [Infinite I] (b : Basis I K V) :
    ¬ Function.Surjective (Dual.eval K V) := by
  intro surj
  obtain ⟨φ, hφ⟩ := prescribe (independent b) fun x => x.elim 1 fun _ => 0
  obtain ⟨v, rfl⟩ := surj φ
  have coords (i : I) : b.coord i v = 0 := hφ (some i)
  have v0 : v = 0 := b.repr.map_eq_zero_iff.mp (Finsupp.ext coords)
  have one : Dual.eval K V v (total b) = 1 := hφ none
  rw [v0, map_zero, LinearMap.zero_apply] at one
  exact zero_ne_one one

/-- For a space over `ℚ` with a basis indexed by `ℕ` there is not even a bijection. -/
lemma noBijection {V : Type*} [AddCommGroup V] [Module ℚ V] (b : Basis ℕ ℚ V) :
    ¬ ∃ g : V → Dual ℚ (Dual ℚ V), Function.Bijective g := by
  classical
  -- `V` is countable: each vector is a finite list of rational coefficients.
  have countable : Countable V :=
    ((Finsupp.graph_injective ℕ ℚ).comp b.repr.toEquiv.injective).countable
  have li : LinearIndependent ℚ fun i => b.coord i :=
    (independent b).comp some (Option.some_injective _)
  -- For each set `S` a functional `φ_S` on the dual space.
  have ex (S : Set ℕ) : ∃ φ : Dual ℚ (Dual ℚ V), ∀ i, φ (b.coord i) = if i ∈ S then 1 else 0 :=
    prescribe li _
  choose φ hφ using ex
  have inj : Function.Injective φ := by
    intro S T h
    ext i
    have e : (if i ∈ S then (1 : ℚ) else 0) = if i ∈ T then 1 else 0 := by
      rw [← hφ S i, ← hφ T i, h]
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp_all
  rintro ⟨g, hg⟩
  have : Countable (Dual ℚ (Dual ℚ V)) := hg.2.countable
  have : Countable (Set ℕ) := inj.countable
  -- Cantor's theorem: there is no injection from the sets to the numbers.
  obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective e he

/-- Evaluation is always injective: a vector `v ≠ 0` belongs to a basis. -/
lemma injective : Function.Injective (Dual.eval K V) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra ne
  have li : LinearIndependent K fun _ : Unit => v := LinearIndependent.of_subsingleton () ne
  obtain ⟨f, hf⟩ := prescribe li fun _ => 1
  have : f v = 0 := LinearMap.congr_fun hv f
  exact one_ne_zero ((hf ()).symm.trans this)

/-- In finite dimension evaluation is an isomorphism, by the count of dimensions. -/
lemma finite [FiniteDimensional K V] : Function.Bijective (Dual.eval K V) := by
  have size : finrank K V = finrank K (Dual K (Dual K V)) := by
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
  exact ⟨injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mp injective⟩

/-- lin.further.false-double-dual.witness. The claim fails for every space with an infinite basis,
over every field, and such a space exists. Over `ℚ` with a countable basis there is no bijection
between `V` and its double dual at all. Evaluation is injective always and bijective in finite
dimension. -/
theorem falseDoubleDual :
    (∀ (K : Type u) (V : Type v) (I : Type w) [Field K] [AddCommGroup V] [Module K V] [Infinite I] (_ : Basis I K V),
      ¬ Function.Bijective (Dual.eval K V)) ∧
    (¬ ∃ g : (ℕ →₀ ℚ) → Dual ℚ (Dual ℚ (ℕ →₀ ℚ)), Function.Bijective g) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V],
      Function.Injective (Dual.eval K V)) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Function.Bijective (Dual.eval K V)) :=
  ⟨fun _ _ _ _ _ _ _ b h => notSurjective b h.2, noBijection Finsupp.basisSingleOne,
    fun _ _ _ _ _ => injective, fun _ _ _ _ _ _ => finite⟩

/-- The claim itself, refuted. -/
theorem refuted : ¬ ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
    Function.Bijective (Dual.eval K V) := fun h =>
  falseDoubleDual.1 ℚ (ℕ →₀ ℚ) ℕ Finsupp.basisSingleOne (h ℚ (ℕ →₀ ℚ))

end Arche.Lessons.MissingAlgebra.Linear.DoubleDual
