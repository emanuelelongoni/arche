import Arche.Lessons.FiniteChance.Deviations
import Arche.Lessons.Probabilistic.Shared

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.SubsetSums
open Arche.Lessons.FiniteChance Arche.Lessons.FiniteChance.Space Shared

/-- All subsets of `A` have different sums. -/
def Distinct (A : Finset ℕ) : Prop :=
  ∀ S T, S ⊆ A → T ⊆ A → ∑ a ∈ S, a = ∑ a ∈ T, a → S = T

variable (A : Finset ℕ)

/-- The space of the independent fair choices `ε`. -/
abbrev Cube := A → Bool

/-- The term `ε i * a i`. -/
def term (i : A) (ε : Cube A) : ℝ := if ε i then (i.1 : ℝ) else 0

/-- The random subset sum. -/
def X (ε : Cube A) : ℝ := ∑ i, term A i ε

/-- The law of the fair choices. -/
def law : Law (Cube A) := uniform (Cube A)

lemma cardCube : (Fintype.card (Cube A) : ℝ) = 2 ^ A.card := by simp

lemma probCard (B : Cube A → Prop) :
    P (law A) B = ((univ.filter B).card : ℝ) / 2 ^ A.card := by
  unfold P law
  rw [uniformE, sum_boole, cardCube]

lemma meanTerm (i : A) (c : ℝ) :
    E (law A) (fun ε => if ε i then c else 0) = c / 2 := by
  have h := prescribed ({i} : Finset A) (fun _ => true)
  simp only [mem_singleton, forall_eq, card_singleton, pow_one, Fintype.card_coe] at h
  unfold law
  rw [uniformE, cardCube, ← sum_filter, sum_const, nsmul_eq_mul, h]
  field_simp

lemma varianceTerm (i : A) : variance (law A) (term A i) = (i.1 : ℝ) ^ 2 / 4 := by
  rw [varIdentity]
  have : (fun ε => term A i ε ^ 2) = fun ε => if ε i then (i.1 : ℝ) ^ 2 else 0 := by
    funext ε; unfold term; split_ifs <;> simp
  rw [this, meanTerm]
  have m : E (law A) (term A i) = (i.1 : ℝ) / 2 := meanTerm A i _
  rw [m]; ring

lemma termsIndependent : Pairwise fun i j => indep (law A) (term A i) (term A j) := by
  intro i j hij x y
  have h := independentCount (fun ε : Cube A => term A i ε = x) (fun ε => term A j ε = y) {i}
    (fun ε δ h => by simp only [term, h i (mem_singleton_self i)])
    (fun ε δ h => by simp only [term, h j (by simpa using hij.symm)])
  have h' : ((univ.filter fun ε : Cube A => term A i ε = x ∧ term A j ε = y).card : ℝ) *
      2 ^ A.card = (univ.filter fun ε : Cube A => term A i ε = x).card *
        (univ.filter fun ε : Cube A => term A j ε = y).card := by
    rw [← cardCube]; exact_mod_cast h
  rw [probCard, probCard, probCard, div_mul_div_comm, ← h']
  field_simp
  congr!

/-- Step 1. The variance is a quarter of the sum of the squares. -/
lemma step1 (N : ℕ) (hA : A ⊆ Icc 1 N) :
    variance (law A) (X A) = 1 / 4 * ∑ i : A, (i.1 : ℝ) ^ 2 ∧
      variance (law A) (X A) ≤ A.card * N ^ 2 / 4 := by
  have e : variance (law A) (X A) = 1 / 4 * ∑ i : A, (i.1 : ℝ) ^ 2 := by
    rw [show X A = fun ε => ∑ i, term A i ε from rfl,
      Expectation.addVariance _ _ (termsIndependent A), mul_sum]
    exact sum_congr rfl fun i _ => by rw [varianceTerm]; ring
  refine ⟨e, ?_⟩
  have : ∑ i : A, (i.1 : ℝ) ^ 2 ≤ ∑ _i : A, (N : ℝ) ^ 2 := sum_le_sum fun i _ => by
    have := (mem_Icc.mp (hA i.2)).2
    gcongr
  rw [e]
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  linarith

/-- An open interval of the length `L` contains at most `L + 1` integers. -/
lemma few (T : Finset ℕ) (u L : ℝ) (hL : 0 ≤ L) (h : ∀ t ∈ T, u < t ∧ (t : ℝ) < u + L) :
    (T.card : ℝ) ≤ L + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [card_empty, Nat.cast_zero]; linarith
  have sub : T ⊆ Icc (T.min' hT) (T.max' hT) := fun t ht =>
    mem_Icc.mpr ⟨T.min'_le t ht, T.le_max' t ht⟩
  have c := card_le_card sub
  have le := T.min'_le _ (T.max'_mem hT)
  rw [Nat.card_Icc] at c
  have c' : (T.card : ℝ) ≤ (T.max' hT : ℝ) + 1 - T.min' hT := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub (by omega)]; exact_mod_cast c
  linarith [(h _ (T.min'_mem hT)).1, (h _ (T.max'_mem hT)).2]

/-- The subset that belongs to a choice, and its sum. -/
def chosen (ε : Cube A) : Finset ℕ := (univ.filter fun i : A => ε i).map (Function.Embedding.subtype _)

lemma chosenSum (ε : Cube A) : ((∑ a ∈ chosen A ε, a : ℕ) : ℝ) = X A ε := by
  simp [chosen, X, term, sum_filter]

lemma chosenInjective : Function.Injective (chosen A) := by
  intro ε δ h
  funext i
  have m (ε : Cube A) : i.1 ∈ chosen A ε ↔ ε i = true := by simp [chosen]
  exact Bool.eq_iff_iff.mpr ((m ε).symm.trans ((h ▸ Iff.rfl : i.1 ∈ chosen A ε ↔ i.1 ∈ chosen A δ).trans (m δ)))

/-- comb.probabilistic.subset-sums.proof. Chebyshev's inequality puts three quarters of all
sums into a short interval. -/
theorem subsetSums (N : ℕ) (hA : A ⊆ Icc 1 N) (hk : 1 ≤ A.card) (h : Distinct A) :
    (2 : ℝ) ^ A.card ≤ 4 * N * Real.sqrt A.card := by
  obtain ⟨a, ha⟩ := card_pos.mp hk
  have hN : (1 : ℝ) ≤ N := by
    have := mem_Icc.mp (hA ha)
    exact_mod_cast this.1.trans this.2
  have hs : 1 ≤ Real.sqrt A.card := by
    rw [Real.one_le_sqrt]; exact_mod_cast hk
  set r := N * Real.sqrt A.card with hr
  have hr1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le hN hs
  set μ := E (law A) (X A)
  have tail : P (law A) (fun ε => r ≤ |X A ε - μ|) ≤ 1 / 4 := by
    refine (Deviations.chebyshev (law A) (X A) (by linarith)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine (step1 A N hA).2.trans_eq ?_
    rw [hr, mul_pow, Real.sq_sqrt (by positivity)]; ring
  let good : Finset (Cube A) := univ.filter fun ε => ¬ r ≤ |X A ε - μ|
  have many : 3 / 4 * (2 : ℝ) ^ A.card ≤ good.card := by
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Cube A)))
      fun ε => r ≤ |X A ε - μ|
    have c' : ((univ.filter fun ε => r ≤ |X A ε - μ|).card : ℝ) + good.card = 2 ^ A.card := by
      rw [← cardCube, ← card_univ]; exact_mod_cast c
    rw [probCard, div_le_iff₀ (by positivity)] at tail
    linarith
  -- different choices have different sums
  have inj : Set.InjOn (fun ε => ∑ a ∈ chosen A ε, a) (good : Set (Cube A)) := by
    intro ε _ δ _ e
    refine chosenInjective A (h _ _ ?_ ?_ e) <;>
    · intro b hb
      simp only [chosen, mem_map, mem_filter] at hb
      obtain ⟨i, _, rfl⟩ := hb
      exact i.2
  have bound := few (good.image fun ε => ∑ a ∈ chosen A ε, a) (μ - r) (2 * r) (by linarith) (by
    intro t ht
    obtain ⟨ε, hε, rfl⟩ := mem_image.mp ht
    have := abs_lt.mp (not_le.mp (mem_filter.mp hε).2)
    rw [chosenSum]
    constructor <;> linarith [this.1, this.2])
  rw [card_image_of_injOn inj] at bound
  have : (2 : ℝ) ^ A.card ≤ 4 * r := by linarith
  rw [hr] at this; linarith

/-- The example in comb.probabilistic.subset-sums: the powers of two. -/
theorem powers (k : ℕ) (hk : 1 ≤ k) :
    let B := (range k).image (2 ^ ·)
    B ⊆ Icc 1 (2 ^ (k - 1)) ∧ B.card = k ∧ Distinct B := by
  have inj : Function.Injective (fun i : ℕ => 2 ^ i) := Nat.pow_right_injective le_rfl
  refine ⟨?_, by rw [card_image_of_injective _ inj, card_range], ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  · intro S T hS hT e
    obtain ⟨S, _, rfl⟩ := subset_image_iff.mp hS
    obtain ⟨T, _, rfl⟩ := subset_image_iff.mp hT
    rw [sum_image inj.injOn, sum_image inj.injOn] at e
    rw [Finset.geomSum_injective le_rfl e]

end Arche.Lessons.Probabilistic.SubsetSums
