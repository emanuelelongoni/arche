import Arche.Lessons.RealClosed.Orders

/-! # Extending an order (logic.real.odd-degree.proof) -/

open Polynomial IntermediateField
namespace Arche.Lessons.RealClosed.OddDegree
open Shared Orders

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Step 1: square roots -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma exists_eq_add_mul {E : Type*} [Field E] [Algebra K E] {a : K} {s : E}
    (hs : s ^ 2 = algebraMap K E a) (z : K⟮s⟯) :
    ∃ x y : K, (z : E) = algebraMap K E x + algebraMap K E y * s := by
  have hint : IsIntegral K s := ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, by simp [hs]⟩
  have hz : (z : E) ∈ Algebra.adjoin K {s} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact z.2
  generalize (z : E) = w at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by simpa using hx⟩
  | algebraMap x => exact ⟨x, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, c, rfl⟩ := hx
    obtain ⟨d, e, rfl⟩ := hy
    refine ⟨b * d + a * c * e, b * e + c * d, ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap K E c * algebraMap K E e) * hs

/-- Part (a), for any field `E ⊇ K` with an element `s = √a`. -/
theorem extends_sqrt {E : Type*} [Field E] [Algebra K E] {a : K} (ha : 0 < a) {s : E}
    (hs : s ^ 2 = algebraMap K E a) : OrderExtends K K⟮s⟯ := by
  by_cases hK : ∃ c : K, algebraMap K E c = s
  · -- If `√a ∈ K`, the field is `K`.
    obtain ⟨c, rfl⟩ := hK
    rw [orderExtends_iff]
    rintro ⟨n, p, z, hp, h⟩
    choose x y hxy using fun i => exists_eq_add_mul hs (z i)
    have h1 : (-1 : K) = ∑ i, p i * (x i + y i * c) ^ 2 := by
      apply (algebraMap K E).injective
      have := congrArg (algebraMap K⟮algebraMap K E c⟯ E) h
      simp only [map_neg, map_one, map_sum, map_mul, map_pow, map_add] at this ⊢
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← hxy]; rfl
    have : 0 ≤ ∑ i, p i * (x i + y i * c) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    linarith
  · rw [orderExtends_iff]
    rintro ⟨n, p, z, hp, h⟩
    choose x y hxy using fun i => exists_eq_add_mul hs (z i)
    set A : K := ∑ i, p i * (x i ^ 2 + a * y i ^ 2) with hA
    set B : K := ∑ i, p i * (2 * x i * y i) with hB
    have h1 : (-1 : E) = algebraMap K E A + algebraMap K E B * s := by
      have := congrArg (algebraMap K⟮s⟯ E) h
      simp only [map_neg, map_one, map_sum, map_mul, map_pow] at this
      rw [this, hA, hB, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz : algebraMap K⟮s⟯ E (z i) = algebraMap K E (x i) + algebraMap K E (y i) * s := hxy i
      have hp' : algebraMap K⟮s⟯ E (algebraMap K K⟮s⟯ (p i)) = algebraMap K E (p i) := rfl
      rw [hz, hp']
      simp only [map_mul, map_add, map_pow, map_ofNat]
      linear_combination (algebraMap K E (p i) * algebraMap K E (y i) ^ 2) * hs
    -- Compare the parts without `√a`.
    have hB0 : B = 0 := by
      by_contra hB0
      refine hK ⟨(-1 - A) / B, ?_⟩
      have : algebraMap K E B ≠ 0 := (_root_.map_ne_zero _).2 hB0
      rw [map_div₀, div_eq_iff this, map_sub, map_neg, map_one]
      linear_combination h1
    have h2 : (-1 : K) = A := by
      apply (algebraMap K E).injective
      simpa [hB0] using h1
    have : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by positivity)
    linarith

/-! ### Step 2: odd degree -/

/-- Zero, or of even degree with a positive highest coefficient. -/
def PosEven (s : K[X]) : Prop := s = 0 ∨ Even s.natDegree ∧ 0 < s.leadingCoeff

/-- Positive highest coefficients do not cancel. -/
lemma PosEven.add {s t : K[X]} (hs : PosEven s) (ht : PosEven t) : PosEven (s + t) := by
  rcases hs with rfl | ⟨hs, hs'⟩
  · simpa using ht
  rcases ht with rfl | ⟨ht, ht'⟩
  · rw [add_zero]; exact Or.inr ⟨hs, hs'⟩
  right
  rcases lt_trichotomy s.natDegree t.natDegree with h | h | h
  · have hd := degree_lt_degree h
    rw [natDegree_add_eq_right_of_degree_lt hd, leadingCoeff_add_of_degree_lt hd]
    exact ⟨ht, ht'⟩
  · have hd : s.degree = t.degree := by
      rw [degree_eq_natDegree (leadingCoeff_ne_zero.1 hs'.ne'),
        degree_eq_natDegree (leadingCoeff_ne_zero.1 ht'.ne'), h]
    have hl := leadingCoeff_add_of_degree_eq hd (add_pos hs' ht').ne'
    refine ⟨?_, hl ▸ add_pos hs' ht'⟩
    have : (s + t).natDegree = s.natDegree := by
      refine le_antisymm (natDegree_add_le_of_degree_le le_rfl h.ge) (le_natDegree_of_ne_zero ?_)
      rw [coeff_add]
      nth_rw 2 [h]
      exact (add_pos hs' ht').ne'
    rwa [this]
  · have hd := degree_lt_degree h
    rw [natDegree_add_eq_left_of_degree_lt hd, leadingCoeff_add_of_degree_lt' hd]
    exact ⟨hs, hs'⟩

lemma posEven_sum {n : ℕ} (p : Fin n → K) (g : Fin n → K[X]) (hp : ∀ i, 0 ≤ p i) :
    PosEven (∑ i, C (p i) * g i ^ 2) := by
  refine Finset.sum_induction _ PosEven (fun _ _ => PosEven.add) (Or.inl rfl) fun i _ => ?_
  by_cases h : p i = 0 ∨ g i = 0
  · left
    rcases h with h | h <;> simp [h]
  · push Not at h
    right
    rw [natDegree_C_mul h.1, natDegree_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
    have := (hp i).lt_of_ne' h.1
    have := leadingCoeff_ne_zero.2 h.2
    exact ⟨even_two_mul _, by positivity⟩

/-- There is no `-1 = ∑ pᵢ gᵢ² + f h` in `K[X]` for irreducible `f` of odd degree: such an equation
gives another one for an irreducible factor of `h` of a smaller odd degree. -/
lemma no_representation (d : ℕ) : ∀ f : K[X], Irreducible f → f.natDegree = d → Odd d →
    ∀ (n : ℕ) (p : Fin n → K) (g : Fin n → K[X]) (h : K[X]), (∀ i, 0 ≤ p i) →
      -1 ≠ ∑ i, C (p i) * g i ^ 2 + f * h := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro f hf hd hodd n p g₀ h₀ hp heq₀
  -- Polynomials of degree less than that of `f`.
  set g : Fin n → K[X] := fun i => g₀ i % f with hg
  obtain ⟨h, heq⟩ : ∃ h, -1 = ∑ i, C (p i) * g i ^ 2 + f * h := by
    have : f ∣ ∑ i, C (p i) * g₀ i ^ 2 - ∑ i, C (p i) * g i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      refine Dvd.dvd.mul_left ?_ _
      rw [sq_sub_sq]
      refine Dvd.dvd.mul_left ⟨g₀ i / f, ?_⟩ _
      rw [sub_eq_iff_eq_add]
      exact (EuclideanDomain.div_add_mod (g₀ i) f).symm
    obtain ⟨k, hk⟩ := this
    exact ⟨h₀ + k, by rw [heq₀]; linear_combination hk⟩
  set s := ∑ i, C (p i) * g i ^ 2 with hs
  have hdeg : s.natDegree ≤ 2 * d - 2 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have : (g i).natDegree < d := by
      rw [← hd]
      exact natDegree_mod_lt _ (by rw [hd]; rintro rfl; simp at hodd)
    omega
  have hfh : f * h = -1 - s := by rw [heq]; ring
  rcases posEven_sum p g hp with h0 | ⟨heven, hlead⟩
  · -- `f` would divide `1`.
    rw [← hs] at h0
    exact hf.not_isUnit (isUnit_iff_dvd_one.2 ⟨-h, by linear_combination hfh - h0⟩)
  rw [← hs] at heven hlead
  by_cases hs0 : s.natDegree = 0
  · -- Then `h = 0` and `-1 = s > 0`.
    have hh : h = 0 := by
      by_contra hh
      have h1 := congrArg natDegree hfh
      rw [natDegree_mul hf.ne_zero hh] at h1
      have h2 : (-1 - s).natDegree ≤ 0 :=
        (natDegree_sub_le _ _).trans (by simp [hs0])
      have := hf.natDegree_pos
      omega
    rw [hh, mul_zero] at hfh
    have : s = -1 := by linear_combination hfh
    rw [this] at hlead
    simp at hlead
    linarith
  · have hdfh : (f * h).natDegree = s.natDegree := by
      rw [hfh, natDegree_sub_eq_right_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero hs0)]
    have hh : h ≠ 0 := by rintro rfl; simp at hdfh; exact hs0 hdfh.symm
    rw [natDegree_mul hf.ne_zero hh, hd] at hdfh
    have hoddh : Odd h.natDegree := by
      rw [← hdfh] at heven
      exact (Nat.even_add'.1 heven).1 hodd
    obtain ⟨f₁, hf₁, ⟨k, rfl⟩, hodd₁⟩ := exists_irreducible_factor_odd _ h rfl hoddh
    have := natDegree_mul hf₁.ne_zero (right_ne_zero_of_mul hh)
    exact ih f₁.natDegree (by have := hodd.pos; omega) f₁ hf₁ rfl hodd₁ n p g (f * k) hp
      (by rw [heq]; ring)

/-- Part (b). -/
theorem extends_odd {f : K[X]} [hf : Fact (Irreducible f)] (hodd : Odd f.natDegree) :
    OrderExtends K (AdjoinRoot f) := by
  rw [orderExtends_iff]
  rintro ⟨n, p, z, hp, h⟩
  choose g hg using fun i => AdjoinRoot.mk_surjective (z i)
  have : AdjoinRoot.mk f (-1 - ∑ i, C (p i) * g i ^ 2) = 0 := by
    simp only [map_sub, map_neg, map_one, map_sum, map_mul, map_pow, hg]
    exact sub_eq_zero.2 h
  obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_zero.1 this
  exact no_representation _ f hf.out rfl hodd n p g k hp (by linear_combination hk)

/-- logic.real.odd-degree.proof. The order of `K` extends (a) to `K(√a)` for `a > 0`, (b) to
`K[X]/(f)` for irreducible `f` of odd degree. -/
theorem oddDegree (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ a : K, 0 < a → ∀ (E : Type*) [Field E] [Algebra K E] (s : E), s ^ 2 = algebraMap K E a →
      OrderExtends K K⟮s⟯) ∧
    ∀ (f : K[X]) [Fact (Irreducible f)], Odd f.natDegree → OrderExtends K (AdjoinRoot f) :=
  ⟨fun _ ha _ _ _ _ hs => extends_sqrt ha hs, fun _ _ hodd => extends_odd hodd⟩

end Arche.Lessons.RealClosed.OddDegree
