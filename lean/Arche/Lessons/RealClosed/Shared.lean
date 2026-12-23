import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! # Definitions for the cluster logic-real

An order of a field `K` is a `LinearOrder K` with `IsStrictOrderedRing K`. A field may carry many
orders, so where the order is not given it is bound by a quantifier. -/

open Polynomial IntermediateField
namespace Arche.Lessons.RealClosed.Shared

/-- A *cone* of a field: closed under addition and multiplication, contains the squares, not `-1`. -/
structure IsCone {K : Type*} [Field K] (P : Set K) : Prop where
  add : ∀ {a b}, a ∈ P → b ∈ P → a + b ∈ P
  mul : ∀ {a b}, a ∈ P → b ∈ P → a * b ∈ P
  sq : ∀ a, a ^ 2 ∈ P
  neg_one : (-1 : K) ∉ P

/-- The order of `K` extends to the field `L`. -/
def OrderExtends (K L : Type*) [Field K] [LinearOrder K] [Field L] [Algebra K L] : Prop :=
  ∃ _ : LinearOrder L, IsStrictOrderedRing L ∧
    ∀ x y : K, algebraMap K L x ≤ algebraMap K L y ↔ x ≤ y

/-- `x` is a sum `∑ pᵢ zᵢ²` with `pᵢ ∈ K`, `pᵢ ≥ 0` and `zᵢ ∈ L`. -/
def IsWeightedSum (K : Type*) {L : Type*} [Field K] [LinearOrder K] [CommRing L] [Algebra K L]
    (x : L) : Prop :=
  ∃ (n : ℕ) (p : Fin n → K) (z : Fin n → L), (∀ i, 0 ≤ p i) ∧
    x = ∑ i, algebraMap K L (p i) * z i ^ 2

/-- A polynomial of odd degree has an irreducible factor of odd degree. -/
lemma exists_irreducible_factor_odd {K : Type*} [Field K] (n : ℕ) :
    ∀ h : K[X], h.natDegree = n → Odd n → ∃ p, Irreducible p ∧ p ∣ h ∧ Odd p.natDegree := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h hn hodd
    have h0 : h ≠ 0 := by rintro rfl; simp at hn; subst hn; simp at hodd
    have hu : ¬ IsUnit h := fun hu => by
      rw [natDegree_eq_zero_of_isUnit hu] at hn; subst hn; simp at hodd
    obtain ⟨p, hp, q, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    by_cases hpo : Odd p.natDegree
    · exact ⟨p, hp, dvd_mul_right _ _, hpo⟩
    · rw [natDegree_mul hp.ne_zero (right_ne_zero_of_mul h0)] at hn
      have hpos := hp.natDegree_pos
      obtain ⟨r, hr, hrq, hro⟩ := ih q.natDegree (by omega) q rfl (by
        rw [← hn] at hodd
        exact (Nat.odd_add'.1 hodd).2 (Nat.not_odd_iff_even.1 hpo))
      exact ⟨r, hr, hrq.mul_left p, hro⟩

section Ordered
variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The two assumptions of `logic.real.adjoin-i`: each positive element is a square, and each
polynomial of odd degree has a root. -/
structure SquaresAndOddRoots : Prop where
  square : ∀ a : R, 0 < a → ∃ b, b ^ 2 = a
  root : ∀ f : R[X], Odd f.natDegree → ∃ x, f.eval x = 0

variable {R}

lemma SquaresAndOddRoots.exists_sqrt (h : SquaresAndOddRoots R) {a : R} (ha : 0 ≤ a) :
    ∃ b, 0 ≤ b ∧ b ^ 2 = a := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨b, hb⟩ := h.square a ha
    exact ⟨|b|, abs_nonneg b, by rw [sq_abs, hb]⟩

/-- For ordered fields this is Mathlib's class of real closed fields. -/
lemma squaresAndOddRoots_iff_isRealClosed : SquaresAndOddRoots R ↔ IsRealClosed R := by
  constructor
  · intro h
    refine .of_linearOrderedField (fun {x} hx => ?_) fun {f} hf => h.root f hf
    obtain ⟨b, -, hb⟩ := h.exists_sqrt hx
    exact ⟨b, by rw [← hb, sq]⟩
  · intro h
    refine ⟨fun a ha => ?_, fun f hf => IsRealClosed.exists_isRoot_of_odd_natDegree hf⟩
    obtain ⟨b, hb⟩ := IsRealClosed.nonneg_iff_isSquare.1 ha.le
    exact ⟨b, by rw [hb, sq]⟩

/-! ### Large values -/

/-- For `|x| ≥ 1 + ∑ |aⱼ| / |c|` the highest term `c xⁿ` is larger than the sum of the others. -/
lemma exists_forall_abs_sub_lt {f : R[X]} (hf : f ≠ 0) :
    ∃ M : R, 1 ≤ M ∧ ∀ x, M ≤ |x| →
      |f.eval x - f.leadingCoeff * x ^ f.natDegree| < |f.leadingCoeff * x ^ f.natDegree| := by
  have hc : 0 < |f.leadingCoeff| := abs_pos.2 (leadingCoeff_ne_zero.2 hf)
  set S := ∑ j ∈ Finset.range f.natDegree, |f.coeff j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + S / |f.leadingCoeff|, le_add_of_nonneg_right (by positivity), fun x hx => ?_⟩
  have hx1 : 1 ≤ |x| := (le_add_of_nonneg_right (by positivity)).trans hx
  have hsum : f.eval x - f.leadingCoeff * x ^ f.natDegree =
      ∑ j ∈ Finset.range f.natDegree, f.coeff j * x ^ j := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]; ring
  rw [hsum, abs_mul, abs_pow]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [h0]; simpa using hf
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  calc |∑ j ∈ Finset.range f.natDegree, f.coeff j * x ^ j|
      ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| * |x| ^ n := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [abs_mul, abs_pow]
        have : j ≤ n := by have := Finset.mem_range.1 hj; omega
        gcongr
    _ = S * |x| ^ n := by rw [hS, Finset.sum_mul]
    _ < (|f.leadingCoeff| * |x|) * |x| ^ n := by
        have : S < |f.leadingCoeff| * |x| := by
          have h1 := mul_le_mul_of_nonneg_left hx hc.le
          have h2 : |f.leadingCoeff| * (1 + S / |f.leadingCoeff|) = |f.leadingCoeff| + S := by
            field_simp
          linarith
        gcongr
    _ = |f.leadingCoeff| * |x| ^ f.natDegree := by rw [hn, pow_succ']; ring

/-- For large `|x|` a polynomial has the sign of its highest term. -/
lemma exists_forall_sign_eval {f : R[X]} (hf : f ≠ 0) :
    ∃ M : R, 1 ≤ M ∧ ∀ x, M ≤ |x| →
      SignType.sign (f.eval x) = SignType.sign (f.leadingCoeff * x ^ f.natDegree) := by
  obtain ⟨M, h1, hM⟩ := exists_forall_abs_sub_lt hf
  refine ⟨M, h1, fun x hx => ?_⟩
  have h := hM x hx
  rcases lt_trichotomy (f.leadingCoeff * x ^ f.natDegree) 0 with h0 | h0 | h0
  · rw [abs_of_neg h0, abs_lt] at h
    rw [sign_neg h0, sign_neg (by linarith)]
  · rw [h0, abs_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos h0, abs_lt] at h
    rw [sign_pos h0, sign_pos (by linarith)]

lemma irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : R[X]) := by
  have hd : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
  refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have := isRoot_of_mem_roots hx
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at this
  nlinarith [sq_nonneg x]

instance : Fact (Irreducible (X ^ 2 + 1 : R[X])) := ⟨irreducible_X_sq_add_one⟩

variable (R) in
/-- A concrete model of the field `R(i)`. -/
abbrev WithI : Type _ := AdjoinRoot (X ^ 2 + 1 : R[X])

/-- The element `i` of `R(i)`. -/
noncomputable def WithI.i : WithI R := AdjoinRoot.root _

lemma WithI.i_sq : (WithI.i : WithI R) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : R[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

lemma WithI.adjoin_i : R⟮(WithI.i : WithI R)⟯ = ⊤ := by
  have h := AdjoinRoot.adjoinRoot_eq_top (f := (X ^ 2 + 1 : R[X]))
  rw [eq_top_iff]
  intro x _
  exact algebra_adjoin_le_adjoin R _ (h ▸ Algebra.mem_top : x ∈ _)

/-! ### Any field `C = R(i)` -/

variable {C : Type*} [Field C] [Algebra R C] {i : C}

lemma not_exists_sq (x : R) : x ^ 2 ≠ -1 := by nlinarith [sq_nonneg x]

/-- Every element of `R(i)` is `a + b i`. -/
lemma exists_eq_add_mul (hi : i ^ 2 = -1) (hC : R⟮i⟯ = ⊤) (z : C) :
    ∃ a b : R, z = algebraMap R C a + algebraMap R C b * i := by
  have hz : z ∈ R⟮i⟯ := hC ▸ mem_top
  induction hz using adjoin_induction with
  | mem x hx => exact ⟨0, 1, by simpa using hx⟩
  | algebraMap x => exact ⟨x, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    simp only [map_add, map_sub, map_mul]
    linear_combination (algebraMap R C b * algebraMap R C d) * hi
  | inv x _ hx =>
    obtain ⟨a, b, rfl⟩ := hx
    by_cases h : a ^ 2 + b ^ 2 = 0
    · have ha : a = 0 := by
        have : a ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg b]) (sq_nonneg a)
        simpa using this
      have hb : b = 0 := by simpa [ha] using h
      exact ⟨0, 0, by simp [ha, hb]⟩
    · refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
      have h' : (algebraMap R C a) ^ 2 + (algebraMap R C b) ^ 2 ≠ 0 := by
        rw [← map_pow, ← map_pow, ← map_add]
        exact (_root_.map_ne_zero _).2 h
      refine inv_eq_of_mul_eq_one_right ?_
      simp only [map_div₀, map_add, map_pow, map_neg]
      field_simp
      linear_combination (- algebraMap R C b ^ 2) * hi

/-- Every element of `R(i)` is a square: for `s² = a² + b²`, `x² = (s+a)/2` and `y² = (s-a)/2` one has
`(x ± iy)² = a + bi` for one of the signs. -/
lemma isSquare_withI (h : SquaresAndOddRoots R) (hi : i ^ 2 = -1) (hC : R⟮i⟯ = ⊤) (z : C) :
    ∃ w : C, w ^ 2 = z := by
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul hi hC z
  obtain ⟨s, hs, hsq⟩ := h.exists_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)
  have hsa : |a| ≤ s := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hs
  obtain ⟨x, -, hx⟩ := h.exists_sqrt (a := (s + a) / 2) (by linarith [neg_abs_le a])
  obtain ⟨y, -, hy⟩ := h.exists_sqrt (a := (s - a) / 2) (by linarith [le_abs_self a])
  have h1 : x ^ 2 - y ^ 2 = a := by rw [hx, hy]; ring
  have h2 : (2 * x * y) ^ 2 = b ^ 2 := by
    calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = b ^ 2 := by rw [hx, hy]; linear_combination hsq
  have h1' := congrArg (algebraMap R C) h1
  simp only [map_sub, map_pow] at h1'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h2 | h2 <;>
    have h2' := congrArg (algebraMap R C) h2 <;> simp only [map_mul, map_ofNat, map_neg] at h2'
  · refine ⟨algebraMap R C x + algebraMap R C y * i, ?_⟩
    linear_combination h1' + i * h2' + algebraMap R C y ^ 2 * hi
  · refine ⟨algebraMap R C x - algebraMap R C y * i, ?_⟩
    linear_combination h1' - i * h2' + algebraMap R C y ^ 2 * hi

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma finiteDimensional_withI (hi : i ^ 2 = -1) (hC : R⟮i⟯ = ⊤) : FiniteDimensional R C := by
  have hint : IsIntegral R i := ⟨X ^ 2 + 1, by monicity!, by simp [hi]⟩
  have : FiniteDimensional R R⟮i⟯ := adjoin.finiteDimensional hint
  rw [hC] at this
  exact .equiv (topEquiv (F := R) (E := C)).toLinearEquiv

end Ordered

/-- In a field of characteristic not `2` in which every element is a square, each polynomial of degree
`2` has a root. -/
lemma exists_root_of_natDegree_eq_two {C : Type*} [Field C] (h2 : (2 : C) ≠ 0)
    (hsq : ∀ z : C, ∃ w, w ^ 2 = z) {q : C[X]} (hq : q.natDegree = 2) : ∃ x, q.eval x = 0 := by
  have : NeZero (2 : C) := ⟨h2⟩
  have hlc : q.coeff 2 ≠ 0 := by
    rw [← hq]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hq)
  obtain ⟨w, hw⟩ := hsq (discrim (q.coeff 2) (q.coeff 1) (q.coeff 0))
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hlc ⟨w, by rw [← hw, sq]⟩
  refine ⟨x, ?_⟩
  rw [eval_eq_sum_range, hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination hx

end Arche.Lessons.RealClosed.Shared
