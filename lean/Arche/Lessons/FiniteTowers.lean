import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card

/-! Roman IV 11.18–20. Work inside one algebraic closure, with positive
degrees and zero-based sequence indices. The formal fixed set at d = 0
is all of Ω. No size, degree or capture assertion uses d = 0. -/

noncomputable section
namespace Arche.FiniteTowers
open IntermediateField Module Polynomial

variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω]

/-- Fixed points of d iterations of q-Frobenius. -/
def K (d : ℕ) : IntermediateField F Ω where
  toSubalgebra := ((FiniteField.frobeniusAlgHom F Ω) ^ d).equalizer (AlgHom.id F Ω)
  inv_mem' x hx := by
    let f := (FiniteField.frobeniusAlgHom F Ω) ^ d
    change f x = x at hx
    change f x⁻¹ = x⁻¹
    rw [map_inv₀, hx]

theorem fixed {d : ℕ} {x : Ω} : x ∈ K F Ω d ↔ x ^ (Fintype.card F ^ d) = x := by
  change (FiniteField.frobeniusAlgHom F Ω ^ d) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

variable [IsAlgClosure F Ω]

/-- Count the distinct roots in Ω. The separability lemma uses derivative −1. -/
theorem stageCard {d : ℕ} (hd : 0 < d) :
    Nat.card (K F Ω d) = Fintype.card F ^ d := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  let q := Fintype.card F
  let f : F[X] := X ^ q ^ d - X
  have hq : 1 < q ^ d := Nat.one_lt_pow hd.ne' Fintype.one_lt_card
  have hn : f ≠ 0 := X_pow_sub_X_ne_zero hq
  have hroots : (K F Ω d : Set Ω) = f.rootSet Ω := by
    ext x
    rw [mem_rootSet_of_ne hn]
    change x ∈ K F Ω d ↔ _
    rw [fixed]
    simp only [f, q, map_sub, map_pow, aeval_X, sub_eq_zero]
  obtain ⟨p, hp, n, _, hcard⟩ := FiniteField.card' F
  have hchar : p ∣ Fintype.card F := hcard.symm ▸ dvd_pow (dvd_refl p) n.pos.ne'
  have sep : f.Separable := galois_poly_separable p _ (dvd_pow hchar hd.ne')
  change Nat.card (K F Ω d : Set Ω) = _
  rw [hroots, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)]
  exact natDegree_X_pow_sub_X hq

theorem finiteStage {d : ℕ} (hd : 0 < d) : Finite (K F Ω d) :=
  Nat.finite_of_card_ne_zero ((stageCard F Ω hd).trans_ne (pow_ne_zero _ Fintype.card_pos.ne'))

/-- Identify even a subfield not initially given as an F-algebra. -/
theorem uniqueSubfield {d : ℕ} (hd : 0 < d)
    (E : Subfield Ω) (h : Nat.card E = Fintype.card F ^ d) : E = (K F Ω d).toSubfield := by
  let : Finite E := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ Fintype.card_pos.ne'))
  let : Fintype E := Fintype.ofFinite _
  have sub : (E : Set Ω) ⊆ (K F Ω d : Set Ω) := by
    intro x hx
    apply (fixed F Ω).mpr
    rw [← h, ← Fintype.card_eq_nat_card]
    exact congrArg (fun z : E ↦ (z : Ω)) (FiniteField.pow_card (⟨x, hx⟩ : E))
  have := finiteStage F Ω hd
  apply SetLike.coe_injective
  exact Set.eq_of_subset_of_ncard_le sub ((stageCard F Ω hd).trans h.symm).le

theorem stageDegree {d : ℕ} (hd : 0 < d) : finrank F (K F Ω d) = d := by
  let := finiteStage F Ω hd
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := F))
  have h := stageCard F Ω hd
  rw [Module.natCard_eq_pow_finrank (K := F), ← Fintype.card_eq_nat_card] at h
  exact h

omit [IsAlgClosure F Ω] in
/-- Repeating the block of length d fixes the same element. -/
theorem repeatBlock {d m : ℕ} (h : d ∣ m) : K F Ω d ≤ K F Ω m := by
  obtain ⟨r, rfl⟩ := h
  intro x hx
  rw [fixed] at hx ⊢
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

/-- The tower law supplies necessity. Iteration supplies sufficiency. -/
theorem inclusionTest {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    K F Ω d ≤ K F Ω m ↔ d ∣ m := by
  refine ⟨fun h ↦ ?_, repeatBlock F Ω⟩
  have hdeg := finrank_dvd_of_le_right h
  rwa [stageDegree F Ω hd, stageDegree F Ω hm] at hdeg

/-- The ordinary set union, with no field structure assumed. -/
def stages (a : ℕ → ℕ) : Set Ω := {x | ∃ i, x ∈ K F Ω (a i)}

variable (a : ℕ → ℕ) (ha : ∀ i, 0 < a i)

include ha in
/-- fld.finite.union-field.proof, together and field closure in the indicated stages. -/
theorem unionField (h : ∀ i j, ∃ k, a i ∣ a k ∧ a j ∣ a k) :
    ∃ U : IntermediateField F Ω, ∀ x : Ω, x ∈ U ↔ ∃ i, x ∈ K F Ω (a i) := by
  have together (x y : Ω) (hx : x ∈ stages F Ω a) (hy : y ∈ stages F Ω a) :
      ∃ k, x ∈ K F Ω (a k) ∧ y ∈ K F Ω (a k) := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    obtain ⟨k, hik, hjk⟩ := h i j
    exact ⟨k, (inclusionTest F Ω (ha i) (ha k)).mpr hik hi,
      (inclusionTest F Ω (ha j) (ha k)).mpr hjk hj⟩
  let U : Subfield Ω :=
    { carrier := stages F Ω a
      neg_mem' := by
        rintro x ⟨i, hi⟩
        exact ⟨i, neg_mem hi⟩
      zero_mem' := ⟨0, zero_mem _⟩
      one_mem' := ⟨0, one_mem _⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨k, h1, h2⟩ := together x y hx hy
        exact ⟨k, add_mem h1 h2⟩
      mul_mem' := by
        intro x y hx hy
        obtain ⟨k, h1, h2⟩ := together x y hx hy
        exact ⟨k, mul_mem h1 h2⟩
      inv_mem' := by
        rintro x ⟨i, hi⟩
        exact ⟨i, inv_mem hi⟩ }
  have constants (x : F) : algebraMap F Ω x ∈ U := ⟨0, (K F Ω (a 0)).algebraMap_mem x⟩
  exact ⟨U.toIntermediateField constants, fun _ ↦ Iff.rfl⟩

/-- Every element of Ω lies in its own finite simple extension. -/
theorem locate (x : Ω) :
    ∃ d : ℕ, 0 < d ∧ F⟮x⟯ = K F Ω d := by
  let d := finrank F F⟮x⟯
  have hd : 0 < d := Module.finrank_pos
  refine ⟨d, hd, IntermediateField.toSubfield_injective (uniqueSubfield F Ω hd _ ?_)⟩
  change Nat.card F⟮x⟯ = _
  rw [Module.natCard_eq_pow_finrank (K := F), Fintype.card_eq_nat_card]

/-- Transfer a generator to Ω along the actual inclusion. -/
theorem generator {d : ℕ} (hd : 0 < d) : ∃ z : Ω, F⟮z⟯ = K F Ω d := by
  have := finiteStage F Ω hd
  obtain ⟨z, hz⟩ := Field.exists_primitive_element_of_finite_top F (K F Ω d)
  exact ⟨z, by rw [← lift_adjoin_simple, hz, lift_top]⟩

include ha in
theorem captured {d : ℕ} (hd : 0 < d) :
    (K F Ω d : Set Ω) ⊆ stages F Ω a ↔ ∃ i, d ∣ a i := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := generator F Ω hd
    have hz' : z ∈ K F Ω d := hz ▸ mem_adjoin_simple_self F z
    obtain ⟨i, hi⟩ := h hz'
    exact ⟨i, (inclusionTest F Ω hd (ha i)).mp (hz ▸ adjoin_simple_le_iff.mpr hi)⟩
  · rintro ⟨i, hi⟩ x hx
    exact ⟨i, (inclusionTest F Ω hd (ha i)).mpr hi hx⟩

include ha in
theorem repair : stages F Ω a = Set.univ ↔ ∀ d : ℕ, 0 < d → ∃ i, d ∣ a i := by
  constructor
  · intro h d hd
    apply (captured F Ω a ha hd).mp
    rw [h]
    exact Set.subset_univ _
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨d, hd, hx⟩ := locate F Ω x
    exact (captured F Ω a ha hd).mpr (h d hd) (hx ▸ mem_adjoin_simple_self F x)

/-- Exercise 11.18 must start with degree one. -/
theorem noOrderOne (E : Type*) [Field E] : Nat.card E ≠ 1 := by
  intro h
  have := Nat.finite_of_card_ne_zero (h.trans_ne one_ne_zero)
  exact (Finite.one_lt_card (α := E)).ne h.symm

theorem allPositive : stages F Ω Nat.succ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨d, hd, hx⟩ := locate F Ω x
  exact ⟨d.pred, by rw [Nat.succ_pred_eq_of_pos hd, ← hx]; exact mem_adjoin_simple_self F x⟩

theorem positiveDirected (i j : ℕ) :
    ∃ k : ℕ, i.succ ∣ k.succ ∧ j.succ ∣ k.succ := by
  refine ⟨(i.succ * j.succ).pred, ?_⟩
  rw [Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j))]
  exact ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩

/-- A linear polynomial already splits over F. Its splitting field cannot
have degree 2 just because its coefficients lie in K(2). -/
theorem linearCounterexample :
    Irreducible (X : F[X]) ∧ (X : F[X]).natDegree = 1 ∧
    IsSplittingField F F (X : F[X]) ∧ ¬ IsSplittingField F (K F Ω 2) (X : F[X]) := by
  have self : IsSplittingField F F (X : F[X]) := by
    refine ⟨by rw [map_X]; exact Splits.X, Algebra.eq_top_iff.mpr fun x ↦ ?_⟩
    exact Subalgebra.algebraMap_mem _ x
  refine ⟨irreducible_X, natDegree_X, self, fun h ↦ ?_⟩
  let e := (IsSplittingField.algEquiv (K F Ω 2) (X : F[X])).trans
    (IsSplittingField.algEquiv F (X : F[X])).symm
  have he := e.toLinearEquiv.finrank_eq
  rw [stageDegree F Ω (by decide : 0 < 2), finrank_self] at he
  exact (by decide : (2 : ℕ) ≠ 1) he

theorem powerDirected (b i j : ℕ) : ∃ k : ℕ, b ^ i ∣ b ^ k ∧ b ^ j ∣ b ^ k :=
  ⟨max i j, pow_dvd_pow _ (le_max_left _ _), pow_dvd_pow _ (le_max_right _ _)⟩

theorem missingCubic :
    StrictMono (fun i : ℕ ↦ (2:ℕ) ^ i) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (2:ℕ) ^ i ∣ 2 ^ k ∧ (2:ℕ) ^ j ∣ 2 ^ k) ∧
    (∃ z : Ω, F⟮z⟯ = K F Ω 3 ∧ z ∉ stages F Ω (fun i ↦ 2 ^ i)) ∧
    stages F Ω (fun i ↦ 2 ^ i) ≠ Set.univ := by
  obtain ⟨z, hz⟩ := generator F Ω (by decide : 0 < 3)
  have miss : z ∉ stages F Ω (fun i ↦ 2 ^ i) := by
    rintro ⟨i, hi⟩
    have h : K F Ω 3 ≤ K F Ω (2 ^ i) := by
      rw [← hz, adjoin_simple_le_iff]
      exact hi
    have hd := (inclusionTest F Ω (by decide) (pow_pos (by decide) i)).mp h
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  exact ⟨pow_right_strictMono₀ (by decide), powerDirected 2, ⟨z, hz, miss⟩,
    fun eq ↦ miss (eq.symm ▸ Set.mem_univ z)⟩

theorem eight (hq : Fintype.card F = 2) :
    Nat.card (K F Ω 3) = 8 ∧ ¬ (K F Ω 3 : Set Ω) ⊆ stages F Ω (fun i ↦ 2 ^ i) := by
  obtain ⟨z, hz, miss⟩ := (missingCubic F Ω).2.2.1
  exact ⟨by rw [stageCard F Ω (by decide), hq]; decide,
    fun sub ↦ miss (sub (hz ▸ mem_adjoin_simple_self F z))⟩

theorem firstSizes (hq : Fintype.card F = 2) :
    Nat.card (K F Ω 1) = 2 ∧ Nat.card (K F Ω 2) = 4 ∧
    Nat.card (K F Ω 4) = 16 ∧ Nat.card (K F Ω 8) = 256 := by
  simp only [stageCard F Ω (by decide : 0 < 1), stageCard F Ω (by decide : 0 < 2),
    stageCard F Ω (by decide : 0 < 4), stageCard F Ω (by decide : 0 < 8), hq]
  decide

theorem largerDegree :
    Nat.factorial 3 < 8 ∧ ¬ K F Ω (Nat.factorial 3) ≤ K F Ω 8 := by
  rw [inclusionTest F Ω (Nat.factorial_pos _) (by decide)]
  decide

/-- x.fld.finite.directed-union.closure.solution, test, size and never via the cubic. -/
theorem factorialStages :
    (∀ n m : ℕ, 0 < m → (K F Ω n.factorial ≤ K F Ω m ↔ n.factorial ∣ m)) ∧
    (Nat.factorial 3 < 8 ∧ ¬ Nat.factorial 3 ∣ 8 ∧ ¬ K F Ω (Nat.factorial 3) ≤ K F Ω 8) ∧
    (∀ i : ℕ, 0 < (2:ℕ)^i) ∧ StrictMono (fun i : ℕ ↦ (2:ℕ)^i) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (2:ℕ)^i ∣ 2^k ∧ (2:ℕ)^j ∣ 2^k) ∧
    (∀ n : ℕ, ∃ i : ℕ, n.factorial < 2^i) ∧
    (∃ z : Ω, F⟮z⟯ = K F Ω 3 ∧ (∀ i : ℕ, z ∉ K F Ω (2^i)) ∧
      ∀ n : ℕ, 3 ≤ n → z ∈ K F Ω n.factorial) ∧
    (∀ n i : ℕ, 3 ≤ n → ¬ K F Ω n.factorial ≤ K F Ω (2^i)) := by
  obtain ⟨lt, outside⟩ := largerDegree F Ω
  obtain ⟨mono, directed, ⟨z, hz, miss⟩, _⟩ := missingCubic F Ω
  have absent (i : ℕ) : z ∉ K F Ω (2^i) := fun hi ↦ miss ⟨i, hi⟩
  have present (n : ℕ) (hn : 3 ≤ n) : z ∈ K F Ω n.factorial := by
    have sub := (inclusionTest F Ω (by decide : 0 < 3) (Nat.factorial_pos n)).mpr
      (Nat.dvd_factorial (by decide) hn)
    exact sub (hz ▸ mem_adjoin_simple_self F z)
  exact ⟨fun n _ hm ↦ inclusionTest F Ω (Nat.factorial_pos n) hm,
    ⟨lt, by decide, outside⟩, fun i ↦ pow_pos (by decide) i, mono, directed,
    fun n ↦ ⟨n.factorial, n.factorial.lt_two_pow_self⟩, ⟨z, hz, absent, present⟩,
    fun n i hn sub ↦ absent i (sub (present n hn))⟩

theorem factorials : stages F Ω Nat.factorial = Set.univ :=
  (repair F Ω _ Nat.factorial_pos).mpr fun d hd ↦ ⟨d, Nat.dvd_factorial hd le_rfl⟩

theorem shiftedFactorials :
    StrictMono (fun n : ℕ ↦ (n+1).factorial) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (i+1).factorial ∣ (k+1).factorial ∧
      (j+1).factorial ∣ (k+1).factorial) ∧
    stages F Ω (fun n ↦ (n+1).factorial) = Set.univ := by
  refine ⟨fun i j h ↦ (Nat.factorial_lt (Nat.succ_pos i)).mpr (Nat.succ_lt_succ h),
    fun i j ↦ ⟨max i j, Nat.factorial_dvd_factorial (Nat.succ_le_succ (le_max_left i j)),
      Nat.factorial_dvd_factorial (Nat.succ_le_succ (le_max_right i j))⟩, ?_⟩
  exact (repair F Ω _ (fun n ↦ Nat.factorial_pos _)).mpr fun d hd ↦
    ⟨d, Nat.dvd_factorial hd (Nat.le_succ d)⟩

theorem thirds {d : ℕ} (hd : 0 < d) :
    (K F Ω d : Set Ω) ⊆ stages F Ω (fun i ↦ 3 ^ i) ↔ ∃ j : ℕ, d = 3 ^ j := by
  rw [captured F Ω _ (fun i ↦ pow_pos (by decide) i) hd]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hi
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, dvd_refl _⟩

theorem practice :
    StrictMono (fun i : ℕ ↦ (3:ℕ) ^ i) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (3:ℕ) ^ i ∣ 3 ^ k ∧ (3:ℕ) ^ j ∣ 3 ^ k) ∧
    (K F Ω 3 : Set Ω) ⊆ stages F Ω (fun i ↦ 3 ^ i) ∧
    ¬ (K F Ω 2 : Set Ω) ⊆ stages F Ω (fun i ↦ 3 ^ i) := by
  refine ⟨pow_right_strictMono₀ (by decide), powerDirected 3,
    (thirds F Ω (by decide)).mpr ⟨1, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := (captured F Ω _ (fun i ↦ pow_pos (by decide) i) (by decide)).mp h
  exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hi)

/-- Exercise 11.20 in a common ambient field, with k starting at 1. -/
theorem commonMultiples {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsAlgClosure (K F Ω m) Ω ∧ IsAlgClosure (K F Ω n) Ω ∧
    stages F Ω (fun i ↦ i.succ * (m * n)) = Set.univ := by
  have cl (d : ℕ) : IsAlgClosure (K F Ω d) Ω :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) (K F Ω d)⟩
  refine ⟨cl m, cl n, (repair F Ω _ (fun i ↦ Nat.mul_pos i.succ_pos (Nat.mul_pos hm hn))).mpr ?_⟩
  intro d hd
  exact ⟨d.pred, by rw [Nat.succ_pred_eq_of_pos hd]; exact dvd_mul_right _ _⟩

end Arche.FiniteTowers
