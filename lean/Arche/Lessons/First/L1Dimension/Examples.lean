import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-!
# The shift, interpolation without a formula, and magic squares

Certificates of `lin.exchange.false-shift.witness`, `lin.exchange.eg-interpolation` and
`x.lin.exchange.magic.solution`.
-/

open Module Function

universe u

namespace Arche.Lessons.First.L1Dimension.Examples

/-! ### The shift -/

section Shift
variable (K : Type*) [Field K]

/-- `T (a₀, a₁, a₂, …) = (0, a₀, a₁, …)`. -/
noncomputable def T : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) := Finsupp.lmapDomain K K Nat.succ

/-- `S (a₀, a₁, a₂, …) = (a₁, a₂, …)`. -/
noncomputable def S : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) := Finsupp.lcomapDomain Nat.succ Nat.succ_injective

lemma T_zero (a : ℕ →₀ K) : T K a 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

lemma T_succ (a : ℕ →₀ K) (n : ℕ) : T K a (n + 1) = a n :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective _ _

lemma S_apply (a : ℕ →₀ K) (n : ℕ) : S K a n = a (n + 1) := rfl

lemma T_injective : Injective (T K) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  ext n
  rw [← T_succ, ha]; rfl

lemma one_not_image : Finsupp.single 0 1 ∉ LinearMap.range (T K) := by
  rintro ⟨a, ha⟩
  have := T_zero K a
  rw [ha] at this
  simp at this

/-- The two shifts, with every sentence of the witness about them. -/
lemma shifts : ∃ T S : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K),
    (∀ a, T a 0 = 0 ∧ ∀ n, T a (n + 1) = a n) ∧ (∀ a n, S a n = a (n + 1)) ∧
    Injective T ∧ Finsupp.single 0 1 ∉ LinearMap.range T ∧ ¬ Surjective T ∧
    Surjective S ∧ S (Finsupp.single 0 1) = 0 ∧ ¬ Injective S ∧
    S ∘ₗ T = LinearMap.id ∧ T ∘ₗ S ≠ LinearMap.id ∧
    Nonempty (LinearMap.range T ≃ₗ[K] (ℕ →₀ K)) ∧
    Nonempty (Basis ℕ K (ℕ →₀ K)) ∧ Nonempty (Basis ℕ K (LinearMap.range T)) ∧
    LinearMap.range T ≠ ⊤ := by
  have ne : LinearMap.range (T K) ≠ ⊤ := fun h => one_not_image K (h ▸ Submodule.mem_top)
  have s0 : S K (Finsupp.single 0 1) = 0 := by
    ext n
    simp [S_apply]
  have st : S K ∘ₗ T K = LinearMap.id := by
    refine LinearMap.ext fun a => Finsupp.ext fun n => ?_
    exact T_succ K a n
  have copy : (ℕ →₀ K) ≃ₗ[K] LinearMap.range (T K) := LinearEquiv.ofInjective _ (T_injective K)
  refine ⟨T K, S K, fun a => ⟨T_zero K a, T_succ K a⟩, S_apply K, T_injective K, one_not_image K,
    fun h => ne (LinearMap.range_eq_top.2 h), fun a => ⟨T K a, LinearMap.congr_fun st a⟩, s0,
    fun h => ?_, st, fun h => ?_, ⟨copy.symm⟩, ⟨Finsupp.basisSingleOne⟩,
    ⟨Finsupp.basisSingleOne.map copy⟩, ne⟩
  · have := h (s0.trans (map_zero (S K)).symm)
    simp at this
  · exact one_not_image K ⟨S K (Finsupp.single 0 1), LinearMap.congr_fun h _⟩

end Shift

/-- Certifies `lin.exchange.false-shift.witness`: over every field the claim of `lin.exchange.false-shift`
is false, with the shift of the finitely supported sequences as witness; the sentences on the shift the
other way and on the image; and that an infinite set keeps its size if one element is added. -/
theorem false_shift :
    (∀ (K : Type u) [Field K], ¬ ∀ (V : Type u) [AddCommGroup V] [Module K V] (T : V →ₗ[K] V),
      Injective T → Surjective T) ∧
    (∀ (K : Type*) [Field K], ∃ T S : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K),
      (∀ a, T a 0 = 0 ∧ ∀ n, T a (n + 1) = a n) ∧ (∀ a n, S a n = a (n + 1)) ∧
      Injective T ∧ Finsupp.single 0 1 ∉ LinearMap.range T ∧ ¬ Surjective T ∧
      Surjective S ∧ S (Finsupp.single 0 1) = 0 ∧ ¬ Injective S ∧
      S ∘ₗ T = LinearMap.id ∧ T ∘ₗ S ≠ LinearMap.id ∧
      Nonempty (LinearMap.range T ≃ₗ[K] (ℕ →₀ K)) ∧
      Nonempty (Basis ℕ K (ℕ →₀ K)) ∧ Nonempty (Basis ℕ K (LinearMap.range T)) ∧
      LinearMap.range T ≠ ⊤) ∧
    (∀ X : Type*, Infinite X → Nonempty (Option X ≃ X)) := by
  refine ⟨fun K _ h => ?_, fun K _ => shifts K, fun X _ => ?_⟩
  · obtain ⟨T, _, _, _, inj, _, no, _⟩ := shifts K
    exact no (h _ T inj)
  · exact Cardinal.eq.1 (by rw [Cardinal.mk_option, Cardinal.add_one_eq (Cardinal.aleph0_le_mk X)])

/-! ### Interpolation without a formula -/

/-- Certifies `lin.exchange.eg-interpolation`. `Polynomial.degreeLT K n` is the space `P` of the
polynomials of degree less than `n`, with zero. -/
theorem interpolation {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) (ha : Injective a) :
    (∃ b : Basis (Fin n) K (Polynomial.degreeLT K n), ∀ i, (b i : Polynomial K) = Polynomial.X ^ (i : ℕ)) ∧
    finrank K (Polynomial.degreeLT K n) = n ∧
    (∃ T : Polynomial.degreeLT K n →ₗ[K] (Fin n → K),
      (∀ p i, T p i = (p : Polynomial K).eval (a i)) ∧ Injective T ∧ Surjective T) ∧
    (∀ y : Fin n → K, ∃! p : Polynomial K, p.degree < n ∧ ∀ i, p.eval (a i) = y i) := by
  classical
  let b := Polynomial.degreeLT.basis K n
  have dim : finrank K (Polynomial.degreeLT K n) = n := by simpa using finrank_eq_card_basis b
  have : FiniteDimensional K (Polynomial.degreeLT K n) := Module.Finite.of_basis b
  -- the map
  let T : Polynomial.degreeLT K n →ₗ[K] (Fin n → K) :=
    { toFun := fun p i => (p : Polynomial K).eval (a i)
      map_add' := fun p q => by ext i; simp
      map_smul' := fun r p => by ext i; simp }
  -- injective, by the number of roots
  have inj : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun p hp => ?_
    by_contra hne
    have h0 : (p : Polynomial K) ≠ 0 := fun h => hne (Subtype.ext h)
    have roots : Finset.univ.image a ⊆ (p : Polynomial K).roots.toFinset := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots h0).2 (congr_fun hp i))
    have many : n ≤ (p : Polynomial K).roots.card := by
      calc n = (Finset.univ.image a).card := by simp [Finset.card_image_of_injective _ ha]
        _ ≤ _ := (Finset.card_le_card roots).trans (Multiset.toFinset_card_le _)
    have few := Polynomial.card_roots h0
    have deg := Polynomial.mem_degreeLT.1 p.2
    have : (n : WithBot ℕ) ≤ (p : Polynomial K).degree := le_trans (by exact_mod_cast many) few
    exact absurd deg this.not_gt
  -- therefore surjective, since the dimensions agree
  have sur : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).1 inj
  refine ⟨⟨b, fun i => by simp [b]⟩, dim, ⟨T, fun _ _ => rfl, inj, sur⟩, fun y => ?_⟩
  obtain ⟨p, hp⟩ := sur y
  refine ⟨p, ⟨Polynomial.mem_degreeLT.1 p.2, fun i => congr_fun hp i⟩, ?_⟩
  rintro q ⟨hq, hy⟩
  have : (⟨q, Polynomial.mem_degreeLT.2 hq⟩ : Polynomial.degreeLT K n) = p :=
    inj (by rw [hp]; exact funext hy)
  exact congr_arg Subtype.val this

/-! ### Magic squares -/

/-- All eight lines of the square `A` have the sum `s`: rows, columns, diagonals. -/
def Lines (A : Matrix (Fin 3) (Fin 3) ℚ) (s : ℚ) : Prop :=
  (A 0 0 + A 0 1 + A 0 2 = s ∧ A 1 0 + A 1 1 + A 1 2 = s ∧ A 2 0 + A 2 1 + A 2 2 = s) ∧
  (A 0 0 + A 1 0 + A 2 0 = s ∧ A 0 1 + A 1 1 + A 2 1 = s ∧ A 0 2 + A 1 2 + A 2 2 = s) ∧
  A 0 0 + A 1 1 + A 2 2 = s ∧ A 0 2 + A 1 1 + A 2 0 = s

/-- The square with the corners `a`, `c` in the first row and the centre `e`, by the formulas of the
answer. -/
def square (a c e : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![a, 3 * e - a - c, c; e - a + c, e, e + a - c; 2 * e - c, a + c - e, 2 * e - a]

/-- Step 1: the first square plus `r` times the second. -/
lemma lines_add {A B : Matrix (Fin 3) (Fin 3) ℚ} {s t : ℚ} (hA : Lines A s) (hB : Lines B t) (r : ℚ) :
    Lines (A + r • B) (s + r * t) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8⟩ := hA
  obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, b7, b8⟩ := hB
  simp only [Lines, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ⟨⟨by linear_combination a1 + r * b1, by linear_combination a2 + r * b2,
    by linear_combination a3 + r * b3⟩, ⟨by linear_combination a4 + r * b4,
    by linear_combination a5 + r * b5, by linear_combination a6 + r * b6⟩,
    by linear_combination a7 + r * b7, by linear_combination a8 + r * b8⟩

/-- Step 1: the four lines through the centre have the sum `4s = 3s + 3e`. -/
lemma centre {A : Matrix (Fin 3) (Fin 3) ℚ} {s : ℚ} (h : Lines A s) : s = 3 * A 1 1 := by
  obtain ⟨⟨r1, r2, r3⟩, ⟨-, c2, -⟩, d1, d2⟩ := h
  have four : (A 1 0 + A 1 1 + A 1 2) + (A 0 1 + A 1 1 + A 2 1) + (A 0 0 + A 1 1 + A 2 2) +
      (A 0 2 + A 1 1 + A 2 0) = 4 * s := by rw [r2, c2, d1, d2]; ring
  have all : (A 0 0 + A 0 1 + A 0 2) + (A 1 0 + A 1 1 + A 1 2) + (A 2 0 + A 2 1 + A 2 2) = 3 * s := by
    rw [r1, r2, r3]; ring
  linear_combination all - four

/-- Step 2, first half: the lines give the entries one after another. -/
lemma entries {A : Matrix (Fin 3) (Fin 3) ℚ} {s : ℚ} (h : Lines A s) :
    A = square (A 0 0) (A 0 2) (A 1 1) := by
  have hs := centre h
  obtain ⟨⟨r1, -, r3⟩, ⟨c1, -, c3⟩, d1, d2⟩ := h
  have i : A 2 2 = 2 * A 1 1 - A 0 0 := by linear_combination d1 + hs
  have g : A 2 0 = 2 * A 1 1 - A 0 2 := by linear_combination d2 + hs
  have b : A 0 1 = 3 * A 1 1 - A 0 0 - A 0 2 := by linear_combination r1 + hs
  have d : A 1 0 = A 1 1 - A 0 0 + A 0 2 := by linear_combination c1 + hs - g
  have f : A 1 2 = A 1 1 + A 0 0 - A 0 2 := by linear_combination c3 + hs - i
  have h : A 2 1 = A 0 0 + A 0 2 - A 1 1 := by linear_combination r3 + hs - g - i
  ext x y
  fin_cases x <;> fin_cases y <;> simp [square, b, d, f, g, h, i]

/-- Step 2, second half: the formulas give a square in `M`. -/
lemma square_lines (a c e : ℚ) : Lines (square a c e) (3 * e) := by
  simp only [Lines, square, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- The subspace `M`. -/
def M : Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {A | ∃ s, Lines A s}
  zero_mem' := ⟨0, by simp [Lines]⟩
  add_mem' := by
    rintro A B ⟨s, hA⟩ ⟨t, hB⟩
    exact ⟨_, by simpa using lines_add hA hB 1⟩
  smul_mem' := by
    rintro r A ⟨s, hA⟩
    have zero : Lines 0 0 := by simp [Lines]
    exact ⟨_, by simpa using lines_add zero hA r⟩

/-- Step 3: the map `M → ℚ³` that sends a square to `(a, c, e)`, with its inverse. -/
def corners : M ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun A := ![A.1 0 0, A.1 0 2, A.1 1 1]
  map_add' A B := by ext i; fin_cases i <;> rfl
  map_smul' r A := by ext i; fin_cases i <;> rfl
  invFun x := ⟨square (x 0) (x 1) (x 2), _, square_lines _ _ _⟩
  left_inv A := by
    obtain ⟨A, s, h⟩ := A
    exact Subtype.ext (entries h).symm
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Certifies `x.lin.exchange.magic.solution`. `Lines A s` says that the three rows, the three columns and
the two diagonals of `A` have the sum `s`. -/
theorem magic : ∃ M : Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ),
    -- (a)
    (∀ A, A ∈ M ↔ ∃ s, Lines A s) ∧ (∀ A s, Lines A s → s = 3 * A 1 1) ∧
    -- (b)
    (∀ A, A ∈ M ↔ A = !![A 0 0, 3 * A 1 1 - A 0 0 - A 0 2, A 0 2;
      A 1 1 - A 0 0 + A 0 2, A 1 1, A 1 1 + A 0 0 - A 0 2;
      2 * A 1 1 - A 0 2, A 0 0 + A 0 2 - A 1 1, 2 * A 1 1 - A 0 0]) ∧
    (∀ a c e : ℚ, ∃! A, A ∈ M ∧ A 0 0 = a ∧ A 0 2 = c ∧ A 1 1 = e) ∧
    -- (c)
    finrank ℚ M = 3 ∧
    (∃ b : Basis (Fin 3) ℚ M, (b 0 : Matrix (Fin 3) (Fin 3) ℚ) = !![1, -1, 0; -1, 0, 1; 0, 1, -1] ∧
      (b 1 : Matrix (Fin 3) (Fin 3) ℚ) = !![0, -1, 1; 1, 0, -1; -1, 1, 0] ∧
      (b 2 : Matrix (Fin 3) (Fin 3) ℚ) = !![0, 3, 0; 1, 1, 1; 2, -1, 2]) ∧
    (∀ A, (A ∈ M ∧ A 0 0 = 2 ∧ A 0 1 = 7 ∧ A 0 2 = 6) ↔ A = !![2, 7, 6; 9, 5, 1; 4, 3, 8]) := by
  let b : Basis (Fin 3) ℚ M := (Pi.basisFun ℚ (Fin 3)).map corners.symm
  have hb : ∀ i, (b i : Matrix (Fin 3) (Fin 3) ℚ) =
      square ((Pi.single i 1 : Fin 3 → ℚ) 0) ((Pi.single i 1 : Fin 3 → ℚ) 1)
        ((Pi.single i 1 : Fin 3 → ℚ) 2) := fun i => by
    simp only [b, Basis.map_apply, Pi.basisFun_apply]; rfl
  refine ⟨M, fun _ => Iff.rfl, fun _ _ => centre, fun A => ⟨fun ⟨s, h⟩ => entries h, fun h => ?_⟩,
    fun a c e => ⟨square a c e, ⟨⟨_, square_lines a c e⟩, rfl, rfl, rfl⟩, ?_⟩, ?_, ⟨b, ?_, ?_, ?_⟩,
    fun A => ⟨?_, ?_⟩⟩
  · rw [h]; exact ⟨_, square_lines _ _ _⟩
  · rintro A ⟨⟨s, h⟩, rfl, rfl, rfl⟩
    exact entries h
  · simpa using finrank_eq_card_basis b
  · rw [hb]; ext x y; fin_cases x <;> fin_cases y <;> simp [square]
  · rw [hb]; ext x y; fin_cases x <;> fin_cases y <;> simp [square]
  · rw [hb]; ext x y; fin_cases x <;> fin_cases y <;> simp [square]
  · rintro ⟨⟨s, h⟩, h0, h1, h2⟩
    have he : A 1 1 = 5 := by
      have := centre h
      have := h.1.1
      linarith
    rw [entries h, h0, h2, he]
    ext x y; fin_cases x <;> fin_cases y <;> norm_num [square]
  · rintro rfl
    exact ⟨⟨15, by norm_num [Lines]⟩, by simp, by simp, by simp⟩

end Arche.Lessons.First.L1Dimension.Examples
