import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-! Certificates for the first half of the claims on the page of `grp.linear.rank-nullity`. -/

set_option autoImplicit false

open Module Polynomial

namespace Arche.Drills.Claims.RankNullityPageA

universe u v w z t

/-- `C` is a partner of `N`: every vector is `n + c` with `n` in `N` and `c` in `C` in exactly one
way. -/
def Partner {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (N C : Submodule K V) : Prop :=
  ∀ x : V, ∃! p : V × V, p.1 ∈ N ∧ p.2 ∈ C ∧ p.1 + p.2 = x

section General

variable {K : Type u} {V : Type v} {Y : Type w} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

/-- `grp.linear.rank-nullity#partner`: `C` is a partner of the kernel of `T` if and only if `T`
carries `C` one to one onto the image. -/
theorem partner (T : V →ₗ[K] Y) (C : Submodule K V) :
    Partner (LinearMap.ker T) C ↔ Set.BijOn T (C : Set V) (LinearMap.range T : Set Y) := by
  constructor
  · intro h
    refine ⟨fun x _ => ⟨x, rfl⟩, fun c hc d hd e => ?_, ?_⟩
    · have h1 := (h c).unique (y₁ := (0, c)) (y₂ := (c - d, d)) ⟨zero_mem _, hc, by simp⟩
        ⟨by simp [e], hd, by simp⟩
      exact congrArg Prod.snd h1
    · rintro _ ⟨x, rfl⟩
      obtain ⟨⟨n, c⟩, ⟨hn, hc, e⟩, -⟩ := h x
      refine ⟨c, hc, ?_⟩
      rw [← e, map_add, LinearMap.mem_ker.1 hn, zero_add]
  · rintro ⟨-, inj, sur⟩ x
    obtain ⟨c, hc, e⟩ := sur ⟨x, rfl⟩
    refine ⟨(x - c, c), ⟨by simp [e], hc, by simp⟩, ?_⟩
    rintro ⟨n, d⟩ ⟨hn, hd, rfl⟩
    have : d = c := inj hd hc (by rw [e, map_add, LinearMap.mem_ker.1 hn, zero_add])
    subst this
    simp

/-- If the images of the vectors `a j` are a basis of the image, `T` carries the span of the `a j`
one to one onto the image. -/
theorem bijOn_span {κ : Type z} (T : V →ₗ[K] Y) (y : Basis κ K (LinearMap.range T)) (a : κ → V)
    (ha : ∀ j, T (a j) = y j) :
    Set.BijOn T (Submodule.span K (Set.range a) : Set V) (LinearMap.range T : Set Y) := by
  have hc : T ∘ a = (LinearMap.range T).subtype ∘ y := funext ha
  have li : LinearIndependent K (T ∘ a) := by
    rw [hc]; exact y.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hs : (Submodule.span K (Set.range a)).map T = LinearMap.range T := by
    rw [Submodule.map_span, ← Set.range_comp, hc, Set.range_comp, ← Submodule.map_span, y.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  refine ⟨fun x _ => ⟨x, rfl⟩, ?_, fun q hq => ?_⟩
  · intro p hp q hq e
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (sub_mem hp hq)
    have h0 : T (p - q) = 0 := by rw [map_sub, e, sub_self]
    have : l = 0 := by
      refine (linearIndependent_iff.1 li) l ?_
      rw [← h0, ← hl, Finsupp.linearCombination_apply, map_finsuppSum]
      simp
    rw [this, Finsupp.sum_zero_index] at hl
    exact sub_eq_zero.1 hl.symm
  · rw [SetLike.mem_coe, ← hs] at hq
    exact hq

/-- `grp.linear.rank-nullity#three-proofs`, in any dimension except for the last part. (1) If a basis
of the kernel is completed to a basis of `V`, the images of the added vectors are a basis of the
image, and the span of the added vectors is a partner of the kernel. (2) Any basis of the kernel
together with a choice of a vector over each member of any basis of the image is a basis of `V`, and
the span of the chosen vectors is a partner of the kernel. (3) In finite dimension the dimensions of
the kernel and of the image add up to that of `V`. -/
theorem three_proofs (T : V →ₗ[K] Y) :
    (∀ (ι : Type z) (κ : Type t) (k : Basis ι K (LinearMap.ker T)) (b : Basis (ι ⊕ κ) K V),
      (∀ i, b (Sum.inl i) = k i) →
        (∃ y : Basis κ K (LinearMap.range T), ∀ j, (y j : Y) = T (b (Sum.inr j))) ∧
        Partner (LinearMap.ker T) (Submodule.span K (Set.range fun j => b (Sum.inr j)))) ∧
    (∀ (ι : Type z) (κ : Type t) (k : Basis ι K (LinearMap.ker T))
      (y : Basis κ K (LinearMap.range T)) (a : κ → V), (∀ j, T (a j) = y j) →
        (∃ b : Basis (ι ⊕ κ) K V, (∀ i, b (Sum.inl i) = k i) ∧ ∀ j, b (Sum.inr j) = a j) ∧
        Partner (LinearMap.ker T) (Submodule.span K (Set.range a))) ∧
    (FiniteDimensional K V → FiniteDimensional K (LinearMap.range T) ∧
      finrank K V = finrank K (LinearMap.ker T) + finrank K (LinearMap.range T)) := by
  have spank : ∀ (ι : Type z) (k : Basis ι K (LinearMap.ker T)),
      Submodule.span K (Set.range fun i => (k i : V)) = LinearMap.ker T := fun ι k => by
    have : (fun i => (k i : V)) = (LinearMap.ker T).subtype ∘ k := rfl
    rw [this, Set.range_comp, ← Submodule.map_span, k.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  refine ⟨fun ι κ k b hb => ?_, fun ι κ k y a ha => ?_, fun _ => ⟨inferInstance, ?_⟩⟩
  · have hl : b ∘ Sum.inl = fun i => (k i : V) := funext hb
    obtain ⟨-, h2, h3⟩ := linearIndependent_sum.1 b.linearIndependent
    rw [hl, spank] at h3
    have li : LinearIndependent K (T ∘ (b ∘ Sum.inr)) := h2.map h3.symm
    have hs : Submodule.span K (Set.range (T ∘ (b ∘ Sum.inr))) = LinearMap.range T := by
      have h := congrArg (Submodule.map T) b.span_eq
      rw [Set.range_eq_iUnion, Set.iUnion_sum, ← Set.range_eq_iUnion, ← Set.range_eq_iUnion,
        Submodule.span_union, Submodule.map_sup, Submodule.map_top] at h
      have h0 : (Submodule.span K (Set.range fun i => b (Sum.inl i))).map T = ⊥ := by
        have : (fun i => b (Sum.inl i)) = fun i => (k i : V) := hl
        rw [this, spank]
        exact LinearMap.le_ker_iff_map.1 le_rfl
      rw [h0, bot_sup_eq, Submodule.map_span, ← Set.range_comp] at h
      exact h
    let y : Basis κ K (LinearMap.range T) := (Basis.span li).map (LinearEquiv.ofEq _ _ hs)
    have hy : ∀ j, (y j : Y) = T (b (Sum.inr j)) := fun j => by
      simp [y, Basis.span_apply]
    exact ⟨⟨y, hy⟩, (partner T _).2 (bijOn_span T y _ fun j => (hy j).symm)⟩
  · have bij := bijOn_span T y a ha
    refine ⟨?_, (partner T _).2 bij⟩
    have la : LinearIndependent K a := by
      refine LinearIndependent.of_comp T ?_
      have hc : T ∘ a = (LinearMap.range T).subtype ∘ y := funext ha
      rw [hc]; exact y.linearIndependent.map' _ (Submodule.ker_subtype _)
    have lk : LinearIndependent K fun i => (k i : V) :=
      k.linearIndependent.map' (LinearMap.ker T).subtype (Submodule.ker_subtype _)
    have dis : Disjoint (Submodule.span K (Set.range fun i => (k i : V)))
        (Submodule.span K (Set.range a)) := by
      rw [spank, Submodule.disjoint_def]
      intro x hx hxa
      exact bij.injOn hxa (zero_mem _) (by rw [LinearMap.mem_ker.1 hx, map_zero])
    have top : ⊤ ≤ Submodule.span K (Set.range (Sum.elim (fun i => (k i : V)) a)) := by
      intro x _
      rw [Set.Sum.elim_range, Submodule.span_union, spank]
      obtain ⟨c, hc, e⟩ := bij.surjOn ⟨x, rfl⟩
      exact Submodule.mem_sup.2 ⟨x - c, by simp [e], c, hc, by simp⟩
    exact ⟨Basis.mk (lk.sum_type la dis) top, fun i => by simp, fun j => by simp⟩
  · rw [add_comm]; exact T.finrank_range_add_finrank_ker.symm

end General

/-- The matrix of the example. -/
def exampleMatrix : Matrix (Fin 2) (Fin 4) ℚ := !![1, 2, 0, 3; 0, 0, 1, 4]

/-- The solutions of the example: `x₂` and `x₄` are free and determine the others. -/
theorem example_ker (x : Fin 4 → ℚ) :
    exampleMatrix.mulVec x = 0 ↔ x 0 = -2 * x 1 - 3 * x 3 ∧ x 2 = -4 * x 3 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [exampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
    Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h, h'⟩; constructor <;> linarith
  · rintro ⟨h, h'⟩; constructor <;> linarith

/-- `grp.linear.rank-nullity#columns`: the example, with its solutions, their dimension, the rank and
the first and third columns as a basis of the image; and for every matrix `A` over a field and every
set `J` of places whose columns are a basis of the image, the span of the unit vectors at the places in
`J` is a partner of the kernel, whose dimension is the number of columns less that of `J`. -/
theorem columns :
    ((∀ x : Fin 4 → ℚ, exampleMatrix.mulVec x = 0 ↔
        x 0 = -2 * x 1 - 3 * x 3 ∧ x 2 = -4 * x 3) ∧
      (∀ s r : ℚ, ∃! x : Fin 4 → ℚ, exampleMatrix.mulVec x = 0 ∧ x 1 = s ∧ x 3 = r) ∧
      finrank ℚ (LinearMap.ker exampleMatrix.mulVecLin) = 2 ∧
      exampleMatrix.rank = 2 ∧
      ∃ b : Basis (Fin 2) ℚ (LinearMap.range exampleMatrix.mulVecLin),
        (b 0 : Fin 2 → ℚ) = exampleMatrix.col 0 ∧ (b 1 : Fin 2 → ℚ) = exampleMatrix.col 2) ∧
    (∀ (K : Type u) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (J : Finset (Fin n))
      (y : Basis J K (LinearMap.range A.mulVecLin)), (∀ j : J, (y j : Fin m → K) = A.col j) →
        Partner (LinearMap.ker A.mulVecLin)
          (Submodule.span K (Set.range fun j : J => (Pi.single (j : Fin n) 1 : Fin n → K))) ∧
        J.card ≤ n ∧ finrank K (LinearMap.ker A.mulVecLin) = n - J.card) := by
  refine ⟨?_, ?_⟩
  · have hc0 : exampleMatrix.col 0 = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [exampleMatrix, Matrix.col]
    have hc2 : exampleMatrix.col 2 = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [exampleMatrix, Matrix.col]
    have top : LinearMap.range exampleMatrix.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨![y 0, 0, y 1, 0], ?_⟩
      ext i
      fin_cases i <;> simp [exampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hr : finrank ℚ (LinearMap.range exampleMatrix.mulVecLin) = 2 := by
      rw [top, finrank_top]; simp
    have hrk : exampleMatrix.rank = 2 := by
      rw [← Matrix.finrank_range_mulVecLin]; exact hr
    refine ⟨example_ker, fun s r => ?_, ?_, hrk, ?_⟩
    · refine ⟨![-2 * s - 3 * r, s, -4 * r, r], ⟨(example_ker _).2 (by simp), by simp, by simp⟩, ?_⟩
      rintro x ⟨hx, rfl, rfl⟩
      obtain ⟨h0, h2⟩ := (example_ker x).1 hx
      ext i
      fin_cases i <;> simp [h0, h2]
    · have h := exampleMatrix.mulVecLin.finrank_range_add_finrank_ker
      rw [hr, finrank_fin_fun] at h
      omega
    · refine ⟨(Pi.basisFun ℚ (Fin 2)).map
        (LinearEquiv.ofTop _ top).symm, ?_, ?_⟩
      · rw [hc0]; simp
      · rw [hc2]; simp
  · intro K _ m n A J y hy
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_eq_card_basis y, Fintype.card_coe, finrank_fin_fun] at h
    refine ⟨(partner _ _).2 (bijOn_span _ y _ fun j => ?_), by omega, by omega⟩
    rw [hy, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]

/-- The derivative on the real polynomials of degree at most `n`. -/
noncomputable def derivativeOn (n : ℕ) : degreeLT ℝ (n + 1) →ₗ[ℝ] ℝ[X] :=
  (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]).domRestrict (degreeLT ℝ (n + 1))

/-- The values at the places `1, …, m` of a real polynomial of degree at most `n`. -/
noncomputable def valuesOn (n m : ℕ) : degreeLT ℝ (n + 1) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i => (Polynomial.leval ((i : ℕ) + 1 : ℝ)).domRestrict (degreeLT ℝ (n + 1))

/-- The dimension of the real polynomials of degree less than `n`. -/
theorem finrank_degreeLT (n : ℕ) : finrank ℝ (degreeLT ℝ n) = n := by
  rw [(degreeLTEquiv ℝ n).finrank_eq, finrank_fin_fun]

instance (n : ℕ) : FiniteDimensional ℝ (degreeLT ℝ n) :=
  (degreeLTEquiv ℝ n).symm.finiteDimensional

/-- The kernel of a linear map onto a space of dimension `r`. -/
theorem finrank_ker_of_surjective {K : Type u} {V : Type v} {Y : Type w} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup Y] [Module K Y] [FiniteDimensional K V] (T : V →ₗ[K] Y)
    (h : Function.Surjective T) : finrank K (LinearMap.ker T) = finrank K V - finrank K Y := by
  have := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 h, finrank_top] at this
  omega

/-- The row of the table about the derivative. -/
theorem derivative_row (n : ℕ) : finrank ℝ (degreeLT ℝ (n + 1)) = n + 1 ∧
    (∀ p : degreeLT ℝ (n + 1), p ∈ LinearMap.ker (derivativeOn n) ↔ ∃ c : ℝ, (p : ℝ[X]) = C c) ∧
    finrank ℝ (LinearMap.ker (derivativeOn n)) = 1 ∧
    LinearMap.range (derivativeOn n) = degreeLT ℝ n ∧ finrank ℝ (degreeLT ℝ n) = n := by
  have hk : ∀ p : degreeLT ℝ (n + 1),
      p ∈ LinearMap.ker (derivativeOn n) ↔ ∃ c : ℝ, (p : ℝ[X]) = C c := fun p => by
    rw [LinearMap.mem_ker]
    constructor
    · exact fun h => ⟨_, eq_C_of_derivative_eq_zero h⟩
    · rintro ⟨c, hc⟩
      change derivative (p : ℝ[X]) = 0
      rw [hc, derivative_C]
  have one : (1 : ℝ[X]) ∈ degreeLT ℝ (n + 1) := by
    rw [mem_degreeLT, degree_one]; exact_mod_cast Nat.succ_pos n
  have h1 : finrank ℝ (LinearMap.ker (derivativeOn n)) = 1 := by
    let g : ℝ →ₗ[ℝ] degreeLT ℝ (n + 1) := LinearMap.toSpanSingleton ℝ _ ⟨1, one⟩
    have hg : ∀ c, ((g c : degreeLT ℝ (n + 1)) : ℝ[X]) = C c := fun c => by
      change c • (1 : ℝ[X]) = C c
      rw [smul_eq_C_mul, mul_one]
    have gi : Function.Injective g := fun c d h => C_injective (by rw [← hg, ← hg, h])
    have gr : LinearMap.ker (derivativeOn n) = LinearMap.range g := by
      ext p
      rw [hk, LinearMap.mem_range]
      exact exists_congr fun c => by rw [Subtype.ext_iff, hg]; exact eq_comm
    rw [gr, LinearMap.finrank_range_of_inj gi, finrank_self]
  refine ⟨finrank_degreeLT _, hk, h1, ?_, finrank_degreeLT _⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨p, rfl⟩
    change derivative (p : ℝ[X]) ∈ degreeLT ℝ n
    have hp := mem_degreeLT.1 p.2
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_derivative, (degree_lt_iff_coeff_zero _ _).1 hp (k + 1) (by omega), zero_mul]
  · have h := (derivativeOn n).finrank_range_add_finrank_ker
    rw [h1, finrank_degreeLT] at h
    rw [finrank_degreeLT]; omega

/-- The row of the table about the values at `1, …, m`. -/
theorem values_row (n m : ℕ) (hm : m ≤ n) :
    (∀ p : degreeLT ℝ (n + 1), p ∈ LinearMap.ker (valuesOn n m) ↔
      (∏ i : Fin m, (X - C ((i : ℕ) + 1 : ℝ))) ∣ (p : ℝ[X])) ∧
    finrank ℝ (LinearMap.ker (valuesOn n m)) = n + 1 - m ∧
    Function.Surjective (valuesOn n m) := by
  have inj : Function.Injective fun i : Fin m => ((i : ℕ) + 1 : ℝ) := fun i j h => by
    simpa [Fin.ext_iff] using h
  have sur : Function.Surjective (valuesOn n m) := fun y => by
    refine ⟨⟨Lagrange.interpolate Finset.univ (fun i : Fin m => ((i : ℕ) + 1 : ℝ)) y, ?_⟩, ?_⟩
    · rw [mem_degreeLT]
      refine (Lagrange.degree_interpolate_lt y inj.injOn).trans_le ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hm.trans (Nat.le_succ n)
    · ext i
      exact Lagrange.eval_interpolate_at_node y inj.injOn (Finset.mem_univ i)
  refine ⟨fun p => ?_, ?_, sur⟩
  · have key : ∀ i : Fin m, valuesOn n m p i = (p : ℝ[X]).eval ((i : ℕ) + 1 : ℝ) := fun _ => rfl
    have root : ∀ i : Fin m, valuesOn n m p i = 0 ↔
        (X - C ((i : ℕ) + 1 : ℝ)) ∣ (p : ℝ[X]) := fun i => by
      rw [key, dvd_iff_isRoot, IsRoot.def]
    have cop : Pairwise (Function.onFun IsCoprime fun i : Fin m => X - C ((i : ℕ) + 1 : ℝ)) :=
      pairwise_coprime_X_sub_C inj
    rw [LinearMap.mem_ker, funext_iff]
    constructor
    · intro h
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          (X - C ((i : ℕ) + 1 : ℝ)) ∣ (p : ℝ[X]) := fun i _ => (root i).1 (h i)
      exact Finset.prod_dvd_of_coprime (cop.set_pairwise _) h1
    · intro h i
      have h1 := Finset.dvd_prod_of_mem (fun i : Fin m => X - C ((i : ℕ) + 1 : ℝ))
        (Finset.mem_univ i)
      exact (root i).2 (dvd_trans h1 h)
  · rw [finrank_ker_of_surjective _ sur, finrank_degreeLT, finrank_fin_fun]

/-- `grp.linear.rank-nullity#table`: the kernel, the image and the dimensions for the derivative and
for the values at `1, …, m` on the real polynomials of degree at most `n` (the members of
`degreeLT ℝ (n + 1)`), for the trace, for one linear equation, and for a linear map from `ℝ³` onto
`ℝ²`. -/
theorem table :
    (∀ n : ℕ, finrank ℝ (degreeLT ℝ (n + 1)) = n + 1 ∧
      (∀ p : degreeLT ℝ (n + 1), p ∈ LinearMap.ker (derivativeOn n) ↔ ∃ c : ℝ, (p : ℝ[X]) = C c) ∧
      finrank ℝ (LinearMap.ker (derivativeOn n)) = 1 ∧
      LinearMap.range (derivativeOn n) = degreeLT ℝ n ∧ finrank ℝ (degreeLT ℝ n) = n) ∧
    (∀ n m : ℕ, m ≤ n →
      (∀ p : degreeLT ℝ (n + 1), p ∈ LinearMap.ker (valuesOn n m) ↔
        (∏ i : Fin m, (X - C ((i : ℕ) + 1 : ℝ))) ∣ (p : ℝ[X])) ∧
      finrank ℝ (LinearMap.ker (valuesOn n m)) = n + 1 - m ∧
      Function.Surjective (valuesOn n m)) ∧
    (∀ (K : Type u) [Field K] (n : ℕ), 1 ≤ n →
      Function.Surjective (Matrix.traceLinearMap (Fin n) K K) ∧
      finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)) = n ^ 2 - 1) ∧
    (∀ (K : Type u) [Field K] (n : ℕ) (a : Fin n → K), (∃ i, a i ≠ 0) →
      ∃ T : (Fin n → K) →ₗ[K] K, (∀ x, T x = ∑ i, a i * x i) ∧
        finrank K (LinearMap.ker T) = n - 1 ∧ Function.Surjective T) ∧
    (∀ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Function.Surjective T →
      finrank ℝ (LinearMap.ker T) = 1) := by
  refine ⟨derivative_row, values_row, fun K _ n hn => ?_, fun K _ n a ha => ?_, fun T hT => ?_⟩
  · have sur : Function.Surjective (Matrix.traceLinearMap (Fin n) K K) := fun c =>
      ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ c, by simp⟩
    refine ⟨sur, ?_⟩
    rw [finrank_ker_of_surjective _ sur, finrank_matrix, finrank_self]
    simp [sq]
  · obtain ⟨i, hi⟩ := ha
    let T : (Fin n → K) →ₗ[K] K := ∑ i, a i • LinearMap.proj i
    have hT : ∀ x, T x = ∑ i, a i * x i := fun x => by simp [T]
    have sur : Function.Surjective T := fun c => by
      refine ⟨Pi.single i ((a i)⁻¹ * c), ?_⟩
      rw [hT, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same,
        mul_inv_cancel_left₀ hi]
    exact ⟨T, hT, by rw [finrank_ker_of_surjective _ sur, finrank_fin_fun, finrank_self], sur⟩
  · rw [finrank_ker_of_surjective T hT, finrank_fin_fun, finrank_fin_fun]

end Arche.Drills.Claims.RankNullityPageA
