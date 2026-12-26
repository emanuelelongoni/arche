import Arche.Lessons.ModulesPid.SmithUnique
import Arche.Lessons.Next.N9Grid.Divisible

/-!
# The degree of the determinant counts the constants

Certificate for `mod.grid.constants.proof`.  The unknowns lie in a `K[t]`-module `F` in which every
equation `p y = 0` with `p ≠ 0` has a solution space of dimension `deg p`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Grid.Constants

open Matrix Polynomial Divisible
open ModulesPid.SmithUnique (delta Form)

variable {K F : Type*} [Field K] [AddCommGroup F] [Module K F] [Module K[X] F]
  [IsScalarTower K K[X] F] {m n : ℕ}

/-- The space of the solutions of `A y = 0` in `F ^ n`, over `K`. -/
def solutions (K F : Type*) [Field K] [AddCommGroup F] [Module K F] [Module K[X] F]
    [IsScalarTower K K[X] F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K[X]) :
    Submodule K (Fin n → F) :=
  (LinearMap.ker (act (F := F) A)).restrictScalars K

/-- The space `{y ∈ F : p y = 0}`, over `K`. -/
def killed (K F : Type*) [Field K] [AddCommGroup F] [Module K F] [Module K[X] F]
    [IsScalarTower K K[X] F] (p : K[X]) : Submodule K F :=
  (LinearMap.ker (LinearMap.lsmul K[X] F p)).restrictScalars K

theorem mem_solutions {A : Matrix (Fin m) (Fin n) K[X]} {y : Fin n → F} :
    y ∈ solutions K F A ↔ act A y = 0 := Iff.rfl

theorem mem_killed {p : K[X]} {y : F} : y ∈ killed K F p ↔ p • y = 0 := Iff.rfl

/-- An equation `p y = 0` with `p ≠ 0` leaves `deg p` constants free. -/
abbrev Counts (K F : Type*) [Field K] [AddCommGroup F] [Module K F] [Module K[X] F]
    [IsScalarTower K K[X] F] : Prop :=
  ∀ p : K[X], p ≠ 0 → Module.rank K (killed K F p) = p.natDegree

/-- The two properties of the modules in `mod.grid.sequences-functions`: the module is divisible, and an
equation `p y = 0` with `p ≠ 0` leaves `deg p` constants free.  Only the second one is used below. -/
structure Qualifies (K F : Type*) [Field K] [AddCommGroup F] [Module K F] [Module K[X] F]
    [IsScalarTower K K[X] F] : Prop where
  divisible : IsDivisible K[X] F
  count : Counts K F

/-- The `n × n` minor of `A` with the rows `r 0 < r 1 < ...`. -/
def minor (A : Matrix (Fin m) (Fin n) K[X]) (r : Fin n → Fin m) : K[X] := (A.submatrix r id).det

/-- `g` is a greatest common divisor of the `n × n` minors of `A`. -/
def IsGcdOfMinors (A : Matrix (Fin m) (Fin n) K[X]) (g : K[X]) : Prop :=
  ∀ d : K[X], d ∣ g ↔ ∀ r : Fin n → Fin m, StrictMono r → d ∣ minor A r

/-- Rows in another order or with repetitions and columns in another order give nothing new. -/
theorem dvd_all {A : Matrix (Fin m) (Fin n) K[X]} {d : K[X]}
    (h : ∀ r : Fin n → Fin m, StrictMono r → d ∣ minor A r)
    (r : Fin n → Fin m) (c : Fin n → Fin n) : d ∣ (A.submatrix r c).det := by
  by_cases hr : Function.Injective r
  · by_cases hc : Function.Injective c
    · let γ := Equiv.ofBijective c hc.bijective_of_finite
      let σ := Tuple.sort r
      have mono : StrictMono (r ∘ σ) :=
        (Tuple.monotone_sort r).strictMono_of_injective (hr.comp σ.injective)
      have e : (A.submatrix r c) = ((A.submatrix (r ∘ σ) id).submatrix σ.symm id).submatrix id γ := by
        ext i j
        simp [γ]
      rw [e, det_permute', det_permute]
      exact ((h _ mono).mul_left _).mul_left _
    · obtain ⟨i, j, hij, ne⟩ : ∃ i j, c i = c j ∧ i ≠ j := by
        simpa [Function.Injective] using hc
      rw [det_zero_of_column_eq ne fun k => by simp [hij]]
      exact dvd_zero d
  · obtain ⟨i, j, hij, ne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
      simpa [Function.Injective] using hr
    rw [det_zero_of_row_eq ne (by ext k; simp [hij])]
    exact dvd_zero d

/-- Step 1. The map `z ↦ Q z` carries the solutions of `P A Q z = 0` onto those of `A y = 0`. -/
theorem same_dimension (A : Matrix (Fin m) (Fin n) K[X]) {P : Matrix (Fin m) (Fin m) K[X]}
    {Q : Matrix (Fin n) (Fin n) K[X]} (hP : IsUnit P) (hQ : IsUnit Q) :
    Nonempty (solutions K F (P * A * Q) ≃ₗ[K] solutions K F A) := by
  obtain ⟨P', hP'⟩ := hP.exists_left_inv
  obtain ⟨U, rfl⟩ := hQ
  let e : (Fin n → F) ≃ₗ[K] (Fin n → F) :=
    LinearEquiv.ofLinearMap ((act U.val).restrictScalars K) ((act U⁻¹.val).restrictScalars K)
      (LinearMap.ext fun y => by
        change act U.val (act U⁻¹.val y) = y
        rw [← act_mul, U.mul_inv, act_one])
      (LinearMap.ext fun y => by
        change act U⁻¹.val (act U.val y) = y
        rw [← act_mul, U.inv_mul, act_one])
  have key (z : Fin n → F) : act (P * A * U.val) z = 0 ↔ act A (e z) = 0 := by
    change _ ↔ act A (act U.val z) = 0
    rw [Matrix.mul_assoc, act_mul P, act_mul A]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    rw [← act_one (R := K[X]) (act A _), ← hP', act_mul, h, map_zero]
  refine ⟨e.ofSubmodules _ _ (le_antisymm ?_ ?_)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z).1 hz
  · intro y hy
    refine ⟨e.symm y, (key _).2 ?_, e.apply_symm_apply y⟩
    rw [e.apply_symm_apply]
    exact hy

/-- The product of the diagonal entries generates the ideal of the `n × n` minors, by the uniqueness of
the diagonal form. -/
theorem minors_ideal {A : Matrix (Fin m) (Fin n) K[X]} {P : Matrix (Fin m) (Fin m) K[X]}
    {Q : Matrix (Fin n) (Fin n) K[X]} {a : Fin n → K[X]} (hP : IsUnit P) (hQ : IsUnit Q)
    (chain : ∀ i j, i ≤ j → a i ∣ a j) (hmn : n ≤ m)
    (hD : ∀ (i : Fin m) j, (P * A * Q) i j = if i.val = j.val then a j else 0) :
    delta A n = Ideal.span {∏ i, a i} := by
  obtain ⟨P, rfl⟩ := hP
  obtain ⟨Q, rfl⟩ := hQ
  have form : Form (P.val * A * Q.val) fun k => if h : k < n then a ⟨k, h⟩ else 0 := by
    refine ⟨fun i j => by simp [hD], fun i j hij hj => ?_⟩
    have hj' : j < n := hj.trans_le (min_le_right _ _)
    simp only [hj', hij.trans_lt hj', dite_eq_left]
    exact chain _ _ hij
  rw [(ModulesPid.SmithUnique.uniqueness A P Q _ form).1 n (le_min hmn le_rfl), Finset.prod_range]
  simp

/-- Step 2, the count: the solutions of the diagonal system are the columns with `a i • z i = 0`. -/
theorem diagonal_count (hF : Counts K F) (hmn : n ≤ m) {D : Matrix (Fin m) (Fin n) K[X]}
    {a : Fin n → K[X]} (hD : ∀ i j, D i j = if i.val = j.val then a j else 0) (ha : ∀ i, a i ≠ 0) :
    Module.rank K (solutions K F D) = ((∑ i, (a i).natDegree : ℕ) : Cardinal) := by
  have key (z : Fin n → F) : act D z = 0 ↔ ∀ i, a i • z i = 0 := by
    refine ⟨fun h i => ?_, fun h => funext fun i => ?_⟩
    · have := congrFun h ⟨i, i.isLt.trans_le hmn⟩
      rwa [act_diagonal hD, dite_eq_left i.isLt] at this
    · rw [act_diagonal hD]
      split_ifs
      · exact h _
      · rfl
  let e : solutions K F D ≃ₗ[K] (∀ i, killed K F (a i)) :=
    { toFun := fun z i => ⟨z.1 i, (key z.1).1 z.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨fun i => (z i).1, (key _).2 fun i => (z i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have fin (i : Fin n) : Module.Finite K (killed K F (a i)) :=
    Module.finite_of_rank_eq_nat (hF _ (ha i))
  rw [e.rank_eq, ← Module.finrank_eq_rank, Module.finrank_pi_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank, hF _ (ha i), Cardinal.toNat_natCast]

/-- `F` has infinite dimension, because it contains the solutions of `t ^ k y = 0` for all `k`. -/
theorem infinite (hF : Counts K F) : ¬ Module.Finite K F := by
  intro fin
  have h := Submodule.finrank_le (killed K F (X ^ (Module.finrank K F + 1)))
  rw [Module.finrank, hF _ (pow_ne_zero _ X_ne_zero), natDegree_X_pow, Cardinal.toNat_natCast] at h
  omega

/-- Steps 1 and 2, part (a). -/
theorem finite_part (hF : Counts K F) (A : Matrix (Fin m) (Fin n) K[X])
    (hA : ∃ r : Fin n → Fin m, StrictMono r ∧ minor A r ≠ 0) (g : K[X]) (hg : IsGcdOfMinors A g) :
    Module.rank K (solutions K F A) = g.natDegree := by
  obtain ⟨P, Q, a, hP, hQ, chain, hD⟩ := diagonal_form A
  obtain ⟨r, hr, hr0⟩ := hA
  have hmn : n ≤ m := by simpa using Fintype.card_le_of_injective r hr.injective
  have ideal := minors_ideal hP hQ chain hmn hD
  have divides (s : Fin n → Fin m) : ∏ i, a i ∣ minor A s := by
    rw [← Ideal.mem_span_singleton, ← ideal]
    exact Ideal.subset_span ⟨s, id, rfl⟩
  have nonzero : ∏ i, a i ≠ 0 := fun h => hr0 (zero_dvd_iff.1 (h ▸ divides r))
  have all : ∀ i, a i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 nonzero i (Finset.mem_univ i)
  -- `g` is the product up to a constant
  have assoc : Associated (∏ i, a i) g := by
    refine associated_of_dvd_dvd ((hg _).2 fun s _ => divides s) ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_le_iff_mem, ← ideal]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, c, rfl⟩
    exact Ideal.mem_span_singleton.2 (dvd_all ((hg g).1 dvd_rfl) s c)
  obtain ⟨e⟩ := same_dimension (F := F) A hP hQ
  rw [← e.rank_eq, diagonal_count hF hmn hD all, ← natDegree_eq_of_degree_eq
    (degree_eq_degree_of_associated assoc), natDegree_prod _ _ fun i _ => all i]

/-- Step 3, part (b): the last unknown is free. -/
theorem infinite_part (hF : Counts K F) (A : Matrix (Fin m) (Fin n) K[X])
    (hA : m < n ∨ ∀ r : Fin n → Fin m, StrictMono r → minor A r = 0) :
    ¬ Module.Finite K (solutions K F A) := by
  obtain ⟨P, Q, a, hP, hQ, chain, hD⟩ := diagonal_form A
  -- the last column of the diagonal form is `0`
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ∀ i, (P * A * Q) i k = 0 := by
    by_cases hmn : m < n
    · refine ⟨⟨n - 1, by omega⟩, fun i => ?_⟩
      rw [hD, ite_eq_right]
      have := i.isLt
      simp only
      omega
    · have minors := hA.resolve_left hmn
      have zero : ∏ i, a i = 0 := by
        rw [← Ideal.span_singleton_eq_bot, ← minors_ideal hP hQ chain (not_lt.1 hmn) hD, eq_bot_iff]
        refine Ideal.span_le.2 ?_
        rintro _ ⟨s, c, rfl⟩
        exact zero_dvd_iff.1 (dvd_all (fun r hr => (minors r hr).symm ▸ dvd_rfl) s c)
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 zero
      have hn : 0 < n := i.pos
      have last : a ⟨n - 1, by omega⟩ = 0 :=
        zero_dvd_iff.1 (hi ▸ chain i ⟨n - 1, by omega⟩ (Fin.le_def.2 (by have := i.isLt; simp; omega)))
      refine ⟨⟨n - 1, by omega⟩, fun j => ?_⟩
      rw [hD, last, ite_self]
  obtain ⟨e⟩ := same_dimension (F := F) A hP hQ
  -- so every `x` in `F` gives a solution
  let free : F →ₗ[K] solutions K F (P * A * Q) :=
    (LinearMap.single K (fun _ : Fin n => F) k).codRestrict _ fun x => by
      rw [mem_solutions]
      funext i
      rw [act_apply, Finset.sum_eq_single k]
      · rw [hk, zero_smul]; rfl
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
  have inj : Function.Injective free := fun x y h =>
    Pi.single_injective (M := fun _ : Fin n => F) k (congrArg Subtype.val h)
  intro fin
  have := Module.Finite.equiv e.symm
  exact infinite hF (Module.Finite.of_injective free inj)

/-- `mod.grid.constants.proof`.  Let `F` be a `K[t]`-module in which `p y = 0` has a solution space of
dimension `deg p` for every `p ≠ 0`; it need not be divisible.  Let `A` be an `m × n` matrix over `K[t]`.
(a) If some `n × n` minor is not `0` and `g` is a greatest common divisor of these minors, the solutions
of `A y = 0` form a space of dimension `deg g`; for a square matrix this is `deg det A`.
(b) If `m < n` or all `n × n` minors are `0`, this space has infinite dimension. -/
theorem constants
    (hF : ∀ p : K[X], p ≠ 0 → Module.rank K (killed K F p) = p.natDegree) :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K[X]),
      (∃ r : Fin n → Fin m, StrictMono r ∧ minor A r ≠ 0) → ∀ g : K[X], IsGcdOfMinors A g →
        Module.rank K (solutions K F A) = g.natDegree) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K[X]), A.det ≠ 0 →
      Module.rank K (solutions K F A) = A.det.natDegree) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K[X]),
      (m < n ∨ ∀ r : Fin n → Fin m, StrictMono r → minor A r = 0) →
        ¬ Module.Finite K (solutions K F A)) := by
  refine ⟨fun m n A hA g hg => finite_part hF A hA g hg, fun n A hA => ?_,
    fun m n A hA => infinite_part hF A hA⟩
  refine finite_part hF A ⟨id, strictMono_id, by simpa [minor] using hA⟩ _ fun d => ?_
  refine ⟨fun h r hr => ?_, fun h => by simpa [minor] using h id strictMono_id⟩
  let ρ := Equiv.ofBijective r hr.injective.bijective_of_finite
  have : minor A r = (A.submatrix ρ id).det := rfl
  rw [this, det_permute]
  exact h.mul_left _

end Arche.Lessons.Next.N9Grid.Constants
