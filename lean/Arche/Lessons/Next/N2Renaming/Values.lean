import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# The number of values of a formula is an index

Certificate for `grp.renaming.values.proof`. The polynomial with a given group is the sum of the
renamed copies of one monomial with `n` different exponents.
-/

open MvPolynomial Equiv

namespace Arche.Lessons.Next.N2Renaming.Values

variable {K : Type*} [Field K] {n : ℕ}

/-- The values of `f`: the different polynomials that arise by writing `x_{σ(i)}` for `x_i`. -/
noncomputable def values (f : MvPolynomial (Fin n) K) : Set (MvPolynomial (Fin n) K) :=
  Set.range fun σ : Perm (Fin n) => rename σ f

/-- Step 1: first `τ`, then `σ` is `στ`. -/
theorem rename_mul (σ τ : Perm (Fin n)) (f : MvPolynomial (Fin n) K) :
    rename σ (rename τ f) = rename (σ * τ : Perm (Fin n)) f := by
  rw [rename_rename, Perm.coe_mul]

/-- Step 1: `S_n` acts on the polynomials. -/
@[reducible] noncomputable def action : MulAction (Perm (Fin n)) (MvPolynomial (Fin n) K) where
  smul σ f := rename σ f
  one_smul f := by
    change rename (id : Fin n → Fin n) f = f
    exact rename_id_apply f
  mul_smul σ τ f := (rename_mul σ τ f).symm

/-- The group of `f`: the permutations that leave `f` alone. -/
noncomputable def group (f : MvPolynomial (Fin n) K) : Subgroup (Perm (Fin n)) :=
  @MulAction.stabilizer _ _ _ action f

theorem mem_group {f : MvPolynomial (Fin n) K} {σ : Perm (Fin n)} :
    σ ∈ group f ↔ rename σ f = f := Iff.rfl

/-- Part (a): the values are the orbit, so their number is the index of the stabiliser. -/
theorem card_values (f : MvPolynomial (Fin n) K) : (values f).ncard = (group f).index :=
  (@MulAction.index_stabilizer _ _ _ action f).symm

/-- The exponents of `σm`, for `m = x_1 x_2² ⋯ x_n^n`. The unknown with number `i : Fin n` is the
unknown `x_{i+1}` of the prose. -/
noncomputable def exponents (σ : Perm (Fin n)) : Fin n →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm fun i : Fin n => (i : ℕ) + 1).mapDomain σ

/-- Step 2: in `σm` the unknown `x_{σ(i)}` has the exponent `i`. -/
theorem exponents_apply (σ : Perm (Fin n)) (i : Fin n) : exponents σ (σ i) = i + 1 := by
  rw [exponents, Finsupp.mapDomain_apply_of_injective σ.injective]
  rfl

/-- Step 2: the `n!` monomials are different. -/
theorem exponents_injective : Function.Injective (exponents (n := n)) := by
  intro σ τ h
  ext i
  have h1 := exponents_apply σ i
  obtain ⟨j, hj⟩ := τ.surjective (σ i)
  rw [h, ← hj, exponents_apply τ j] at h1
  have : j = i := Fin.ext (by omega)
  rw [← hj, this]

/-- The monomial `σm`. -/
noncomputable def mono (K : Type*) [Field K] (σ : Perm (Fin n)) : MvPolynomial (Fin n) K :=
  monomial (exponents σ) 1

/-- `m` is the monomial `x_1 x_2² ⋯ x_n^n`. -/
theorem mono_one : mono K (1 : Perm (Fin n)) = ∏ i : Fin n, X i ^ ((i : ℕ) + 1) := by
  have e : exponents (1 : Perm (Fin n)) = Finsupp.equivFunOnFinite.symm fun i : Fin n => (i : ℕ) + 1 :=
    Finsupp.mapDomain_id
  rw [mono, e, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

theorem rename_mono (σ τ : Perm (Fin n)) : rename σ (mono K τ) = mono K (σ * τ) := by
  rw [mono, rename_monomial, exponents, ← Finsupp.mapDomain_comp]
  rfl

open scoped Classical in
/-- `f = ∑_{τ ∈ H} τm`. -/
noncomputable def total (K : Type*) [Field K] (H : Subgroup (Perm (Fin n))) :
    MvPolynomial (Fin n) K :=
  ∑ τ with τ ∈ H, mono K τ

open scoped Classical in
/-- `σf = ∑_{τ ∈ H} (στ)m = ∑_{ρ ∈ σH} ρm`. -/
theorem rename_total (H : Subgroup (Perm (Fin n))) (σ : Perm (Fin n)) :
    rename σ (total K H) = ∑ ρ with σ⁻¹ * ρ ∈ H, mono K ρ := by
  rw [total, map_sum]
  refine Finset.sum_bij (fun τ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro τ hτ; simpa using hτ
  · intro a _ b _ h; exact mul_left_cancel h
  · intro ρ hρ; exact ⟨σ⁻¹ * ρ, by simpa using hρ, by simp⟩
  · intro τ _; exact rename_mono σ τ

open scoped Classical in
/-- The monomials that occur in a sum of different monomials `τm`. -/
theorem coeff_total (p : Perm (Fin n) → Prop) (ρ : Perm (Fin n)) :
    (∑ τ with p τ, mono K τ).coeff (exponents ρ) = if p ρ then 1 else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp only [mono, coeff_monomial, exponents_injective.eq_iff]
  simp

/-- Step 2: `σf = f` if and only if `σH = H`, that is, if and only if `σ ∈ H`. -/
theorem group_total (H : Subgroup (Perm (Fin n))) (σ : Perm (Fin n)) :
    rename σ (total K H) = total K H ↔ σ ∈ H := by
  classical
  have coset : rename σ (total K H) = total K H ↔ ∀ ρ, σ⁻¹ * ρ ∈ H ↔ ρ ∈ H := by
    rw [rename_total]
    constructor
    · intro h ρ
      have c := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff (exponents ρ)) h
      rw [total, coeff_total, coeff_total] at c
      by_cases a : σ⁻¹ * ρ ∈ H <;> by_cases b : ρ ∈ H <;> simp_all
    · intro h
      rw [total]
      exact Finset.sum_congr (Finset.filter_congr fun ρ _ => h ρ) fun _ _ => rfl
  rw [coset]
  constructor
  · intro h
    exact (h σ).1 (by simp)
  · intro h ρ
    exact H.mul_mem_cancel_left (H.inv_mem h)

/-! ### Sums of products of different unknowns -/

/-- The sum of the products `∏_{i ∈ e} x_i` over a finite set of sets `e` of unknowns. -/
noncomputable def pol (K : Type*) [Field K] (E : Finset (Finset (Fin n))) :
    MvPolynomial (Fin n) K :=
  ∑ e ∈ E, ∏ i ∈ e, X i

theorem prod_eq (e : Finset (Fin n)) :
    (∏ i ∈ e, X i : MvPolynomial (Fin n) K) = monomial (∑ i ∈ e, Finsupp.single i 1) 1 := by
  rw [monomial_sum_one]
  rfl

theorem indicator_injective :
    Function.Injective fun e : Finset (Fin n) => ∑ i ∈ e, Finsupp.single i (1 : ℕ) := by
  intro e e' h
  ext j
  have := DFunLike.congr_fun h j
  simp only [_root_.sum_apply, Finsupp.single_apply] at this
  by_cases a : j ∈ e <;> by_cases b : j ∈ e' <;> simp_all

/-- The polynomial determines the set of its products. -/
theorem pol_injective : Function.Injective (pol K (n := n)) := by
  intro E E' h
  ext e
  have c := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff (∑ i ∈ e, Finsupp.single i 1)) h
  simp only [pol, prod_eq, MvPolynomial.coeff_sum, coeff_monomial,
    indicator_injective.eq_iff] at c
  by_cases a : e ∈ E <;> by_cases b : e ∈ E' <;> simp_all

/-- `σ` carries each set of unknowns to its image. -/
def move (σ : Perm (Fin n)) (E : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  E.image fun e => e.image σ

theorem rename_pol (σ : Perm (Fin n)) (E : Finset (Finset (Fin n))) :
    rename σ (pol K E) = pol K (move σ E) := by
  rw [pol, pol, move, map_sum, Finset.sum_image fun a _ b _ h => Finset.image_injective σ.injective h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_prod, Finset.prod_image fun a _ b _ h => σ.injective h]
  simp

/-- The values of such a sum are counted by the images of the set of products. -/
theorem ncard_values_pol (E : Finset (Finset (Fin n))) :
    (values (pol K E)).ncard = (Finset.univ.image fun σ : Perm (Fin n) => move σ E).card := by
  have : values (pol K E) =
      pol K '' (Finset.univ.image fun σ : Perm (Fin n) => move σ E : Finset _) := by
    ext f
    simp [values, rename_pol]
  rw [this, Set.ncard_image_of_injective _ pol_injective, Set.ncard_coe_finset]

/-- The example of the statement: `x_1x_2 + x_3x_4` has three values for `n = 4`. -/
theorem three_values : (values (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) K)).ncard = 3 := by
  have e : (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) K) = pol K {{0, 1}, {2, 3}} := by
    rw [pol, Finset.sum_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
  rw [e, ncard_values_pol]
  decide +kernel

/-- `grp.renaming.values.proof`. (a) The permutations that leave `f` alone form a subgroup, and the
number of values is its index. (b) Every subgroup is the group of a polynomial. Last, the example. -/
theorem values_index (K : Type*) [Field K] (n : ℕ) (_ : 1 ≤ n) :
    (∀ f : MvPolynomial (Fin n) K, ∃ H : Subgroup (Perm (Fin n)),
      (∀ σ, σ ∈ H ↔ rename σ f = f) ∧ (values f).ncard = H.index) ∧
    (∀ H : Subgroup (Perm (Fin n)), ∃ f : MvPolynomial (Fin n) K,
      ∀ σ, σ ∈ H ↔ rename σ f = f) ∧
    (values (X 0 * X 1 + X 2 * X 3 : MvPolynomial (Fin 4) K)).ncard = 3 :=
  ⟨fun f => ⟨group f, fun _ => mem_group, card_values f⟩,
    fun H => ⟨total K H, fun σ => (group_total H σ).symm⟩, three_values⟩

end Arche.Lessons.Next.N2Renaming.Values
