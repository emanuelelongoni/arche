import Mathlib
import Arche.Lessons.First.W8Whole.Minimal

/-!
# Whole numbers have powers with a common denominator

Certifies `nt.whole.powers.proof`. The number `α` is algebraic, `m` is its minimal polynomial and `n`
is the degree of `m`. Mathlib's criterion for integral elements by finitely generated modules is not
used: the proof writes down the equation of `α`.
-/

namespace Arche.Lessons.First.W8Whole.Powers

open Polynomial Submodule Arche.Lessons.First.W7Extensions.OneElement
open Arche.Lessons.First.W8Whole.Minimal
open scoped IntermediateField

variable {α : ℂ} {m : ℚ[X]} {n : ℕ}

/-! ### Step 1 -/

/-- The coefficients of a rational polynomial have a common denominator. -/
theorem common_denominator (m : ℚ[X]) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = c * m.coeff i := by
  refine ⟨∏ i ∈ m.support, (m.coeff i).den, Finset.prod_pos fun i _ => (m.coeff i).den_pos, ?_⟩
  intro i
  by_cases hi : i ∈ m.support
  · obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => (m.coeff i).den) hi
    refine ⟨d * (m.coeff i).num, ?_⟩
    rw [hd]
    push_cast
    linear_combination (-(d : ℚ)) * Rat.mul_den_eq_num (m.coeff i)
  · exact ⟨0, by simp [notMem_support_iff.1 hi]⟩

/-- Step 1, which is part (a). The equation `c αⁿ + c_{n-1} α^{n-1} + ⋯ + c₀ = 0` is multiplied by
`c^{n-1}`. This is an equation of `cα` with integer coefficients and leading coefficient 1. -/
theorem step1 (hm : Generates α m) : ∃ c : ℤ, 1 ≤ c ∧ IsIntegral ℤ ((c : ℂ) * α) := by
  obtain ⟨c, hc, hz⟩ := common_denominator m
  choose z hz using hz
  obtain ⟨d, hd⟩ : ∃ d, m.natDegree = d + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    not_unit hm (by rw [hm.1.natDegree_eq_zero.1 h]; exact isUnit_one)
  -- the equation of `α` with integer coefficients
  have h1 : (c : ℂ) * α ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), (z i : ℂ) * α ^ i = 0 := by
    have h := root hm
    rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hm.1.coeff_natDegree, one_smul,
      hd] at h
    have h' := congrArg (fun w => (c : ℂ) * w) h
    simp only [mul_add, mul_zero, Finset.mul_sum] at h'
    rw [add_comm, ← h']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (z i : ℂ) = c * (m.coeff i : ℂ) := by exact_mod_cast congrArg (Rat.cast (K := ℂ)) (hz i)
    rw [this, Algebra.smul_def, eq_ratCast]
    ring
  -- the equation of `cα`
  let q : ℤ[X] := ∑ i ∈ Finset.range (d + 1), C ((c : ℤ) ^ (d - i) * z i) * X ^ i
  have hq : q.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  refine ⟨c, by exact_mod_cast hc, X ^ (d + 1) + q, monic_X_pow_add hq, ?_⟩
  have h2 : eval₂ (algebraMap ℤ ℂ) (((c : ℤ) : ℂ) * α) (X ^ (d + 1) + q)
      = (c : ℂ) ^ d * ((c : ℂ) * α ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), (z i : ℂ) * α ^ i) := by
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, mul_add, Finset.mul_sum]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← Nat.sub_add_cancel hi, pow_add (c : ℂ), Nat.sub_add_cancel hi]
      ring
  rw [h2, h1, mul_zero]

/-! ### Step 2 -/

/-- The powers of `α` below the degree are independent over `ℚ`. -/
theorem independent (hm : Generates α m) (hn : m.natDegree = n) :
    LinearIndependent ℚ fun j : Fin n => α ^ (j : ℕ) := by
  subst hn
  have h := (powers hm).linearIndependent.map' (ℚ⟮α⟯.val.toLinearMap)
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  convert h using 1
  funext j
  exact (powers_apply hm j).symm

/-- The list of rational coordinates of a number in `ℚ(α)` exists and is unique. -/
theorem coordinates (hm : Generates α m) (hn : m.natDegree = n) {y : ℂ} (hy : y ∈ ℚ⟮α⟯) :
    ∃! x : Fin n → ℚ, y = ∑ j, (x j : ℂ) * α ^ (j : ℕ) := by
  have hli := independent hm hn
  subst hn
  refine ⟨fun j => (powers hm).repr ⟨y, hy⟩ j, ?_, fun x hx => ?_⟩
  · have h := congrArg (Subtype.val : ℚ⟮α⟯ → ℂ) ((powers hm).sum_repr ⟨y, hy⟩)
    simpa [powers_apply, Algebra.smul_def] using h.symm
  · have h' : ∑ j, (powers hm).repr ⟨y, hy⟩ j • α ^ (j : ℕ) = ∑ j, x j • α ^ (j : ℕ) := by
      rw [show ∑ j, x j • α ^ (j : ℕ) = y by rw [hx]; simp [Algebra.smul_def]]
      have h := congrArg ℚ⟮α⟯.val ((powers hm).sum_repr ⟨y, hy⟩)
      rw [map_sum] at h
      simpa only [IntermediateField.coe_val, IntermediateField.coe_smul, powers_apply] using h
    funext j
    exact (congrFun (linearIndependent_iff_injective_fintypeLinearCombination.1 hli h') j).symm

theorem unique (hm : Generates α m) (hn : m.natDegree = n) {x y : Fin n → ℚ}
    (h : ∑ j, (x j : ℂ) * α ^ (j : ℕ) = ∑ j, (y j : ℂ) * α ^ (j : ℕ)) : x = y :=
  linearIndependent_iff_injective_fintypeLinearCombination.1 (independent hm hn)
    (by simpa [Fintype.linearCombination_apply, Algebra.smul_def] using h)

/-- The sums of integer multiples of `1, α, …, α^{n-1}`. -/
def low (α : ℂ) (n : ℕ) : Submodule ℤ ℂ := span ℤ (Set.range fun j : Fin n => α ^ (j : ℕ))

theorem mem_low {y : ℂ} : y ∈ low α n ↔ ∃ z : Fin n → ℤ, y = ∑ j, (z j : ℂ) * α ^ (j : ℕ) := by
  rw [low, mem_span_range_iff_exists_fun]
  simp only [zsmul_eq_mul, eq_comm]

theorem pow_low {j : ℕ} (hj : j < n) : α ^ j ∈ low α n := subset_span ⟨⟨j, hj⟩, rfl⟩

/-- By `nt.whole.minimal`, `αⁿ` is a combination of lower powers with integer coefficients. -/
theorem top_low (hm : Generates α m) (hn : m.natDegree = n) (ha : IsIntegral ℤ α) :
    α ^ n ∈ low α n := by
  choose c hc using ((minimal α ⟨m, hm.1.ne_zero, root hm⟩).2 m hm).1.1 ha
  have h := root hm
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.1.coeff_natDegree, one_smul, hn] at h
  rw [eq_neg_of_add_eq_zero_right h]
  refine neg_mem (sum_mem fun j hj => ?_)
  rw [← hc j, Int.cast_smul_eq_zsmul]
  exact smul_mem _ _ (pow_low (Finset.mem_range.1 hj))

/-- Multiply an integer combination of the low powers by `α` and replace `αⁿ`. -/
theorem mul_low (h : α ^ n ∈ low α n) {y : ℂ} (hy : y ∈ low α n) : α * y ∈ low α n := by
  induction hy using span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    change α * α ^ (j : ℕ) ∈ _
    rw [← pow_succ']
    rcases Nat.lt_or_ge (j + 1) n with hj | hj
    · exact pow_low hj
    · rwa [show (j : ℕ) + 1 = n by omega]
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact smul_mem _ _ hx

/-- Step 2, by induction on `k`: each power of an algebraic integer `α` is a combination of the
powers below `n` with integer coefficients. -/
theorem step2 (hm : Generates α m) (hn : m.natDegree = n) (ha : IsIntegral ℤ α) (k : ℕ) :
    α ^ k ∈ low α n := by
  have hpos : 0 < n := by
    rw [← hn]
    exact Nat.pos_of_ne_zero fun h =>
      not_unit hm (by rw [hm.1.natDegree_eq_zero.1 h]; exact isUnit_one)
  induction k with
  | zero => exact pow_low hpos
  | succ k ih => rw [pow_succ']; exact mul_low (top_low hm hn ha) ih

/-! ### Step 3 -/

/-- The group `A` of all sums of integer multiples of powers of `α`. -/
def group (α : ℂ) : Submodule ℤ ℂ := span ℤ (Set.range fun k : ℕ => α ^ k)

/-- Step 3. With one denominator `N` the group `A` lies in the group with the basis
`1/N, α/N, …, α^{n-1}/N`. So it is generated by finitely many elements, by the theorem on aligned
bases (Mathlib's `Submodule.smithNormalForm`). -/
theorem step3 (hm : Generates α m) (hn : m.natDegree = n) {x : ℕ → Fin n → ℚ}
    (hx : ∀ k, α ^ k = ∑ j, (x k j : ℂ) * α ^ (j : ℕ)) {N : ℤ} (hN : 1 ≤ N)
    (h : ∀ k j, ∃ z : ℤ, (z : ℚ) = N * x k j) :
    ∃ (r : ℕ) (g : Fin r → ℂ), span ℤ (Set.range g) = group α := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let v : Fin n → ℂ := fun j => (N : ℚ)⁻¹ • α ^ (j : ℕ)
  have hv : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℚ v :=
      (independent hm hn).units_smul fun _ => (Units.mk0 (N : ℚ) hN0)⁻¹
    exact h1.restrict_scalars (by
      intro a b hab
      simpa using hab)
  let F := span ℤ (Set.range v)
  have hAF : group α ≤ F := by
    refine span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    change α ^ k ∈ F
    choose z hz using h k
    rw [hx k]
    refine sum_mem fun j _ => ?_
    have : (x k j : ℂ) * α ^ (j : ℕ) = z j • v j := by
      have hz' : (z j : ℂ) = N * (x k j : ℂ) := by
        exact_mod_cast congrArg (Rat.cast (K := ℂ)) (hz j)
      simp only [v, zsmul_eq_mul, Rat.smul_def, hz', Rat.cast_inv, Rat.cast_intCast]
      field_simp
    rw [this]
    exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
  obtain ⟨r, s⟩ := Submodule.smithNormalForm (Module.Basis.span hv) ((group α).comap F.subtype)
  refine ⟨r, fun i => ((s.bN i : F) : ℂ), ?_⟩
  have h2 := congrArg (Submodule.map (F.subtype ∘ₗ ((group α).comap F.subtype).subtype))
    s.bN.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_comp,
    Submodule.range_subtype, Submodule.map_comap_subtype, inf_eq_right.2 hAF] at h2
  exact h2

/-! ### Step 4 -/

/-- An element of `A` is an integer combination of finitely many powers. -/
theorem finitely_many {y : ℂ} (hy : y ∈ group α) : ∃ D, y ∈ low α D := by
  have mono {D E : ℕ} (h : D ≤ E) : low α D ≤ low α E :=
    span_le.2 (by rintro _ ⟨j, rfl⟩; exact pow_low (j.2.trans_le h))
  induction hy using span_induction with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨k + 1, pow_low (Nat.lt_succ_self k)⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨D, hD⟩ := hx
    obtain ⟨E, hE⟩ := hy
    exact ⟨max D E, add_mem (mono (le_max_left _ _) hD) (mono (le_max_right _ _) hE)⟩
  | smul c x _ hx => obtain ⟨D, hD⟩ := hx; exact ⟨D, smul_mem _ _ hD⟩

/-- Step 4. If `A` is generated by `g₁, …, g_r`, a power `α^D` beyond all exponents that occur in the
`gᵢ` is an integer combination of lower powers. This is an equation of `α`. -/
theorem step4 {r : ℕ} {g : Fin r → ℂ} (hg : span ℤ (Set.range g) = group α) : IsIntegral ℤ α := by
  have h1 (i : Fin r) : ∃ D, g i ∈ low α D :=
    finitely_many (hg ▸ subset_span (Set.mem_range_self i))
  choose E hE using h1
  let D := Finset.univ.sup E + 1
  have h2 : group α ≤ low α D := by
    rw [← hg, span_le]
    rintro _ ⟨i, rfl⟩
    refine (span_le.2 ?_ : low α (E i) ≤ low α D) (hE i)
    rintro _ ⟨j, rfl⟩
    have := Finset.le_sup (f := E) (Finset.mem_univ i)
    exact pow_low (by have := j.2; omega)
  obtain ⟨z, hz⟩ := mem_low.1 (h2 (subset_span ⟨D, rfl⟩ : α ^ D ∈ group α))
  let q : ℤ[X] := ∑ j : Fin D, C (z j) * X ^ (j : ℕ)
  have hq : q.degree < (D : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  refine ⟨X ^ D - q, monic_X_pow_sub hq, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_finsetSum, hz, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [eval₂_mul, eval₂_C, eval₂_X_pow, eq_intCast]

/-- `nt.whole.powers.proof`. Let `α` be algebraic, with a minimal polynomial `m` of degree `n`.
(a) A positive integer multiple of `α` is an algebraic integer. (b) Each power of `α` has exactly one
list of rational coordinates `x k 0, …, x k (n-1)`. For these lists, `α` is an algebraic integer
exactly if one integer `N ≥ 1` makes all `N x k j` integers, and then all `x k j` are integers. -/
theorem whole_powers (hm : Generates α m) (hn : m.natDegree = n) :
    (∃ c : ℤ, 1 ≤ c ∧ IsIntegral ℤ ((c : ℂ) * α)) ∧
    (∀ k : ℕ, ∃! x : Fin n → ℚ, α ^ k = ∑ j, (x j : ℂ) * α ^ (j : ℕ)) ∧
    ∀ x : ℕ → Fin n → ℚ, (∀ k, α ^ k = ∑ j, (x k j : ℂ) * α ^ (j : ℕ)) →
      (IsIntegral ℤ α ↔ ∃ N : ℤ, 1 ≤ N ∧ ∀ k j, ∃ z : ℤ, (z : ℚ) = N * x k j) ∧
      (IsIntegral ℤ α → ∀ k j, ∃ z : ℤ, (z : ℚ) = x k j) := by
  refine ⟨step1 hm, fun k => coordinates hm hn
    (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) k), fun x hx => ?_⟩
  have whole (ha : IsIntegral ℤ α) (k : ℕ) (j : Fin n) : ∃ z : ℤ, (z : ℚ) = x k j := by
    obtain ⟨z, hz⟩ := mem_low.1 (step2 hm hn ha k)
    refine ⟨z j, congrFun (unique hm hn (x := fun j => (z j : ℚ)) ?_) j⟩
    rw [← hx k, hz]
    simp
  refine ⟨⟨fun ha => ⟨1, le_rfl, fun k j => ?_⟩, ?_⟩, whole⟩
  · simpa using whole ha k j
  · rintro ⟨N, hN, h⟩
    obtain ⟨r, g, hg⟩ := step3 hm hn hx hN h
    exact step4 hg

/-- The last sentence of `nt.whole.powers`, the case `n = 1`: if the powers of a rational number have
a common denominator, the number is an integer. -/
theorem fraction (q : ℚ) (N : ℤ) (hN : 1 ≤ N) (h : ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = N * q ^ k) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hm : Generates (K := ℚ) (q : ℂ) (X - C q) :=
    generates_of_irreducible (monic_X_sub_C q) (irreducible_X_sub_C q) (by simp)
  have hb := ((whole_powers hm (natDegree_X_sub_C q)).2.2 (fun k _ => q ^ k) (by simp)).1.2
    ⟨N, hN, fun k _ => h k⟩
  exact Arche.Lessons.Characters.Integers.integers.2.2 q hb

end Arche.Lessons.First.W8Whole.Powers
