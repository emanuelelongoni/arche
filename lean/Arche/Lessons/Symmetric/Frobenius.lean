import Arche.Lessons.Symmetric.TabloidModules
import Arche.Lessons.Symmetric.Cauchy

/-!
# Frobenius's character formula

Certificate of `grp.symmetric.frobenius.proof`. The partition is a diagram `a` with `n` boxes and
at most `m` rows, `delta i = m - 1 - i`, and rows are numbered from `0`.
-/
namespace Arche.Lessons.Symmetric.Frobenius
open Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Classification Arche.Lessons.Symmetric.TabloidModules
open Arche.Lessons.Symmetric.CycleSums Arche.Lessons.Symmetric.Cauchy
open Arche.Lessons.Induction.Support (pr)
open Finset Module Equiv
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape f)
open Representation (IsIrreducible IntertwiningMap)
open scoped Nat
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n m : ℕ} (K : Type) [Field K]

/-- The product of the power sums `p_r` over the lengths `r` of the cycles. -/
def sums (m : ℕ) (p : G n) : MvPolynomial (Fin m) K :=
  prodCycles p fun k => ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ k

/-- The exponents `λ + δ`. -/
def expo (m : ℕ) (a : Shape n) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => a.val.rowLen i + delta i

lemma expo_apply (a : Shape n) (i : Fin m) : expo m a i = a.val.rowLen i + delta i := rfl

/-- The function that the formula defines. -/
def psi (m : ℕ) (a : Shape n) (p : G n) : K :=
  (diff (fun i : Fin m => (MvPolynomial.X i : MvPolynomial (Fin m) K)) * sums K m p).coeff
    (expo m a)

/-! ### Step 2 -/

/-- The sequence `λ + δ - wδ`. -/
def moved (a : Shape n) (w : Perm (Fin m)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => expo m a i - delta (w i)

lemma moved_apply (a : Shape n) (w : Perm (Fin m)) (i : Fin m) :
    moved a w i = a.val.rowLen i + delta i - delta (w i) := rfl

/-- No member of the sequence is negative. -/
def Fine (a : Shape n) (w : Perm (Fin m)) : Prop := ∀ i, delta (w i) ≤ expo m a i

/-- `ψ = ∑_w sgn(w) φ^{λ+δ-wδ}`. -/
lemma psi_sum (a : Shape n) (p : G n) : psi K m a p = ∑ w : Perm (Fin m),
    ((Perm.sign w : ℤ) : K) * if Fine a w then (mrep K (moved a w)).character p else 0 := by
  rw [psi, diff_sum, sum_mul, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun w _ => ?_
  let e : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => delta (w i)
  have h : ((Perm.sign w : ℤ) : MvPolynomial (Fin m) K) *
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin m) K) ^ delta (w i) =
      MvPolynomial.monomial e ((Perm.sign w : ℤ) : K) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_intCast]
    rfl
  rw [h, MvPolynomial.coeff_monomial_mul']
  by_cases g : Fine a w
  · rw [ite_eq_left g, ite_eq_left (show e ≤ expo m a from g), ← coeff_char,
      show expo m a - e = moved a w from Finsupp.ext fun _ => rfl]
    rfl
  · rw [ite_eq_right g, ite_eq_right (show ¬ e ≤ expo m a from g), mul_zero]

variable [CharZero K]

/-- The coefficients of the irreducible characters in `ψ`. -/
def mult (m : ℕ) (a b : Shape n) : ℤ := ∑ w : Perm (Fin m), (Perm.sign w : ℤ) *
  if Fine a w then (finrank K ((srep K b).IntertwiningMap (mrep K (moved a w))) : ℤ) else 0

lemma psi_mult (a : Shape n) (p : G n) :
    psi K m a p = ∑ b, (mult K m a b : K) * (srep K b).character p := by
  have h (w : Perm (Fin m)) := Multiplicity.expand (fun b : Shape n => srep K b) (irreducible K)
    (end_one K) (fun _ _ => distinct K) (fun σ => exhausted K σ) (mrep K (moved a w)) p
  rw [psi_sum]
  simp only [h, mult, Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases g : Fine a w
  · simp only [ite_eq_left g, mul_sum, Int.cast_mul, Int.cast_natCast, mul_assoc]
  · simp [ite_eq_right g]

/-- For `w ≠ 1` the sum of the first members is larger for some `i`. -/
lemma larger (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) (w : Perm (Fin m)) (hw : w ≠ 1) :
    ∃ i, top a i < ∑ j : Fin m with j.val < i, moved a w j := by
  let S := univ.filter fun i => w i ≠ i
  have hn : S.Nonempty := by
    by_contra he
    exact hw (Equiv.ext fun i => by_contra fun h => he ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  let c := S.min' hn
  have hc : w c ≠ c := (mem_filter.mp (S.min'_mem hn)).2
  have least (i) (hi : w i ≠ i) : c ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  have hwc : c < w c := lt_of_le_of_ne (least _ fun h => hc (w.injective h)) hc.symm
  have strict : a.val.rowLen c < moved a w c := by
    rw [moved_apply, delta_eq, delta_eq]
    have := (w c).isLt
    have : c.val < (w c).val := hwc
    omega
  refine ⟨c.val + 1, ?_⟩
  rw [top_sum a h]
  refine sum_lt_sum ?_ ⟨c, mem_filter.mpr ⟨mem_univ _, by omega⟩, strict⟩
  intro i hi
  have hi := (mem_filter.mp hi).2
  by_cases g : w i = i
  · rw [moved_apply, g, Nat.add_sub_cancel]
  · rw [show i = c from le_antisymm (Fin.le_def.mpr (by omega)) (least i g)]
    exact strict.le

lemma zero_of_none {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K (G n) V) (σ : Representation K (G n) W)
    (h : ∀ g : ρ.IntertwiningMap σ, ¬ g ≠ 0) : finrank K (ρ.IntertwiningMap σ) = 0 := by
  have : Subsingleton (ρ.IntertwiningMap σ) := subsingleton_of_forall_eq 0 fun g => not_not.mp (h g)
  exact finrank_eq_zero_of_subsingleton _ _

lemma none (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) (w : Perm (Fin m)) (hw : w ≠ 1) :
    finrank K ((srep K a).IntertwiningMap (mrep K (moved a w))) = 0 := by
  obtain ⟨i, hi⟩ := larger a h w hw
  exact zero_of_none K _ _ fun g ne => (dominates K g ne i).not_gt hi

/-- `grp.symmetric.frobenius.proof`, step 2: the character `χ^λ` occurs once in `ψ`. -/
theorem mult_self (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) : mult K m a a = 1 := by
  rw [mult, sum_eq_single_of_mem 1 (mem_univ _)]
  · have fine : Fine a (1 : Perm (Fin m)) := fun i => by
      rw [expo_apply, Perm.one_apply]
      omega
    have e : ⇑(moved a (1 : Perm (Fin m))) = fun i : Fin m => a.val.rowLen i := by
      funext i
      rw [moved_apply, Perm.one_apply, Nat.add_sub_cancel]
    rw [ite_eq_left fine, e, once K a h]
    simp
  · intro w _ hw
    by_cases fine : Fine a w
    · rw [ite_eq_left fine, none K a h w hw, Nat.cast_zero, mul_zero]
    · rw [ite_eq_right fine, mul_zero]

/-! ### Step 3 -/

/-- The product of two values of `ψ` is one coefficient in the variables `x` and `y`. -/
lemma psi_square (a : Shape n) (p : G n) : psi K m a p * psi K m a p⁻¹ =
    pick K (expo m a) (expo m a) (diff (xs K) * diff (ys K) *
      prodCycles p fun r => ∑ q : Fin m × Fin m, (xs K q.1 * ys K q.2) ^ r) := by
  have inv : psi K m a p⁻¹ = psi K m a p := by rw [psi, sums, prod_inv]; rfl
  rw [inv, psi, ← pick_mul]
  refine congrArg (pick K (expo m a) (expo m a)) ?_
  rw [map_mul, map_mul, diff_hom, diff_hom, sums, prod_hom, prod_hom, mul_mul_mul_comm,
    ← prod_mul]
  simp only [map_sum, map_pow, MvPolynomial.map_X]
  refine congrArg₂ (· * ·) rfl (congrArg (prodCycles p) (funext fun r => ?_))
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  simp only [mul_pow]
  rfl

/-- `grp.symmetric.frobenius.proof`, step 3. -/
theorem length (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) :
    pr (psi K m a) (psi K m a) = 1 := by
  have sum : ∑ i, expo m a i = n + ∑ i : Fin m, i.val := by
    simp only [expo_apply]
    rw [sum_add_distrib, sum_delta, rows_sum a h]
  have inj : Function.Injective (expo m a) := by
    have desc : StrictAnti (expo m a) := by
      intro i j l
      have := a.val.rowLen_anti i j (le_of_lt l)
      rw [expo_apply, expo_apply, delta_eq, delta_eq]
      have := j.isLt
      have : i.val < j.val := l
      omega
    exact desc.injective
  have key := pick_cauchy K (expo m a) inj n sum
  have gen : ∏ i, ∏ j, Cauchy.G K (m := m) i j =
      means fun r => ∑ q : Fin m × Fin m, (xs K q.1 * ys K q.2) ^ r := by
    rw [means_power_sums, ← univ_product_univ, prod_product]
    rfl
  rw [gen, means, PowerSeries.coeff_mk, mul_smul_comm, map_rat_smul, mul_sum, map_sum] at key
  simp only [← psi_square] at key
  rw [← key]
  unfold pr
  rw [card_G, Rat.smul_def]
  push_cast
  congr 1
  exact sum_congr (by congr!) fun _ _ => rfl

/-! ### Step 4 -/

lemma pr_sum (c d : Shape n → K) :
    pr (fun p => ∑ b, c b * (srep K b).character p) (fun p => ∑ b, d b * (srep K b).character p) =
      ∑ b, c b * d b := by
  have orth (b e : Shape n) : pr (srep K b).character (srep K e).character =
      if b = e then 1 else 0 := by
    have := irreducible K b
    have := irreducible K e
    rw [Induction.Support.pr_char, Multiplicity.hom_irr _ _ (end_one K e)]
    by_cases h : b = e
    · subst h
      rw [ite_eq_left ⟨Representation.Equiv.refl _⟩, ite_eq_left rfl, Nat.cast_one]
    · rw [ite_eq_right fun g => h (distinct K g).symm, ite_eq_right h, Nat.cast_zero]
  have bil : pr (fun p => ∑ b, c b * (srep K b).character p)
      (fun p => ∑ b, d b * (srep K b).character p) =
      ∑ b, ∑ e, c b * d e * pr (srep K b).character (srep K e).character := by
    unfold pr
    simp only [sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun p _ => ?_
    ring
  rw [bil]
  simp [orth]

/-- **`grp.symmetric.frobenius.proof`.** Let `K` be a field of characteristic `0`, `a` a partition
of `n` into at most `m` parts and `p` a permutation. The value of the character of `S^a` at `p` is
the coefficient of `∏ x_i^(a_i + m - 1 - i)`, with `i` from `0` to `m - 1`, in
`∏_{i<j} (x_i - x_j)` times the product of the power sums `x_0^r + ⋯ + x_{m-1}^r` over the lengths
`r` of the cycles of `p`, fixed points included. -/
theorem frobenius (a : Shape n) (h : ∀ i, m ≤ i → a.val.rowLen i = 0) (p : G n) :
    (srep K a).character p =
      ((∏ i : Fin m, ∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin m) K)) *
        (p.partition.parts.map fun r => ∑ i : Fin m, (MvPolynomial.X i) ^ r).prod).coeff
          (Finsupp.equivFunOnFinite.symm fun i : Fin m => a.val.rowLen i + (m - 1 - i.val)) := by
  have e : psi K m a = fun p => ∑ b, (mult K m a b : K) * (srep K b).character p :=
    funext (psi_mult K a)
  have one := length K a h
  rw [e, pr_sum] at one
  have one : ∑ b, mult K m a b * mult K m a b = 1 := by exact_mod_cast one
  rw [← add_sum_erase _ _ (mem_univ a), mult_self K a h] at one
  have zero (b : Shape n) (hb : b ≠ a) : mult K m a b = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (mult K m a b)).mp
      (show ∑ b ∈ univ.erase a, mult K m a b * mult K m a b = 0 by omega) b
      (mem_erase.mpr ⟨hb, mem_univ _⟩)
    exact mul_self_eq_zero.mp this
  have result : psi K m a p = (srep K a).character p := by
    rw [psi_mult, sum_eq_single_of_mem a (mem_univ _) fun b _ hb => by
      rw [zero b hb, Int.cast_zero, zero_mul], mult_self K a h, Int.cast_one, one_mul]
  rw [← result, psi]
  congr 1
  ext i
  rw [expo_apply, delta_eq]
  rfl

end
end Arche.Lessons.Symmetric.Frobenius
