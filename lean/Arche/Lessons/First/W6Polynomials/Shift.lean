import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-!
# Polynomials as the maps made from a shift

Certificate for `ring.free.shift.proof`.  The ring `R` has a `1` and need not be commutative.
The group `F` of the sequences with only finitely many entries other than `0` is `ℕ →₀ R`, and `End(F)` is `AddMonoid.End (ℕ →₀ R)`:
additive maps, added by values and multiplied by composition.  The product of these sequences is defined
here by its entries, and the laws of a ring are carried over from the maps.
-/

namespace Arche.Lessons.First.W6Polynomials.Shift

open Finset

variable {R : Type*} [Ring R]

/-- `λ_a`: multiply every entry by `a` from the left. -/
noncomputable def lam (a : R) : AddMonoid.End (ℕ →₀ R) :=
  AddMonoidHom.mk' (fun c => c.mapRange (fun x => a * x) (mul_zero a))
    fun c d => by ext k; simp [mul_add]

/-- The entries of the shifted sequence. -/
def shiftFun (c : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => c k

/-- `σ`: the shift `(c₀, c₁, …) ↦ (0, c₀, c₁, …)`. -/
noncomputable def shift : AddMonoid.End (ℕ →₀ R) :=
  AddMonoidHom.mk'
    (fun c => Finsupp.onFinset (c.support.image (· + 1)) (shiftFun c) (by
      rintro (_ | k) h
      · exact absurd rfl h
      · exact mem_image_of_mem _ (Finsupp.mem_support_iff.2 h)))
    fun c d => by
      ext k
      rcases k with _ | k <;> simp [shiftFun]

/-- The sequence `e = (1, 0, 0, …)`. -/
noncomputable def e : ℕ →₀ R := Finsupp.single 0 1

theorem lam_apply (a : R) (c : ℕ →₀ R) (k : ℕ) : lam a c k = a * c k := rfl

theorem shift_zero (c : ℕ →₀ R) : shift c 0 = 0 := rfl

theorem shift_succ (c : ℕ →₀ R) (k : ℕ) : shift c (k + 1) = c k := rfl

/-! Step 1: the rules for the generators, read off in each entry. -/

theorem lam_add (a b : R) : lam a + lam b = lam (a + b) := by
  ext1 c; ext k; exact (add_mul a b (c k)).symm

theorem lam_mul (a b : R) : lam a * lam b = lam (a * b) := by
  ext1 c; ext k; exact (mul_assoc a b (c k)).symm

theorem lam_one : lam (1 : R) = 1 := by
  ext1 c; ext k; exact one_mul (c k)

theorem shift_lam (a : R) : shift * lam a = lam a * shift := by
  ext1 c; ext k
  rcases k with _ | k
  · exact (mul_zero a).symm
  · rfl

theorem lam_zero : lam (0 : R) = 0 := by
  ext1 c; ext k; exact zero_mul (c k)

theorem lam_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    lam (∑ i ∈ s, f i) = ∑ i ∈ s, lam (f i) :=
  map_sum (AddMonoidHom.mk' (lam (R := R)) fun a b => (lam_add a b).symm) f s

theorem pow_lam (i : ℕ) (b : R) : shift ^ i * lam b = lam b * shift ^ i :=
  ((show Commute shift (lam b) from shift_lam b).pow_left i).eq

/-- Step 2: the product of two terms. -/
theorem term_mul (a b : R) (i j : ℕ) :
    (lam a * shift ^ i) * (lam b * shift ^ j) = lam (a * b) * shift ^ (i + j) := by
  rw [mul_assoc, ← mul_assoc (shift ^ i), pow_lam, mul_assoc, ← pow_add, ← mul_assoc, lam_mul]

/-- The map `λ_{a₀} + λ_{a₁}σ + ⋯ + λ_{aₙ}σⁿ`. -/
noncomputable def form (n : ℕ) (a : ℕ → R) : AddMonoid.End (ℕ →₀ R) :=
  ∑ i ∈ range (n + 1), lam (a i) * shift ^ i

/-- The coefficients `a₀, …, aₙ`, followed by zeros. -/
def cut (n : ℕ) (a : ℕ → R) (k : ℕ) : R := if k ≤ n then a k else 0

/-- Step 2: terms with the coefficient `0` may be added. -/
theorem form_pad {n N : ℕ} (h : n ≤ N) (a : ℕ → R) : form n a = form N (cut n a) := by
  unfold form
  rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ h)) fun i _ hi => ?_]
  · refine sum_congr rfl fun i hi => ?_
    rw [cut, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  · rw [cut, ite_eq_right fun h' => hi (mem_range.2 (Nat.lt_succ_of_le h')), lam_zero, zero_mul]

theorem form_add (n : ℕ) (a b : ℕ → R) : form n a + form n b = form n fun i => a i + b i := by
  simp only [form, ← sum_add_distrib, ← add_mul, lam_add]

theorem form_neg (n : ℕ) (a : ℕ → R) : -form n a = form n fun i => -a i :=
  neg_eq_of_add_eq_zero_right (by
    rw [form_add]
    exact sum_eq_zero fun i _ => by beta_reduce; rw [add_neg_cancel, lam_zero, zero_mul])

/-- Step 2: multiplying out and collecting the terms with `i + j = k`. -/
theorem form_mul (n m : ℕ) (a b : ℕ → R) :
    form n a * form m b
      = form (n + m) fun k => ∑ x ∈ antidiagonal k, cut n a x.1 * cut m b x.2 := by
  have h₁ : form n a * form m b = ∑ x ∈ range (n + 1) ×ˢ range (m + 1),
      lam (cut n a x.1 * cut m b x.2) * shift ^ (x.1 + x.2) := by
    rw [form_pad le_rfl a, form_pad le_rfl b, form, form, sum_mul_sum, sum_product]
    simp only [term_mul]
  rw [h₁, ← sum_fiberwise_of_maps_to (t := range (n + m + 1)) (g := fun x => x.1 + x.2)]
  · refine sum_congr rfl fun k _ => ?_
    rw [lam_sum, sum_mul]
    refine (sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]).trans
      (sum_subset (fun x hx => mem_antidiagonal.2 (mem_filter.1 hx).2) fun x hx hx' => ?_)
    have : ¬(x.1 ≤ n ∧ x.2 ≤ m) := fun h => hx' (mem_filter.2
      ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, mem_antidiagonal.1 hx⟩)
    have h0 : cut n a x.1 * cut m b x.2 = 0 := by
      by_cases h : x.1 ≤ n
      · rw [cut, cut, ite_eq_right fun h' => this ⟨h, h'⟩, mul_zero]
      · rw [cut, ite_eq_right h, zero_mul]
    rw [h0, lam_zero, zero_mul]
  · intro x hx
    have := mem_product.1 hx
    have h1 := mem_range.1 this.1
    have h2 := mem_range.1 this.2
    exact mem_range.2 (by omega)

/-- Part (a): the maps of the given form are a subring `P` of `End(F)`. -/
def P (R : Type*) [Ring R] : Subring (AddMonoid.End (ℕ →₀ R)) where
  carrier := {T | ∃ (n : ℕ) (a : ℕ → R), T = form n a}
  add_mem' := by
    rintro _ _ ⟨n, a, rfl⟩ ⟨m, b, rfl⟩
    exact ⟨max n m, _, by
      rw [form_pad (le_max_left n m) a, form_pad (le_max_right n m) b, form_add]⟩
  neg_mem' := by
    rintro _ ⟨n, a, rfl⟩
    exact ⟨n, _, form_neg n a⟩
  mul_mem' := by
    rintro _ _ ⟨n, a, rfl⟩ ⟨m, b, rfl⟩
    exact ⟨n + m, _, form_mul n m a b⟩
  one_mem' := ⟨0, fun _ => 1, by simp [form, lam_one]⟩
  zero_mem' := ⟨0, fun _ => 0, by simp [form, lam_zero]⟩

/-- Step 3: `σ^i(e)` has the entry `1` at the place `i` and `0` elsewhere. -/
theorem shift_pow_e (i k : ℕ) : (shift ^ i) (e : ℕ →₀ R) k = if k = i then 1 else 0 := by
  induction i generalizing k with
  | zero =>
    show (Finsupp.single 0 1 : ℕ →₀ R) k = _
    simp only [Finsupp.single_apply]
  | succ i ih =>
    rw [pow_succ']
    rcases k with _ | k
    · rw [ite_eq_right (Nat.succ_ne_zero i).symm]; rfl
    · exact (ih k).trans (if_congr Nat.succ_inj.symm rfl rfl)

/-- Step 3: the map sends `e` to the sequence of its coefficients. -/
theorem form_e (n : ℕ) (a : ℕ → R) (k : ℕ) : form n a e k = cut n a k := by
  have h : form n a e k = ∑ i ∈ range (n + 1), a i * (shift ^ i) (e : ℕ →₀ R) k := by
    exact map_sum (AddMonoidHom.mk' (fun T : AddMonoid.End (ℕ →₀ R) => T e k) fun _ _ => rfl)
      (fun i => lam (a i) * shift ^ i) (range (n + 1))
  rw [h, cut]
  simp only [shift_pow_e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff]

/-- Step 3: every sequence occurs. -/
theorem exists_form (c : ℕ →₀ R) : ∃ T ∈ P R, T e = c := by
  refine ⟨_, ⟨c.support.sup id, c, rfl⟩, ?_⟩
  ext k
  rw [form_e, cut]
  split_ifs with h
  · rfl
  · by_contra h0
    exact h (le_sup (f := id) (Finsupp.mem_support_iff.2 (Ne.symm h0)))

/-- Step 3: the sequence determines the coefficients, and these determine the map. -/
theorem form_injective {T U : AddMonoid.End (ℕ →₀ R)} (hT : T ∈ P R) (hU : U ∈ P R)
    (h : T e = U e) : T = U := by
  obtain ⟨n, a, rfl⟩ := hT
  obtain ⟨m, b, rfl⟩ := hU
  have hc : cut n a = cut m b := by
    funext k
    rw [← form_e, ← form_e, h]
  rw [form_pad (le_max_left n m) a, form_pad (le_max_right n m) b, hc]

/-- The product of sequences, `c_k = ∑_{i+j=k} a_i b_j`. -/
noncomputable def seqMul (c d : ℕ →₀ R) : ℕ →₀ R :=
  Finsupp.onFinset (range (c.support.sup id + d.support.sup id + 1))
    (fun k => ∑ x ∈ antidiagonal k, c x.1 * d x.2) (by
      intro k hk
      obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero hk
      have h1 : x.1 ≤ c.support.sup id :=
        le_sup (f := id) (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h))
      have h2 : x.2 ≤ d.support.sup id :=
        le_sup (f := id) (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h))
      have := mem_antidiagonal.1 hx
      exact mem_range.2 (by omega))

theorem seqMul_apply (c d : ℕ →₀ R) (k : ℕ) :
    seqMul c d k = ∑ x ∈ antidiagonal k, c x.1 * d x.2 := rfl

/-- Step 3: products of maps become products of sequences. -/
theorem mul_e {T U : AddMonoid.End (ℕ →₀ R)} (hT : T ∈ P R) (hU : U ∈ P R) :
    (T * U) e = seqMul (T e) (U e) := by
  obtain ⟨n, a, rfl⟩ := hT
  obtain ⟨m, b, rfl⟩ := hU
  ext k
  rw [form_mul, form_e, seqMul_apply]
  simp only [form_e]
  rw [cut]
  split_ifs with h
  · rfl
  · refine (sum_eq_zero fun x hx => ?_).symm
    have := mem_antidiagonal.1 hx
    by_cases h1 : x.1 ≤ n
    · rw [cut, cut, ite_eq_right (show ¬x.2 ≤ m by omega), mul_zero]
    · rw [cut, ite_eq_right h1, zero_mul]

/-- Part (c): the laws of a ring pass from `P` to the sequences. -/
@[reducible] noncomputable def seqRing (R : Type*) [Ring R] : Ring (ℕ →₀ R) :=
  { (inferInstance : AddCommGroup (ℕ →₀ R)) with
    mul := seqMul
    one := e
    mul_assoc := fun a b c => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      obtain ⟨B, hB, rfl⟩ := exists_form b
      obtain ⟨C, hC, rfl⟩ := exists_form c
      show seqMul (seqMul _ _) _ = seqMul _ (seqMul _ _)
      rw [← mul_e hA hB, ← mul_e (mul_mem hA hB) hC, ← mul_e hB hC, ← mul_e hA (mul_mem hB hC),
        mul_assoc]
    one_mul := fun a => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      exact (mul_e (one_mem _) hA).symm.trans (by rw [one_mul])
    mul_one := fun a => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      exact (mul_e hA (one_mem _)).symm.trans (by rw [mul_one])
    left_distrib := fun a b c => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      obtain ⟨B, hB, rfl⟩ := exists_form b
      obtain ⟨C, hC, rfl⟩ := exists_form c
      show seqMul _ (B e + C e) = seqMul _ _ + seqMul _ _
      rw [← mul_e hA hB, ← mul_e hA hC]
      exact (mul_e hA (add_mem hB hC)).symm.trans (by rw [mul_add]; rfl)
    right_distrib := fun a b c => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      obtain ⟨B, hB, rfl⟩ := exists_form b
      obtain ⟨C, hC, rfl⟩ := exists_form c
      show seqMul (A e + B e) _ = seqMul _ _ + seqMul _ _
      rw [← mul_e hA hC, ← mul_e hB hC]
      exact (mul_e (add_mem hA hB) hC).symm.trans (by rw [add_mul]; rfl)
    zero_mul := fun a => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      exact (mul_e (zero_mem _) hA).symm.trans (by rw [zero_mul]; rfl)
    mul_zero := fun a => by
      obtain ⟨A, hA, rfl⟩ := exists_form a
      exact (mul_e hA (zero_mem _)).symm.trans (by rw [mul_zero]; rfl) }

/-- `ring.free.shift.proof`.  Step 1 and the parts (a), (b), (c). -/
theorem certificate (R : Type*) [Ring R] :
    -- Step 1
    ((∀ a b : R, lam a + lam b = lam (a + b)) ∧ (∀ a b : R, lam a * lam b = lam (a * b)) ∧
      lam (1 : R) = 1 ∧ ∀ a : R, shift * lam a = lam a * shift) ∧
    -- (a) the maps of the given form are the elements of a subring
    (∃ Q : Subring (AddMonoid.End (ℕ →₀ R)),
      (∀ T, T ∈ Q ↔ ∃ (n : ℕ) (a : ℕ → R), T = ∑ i ∈ range (n + 1), lam (a i) * shift ^ i) ∧
      -- (b) evaluation at `e` is bijective, with the stated values and products
      Function.Bijective (fun T : Q => (T : AddMonoid.End (ℕ →₀ R)) e) ∧
      ∀ T ∈ Q, ∀ U ∈ Q, ∀ k,
        (T * U) e k = ∑ x ∈ antidiagonal k, T e x.1 * U e x.2) ∧
    (∀ (n : ℕ) (a : ℕ → R) (k : ℕ),
      (∑ i ∈ range (n + 1), lam (a i) * shift ^ i : AddMonoid.End (ℕ →₀ R)) e k = if k ≤ n then a k else 0) ∧
    -- (c) the sequences form a ring, and it is the polynomial ring
    ∃ S : Ring (ℕ →₀ R),
      (∀ c d, S.add c d = c + d) ∧ S.one = e ∧
      (∀ c d k, S.mul c d k = ∑ x ∈ antidiagonal k, c x.1 * d x.2) ∧
      ∃ f : @RingEquiv (ℕ →₀ R) (Polynomial R) S.toMul _ S.toAdd _,
        ∀ c : ℕ →₀ R, f c = c.sum fun i a => Polynomial.C a * Polynomial.X ^ i := by
  refine ⟨⟨lam_add, lam_mul, lam_one, shift_lam⟩,
    ⟨P R, fun T => Iff.rfl, ⟨fun T U h => Subtype.ext (form_injective T.2 U.2 h), fun c => ?_⟩,
      fun T hT U hU k => by rw [mul_e hT hU, seqMul_apply]⟩,
    form_e, seqRing R, fun _ _ => rfl, rfl, fun _ _ _ => rfl, ?_⟩
  · obtain ⟨T, hT, h⟩ := exists_form c
    exact ⟨⟨T, hT⟩, h⟩
  · have hco : ∀ (c : ℕ →₀ R) (k : ℕ),
        (c.sum fun i a => Polynomial.C a * Polynomial.X ^ i).coeff k = c k := by
      intro c k
      rw [Finsupp.sum, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (Finsupp.notMem_support_iff.1 h).symm
    refine ⟨@RingEquiv.mk _ _ (seqRing R).toMul _ (seqRing R).toAdd _
      (Equiv.ofBijective (fun c : ℕ →₀ R => c.sum fun i a => Polynomial.C a * Polynomial.X ^ i)
        ⟨fun c d h => ?_, fun p => ⟨Finsupp.onFinset p.support p.coeff
          fun k hk => Polynomial.mem_support_iff.2 hk, ?_⟩⟩) ?_ ?_, fun c => rfl⟩
    · ext k
      rw [← hco c k, ← hco d k]
      exact congrArg (fun p : Polynomial R => p.coeff k) h
    · ext k
      exact hco _ k
    · intro c d
      ext k
      refine (hco (seqMul c d) k).trans ?_
      refine Eq.trans ?_ (Polynomial.coeff_mul _ _ k).symm
      rw [seqMul_apply]
      exact sum_congr rfl fun x _ => (congrArg₂ (· * ·) (hco c x.1) (hco d x.2)).symm
    · intro c d
      ext k
      refine (hco (c + d) k).trans (Eq.trans ?_ (Polynomial.coeff_add _ _ k).symm)
      exact (congrArg₂ (· + ·) (hco c k) (hco d k)).symm

end Arche.Lessons.First.W6Polynomials.Shift
