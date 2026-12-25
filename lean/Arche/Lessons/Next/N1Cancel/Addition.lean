import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# What the addition of a ring decides about its multiplication

`ring.cancel.divisible.proof`, `ring.cancel.squarefree.proof` and
`ring.cancel.false-addition-decides.witness`. Rings have an identity and need not commute.
-/

namespace Arche.Lessons.Next.N1Cancel.Addition

universe u

/-! ### Divisible groups with an element of finite order -/

/-- Steps 1 and 2, for a product with the distributive laws and `x 1 = x` only: neither the
associative law nor `1 x = x` is needed. -/
theorem no_product {A : Type u} [AddCommGroup A] {n : ℕ}
    (div : ∀ a : A, ∃ a' : A, a = n • a') {t : A} (ht : t ≠ 0) (hnt : n • t = 0)
    (m : A → A → A) (e : A) (ladd : ∀ x y z, m x (y + z) = m x y + m x z)
    (radd : ∀ x y z, m (x + y) z = m x z + m y z) (hone : ∀ x, m x e = x) : False := by
  -- a whole number moves from one factor to the other
  have zero_left : ∀ y, m 0 y = 0 := fun y => by
    have h := radd 0 0 y
    rw [add_zero] at h
    exact (left_eq_add.mp h)
  have zero_right : ∀ x, m x 0 = 0 := fun x => by
    have h := ladd x 0 0
    rw [add_zero] at h
    exact (left_eq_add.mp h)
  have move : ∀ (k : ℕ) (x y : A), m x (k • y) = m (k • x) y := by
    intro k x y
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul, zero_left, zero_right]
    | succ k ih => rw [succ_nsmul, succ_nsmul, ladd, radd, ih]
  -- Step 1
  have kill : ∀ a, m t a = 0 := by
    intro a
    obtain ⟨a', rfl⟩ := div a
    rw [move, hnt, zero_left]
  -- Step 2
  exact ht (by rw [← hone t]; exact kill e)

/-- Steps 1 and 2 for a ring whose addition is the given one. -/
theorem no_ring {A : Type u} [inst : AddCommGroup A] {n : ℕ}
    (div : ∀ a : A, ∃ a' : A, a = n • a') {t : A} (ht : t ≠ 0) (hnt : n • t = 0) :
    ¬ ∃ r : Ring A, r.toAddCommGroup = inst := by
  rintro ⟨r, rfl⟩
  exact no_product div ht hnt r.mul r.one mul_add add_mul mul_one

/-- `ring.cancel.divisible.proof`. If every element of the abelian group `A` is a multiple `n a'` and
some `t ≠ 0` has `n t = 0`, then no multiplication makes `A` a ring with identity; not even one that
satisfies only the distributive laws and has a one. The angles `ℝ/ℤ` satisfy the conditions with
`n = 2` and `t` the half turn. -/
theorem divisible :
    (∀ (A : Type u) [inst : AddCommGroup A] (n : ℕ), 1 ≤ n → (∀ a : A, ∃ a' : A, a = n • a') →
      (∃ t : A, t ≠ 0 ∧ n • t = 0) →
      (¬ ∃ r : Ring A, r.toAddCommGroup = inst) ∧
      ¬ ∃ (m : A → A → A) (e : A), (∀ x y z, m x (y + z) = m x y + m x z) ∧
        (∀ x y z, m (x + y) z = m x z + m y z) ∧ (∀ x, m e x = x) ∧ ∀ x, m x e = x) ∧
    (∀ a : AddCircle (1 : ℝ), ∃ a' : AddCircle (1 : ℝ), a = 2 • a') ∧
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 ∧ 2 • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 ∧
    ¬ ∃ r : Ring (AddCircle (1 : ℝ)),
      r.toAddCommGroup = (inferInstance : AddCommGroup (AddCircle (1 : ℝ))) := by
  have halve : ∀ a : AddCircle (1 : ℝ), ∃ a' : AddCircle (1 : ℝ), a = 2 • a' := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨((x / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]; push_cast; ring
  have half_ne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    rw [zsmul_eq_mul, mul_one] at hk
    have : (2 * k : ℤ) = 1 := by
      have : (2 * k : ℝ) = 1 := by rw [hk]; norm_num
      exact_mod_cast this
    omega
  have half_two : 2 • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  refine ⟨?_, halve, half_ne, half_two, no_ring halve half_ne half_two⟩
  rintro A _ n - div ⟨t, ht, hnt⟩
  refine ⟨no_ring div ht hnt, ?_⟩
  rintro ⟨m, e, h1, h2, -, h4⟩
  exact no_product div ht hnt m e h1 h2 h4

/-! ### Squarefree numbers of elements -/

section Squarefree

variable {R : Type u} [Ring R] {n : ℕ}

/-- Step 1: the characteristic divides the number of elements. -/
theorem char_dvd (hR : Nat.card R = n) : ringChar R ∣ n := by
  have h : n • (1 : R) = 0 := by rw [← hR]; exact card_nsmul_eq_zero'
  rw [nsmul_one] at h
  exact (ringChar.spec R n).mp h

/-- Step 2: every prime divisor of the number of elements divides the characteristic. -/
theorem prime_dvd_char [Finite R] (hR : Nat.card R = n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    q ∣ ringChar R := by
  have : Fact q.Prime := ⟨hq⟩
  -- Cauchy's theorem
  obtain ⟨t, ht⟩ := exists_prime_addOrderOf_dvd_card' (G := R) q (by rwa [hR])
  have h : ringChar R • t = 0 := by
    calc ringChar R • t = ((ringChar R : ℕ) : R) * t := nsmul_eq_mul _ _
      _ = 0 := by rw [ringChar.Nat.cast_ringChar, zero_mul]
  rw [← ht]
  exact addOrderOf_dvd_of_nsmul_eq_zero h

/-- Step 3: the characteristic is `n`. -/
theorem char_eq [Finite R] (hR : Nat.card R = n) (hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n) :
    ringChar R = n := by
  have hs : Squarefree n := Nat.squarefree_iff_prime_squarefree.mpr
    (fun q hq h => hsq q hq (by rwa [pow_two]))
  refine Nat.dvd_antisymm (char_dvd hR) ?_
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
    (fun q hq => prime_dvd_char hR (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq))

/-- Step 3: if the characteristic is the number of elements, the multiples `0, 1, …, (n - 1) 1` are
different and are all of `R`. -/
theorem multiples_all [Finite R] (hR : Nat.card R = n) (hc : ringChar R = n) :
    Set.InjOn (fun k : ℕ => (k : R)) (Set.Iio n) ∧ ∀ x : R, ∃ k < n, (k : R) = x := by
  have inj : Set.InjOn (fun k : ℕ => (k : R)) (Set.Iio n) := by
    intro k hk l hl h
    have : CharP R n := by rw [← hc]; exact ringChar.charP R
    have := (CharP.cast_eq_iff_mod_eq R n).mp h
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
  refine ⟨inj, fun x => ?_⟩
  have himg : (fun k : ℕ => (k : R)) '' Set.Iio n = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
    rw [inj.ncard_image, Set.ncard_univ, hR, ← Finset.coe_Iio,
      Set.ncard_coe_finset, Nat.card_Iio]
  obtain ⟨k, hk, h⟩ := himg ▸ Set.mem_univ x
  exact ⟨k, hk, h⟩

/-- Step 4: if the characteristic is the number of elements, `[k] ↦ k 1` is an isomorphism of rings
from `ℤ/n` to `R`. -/
theorem residue_iso [Finite R] (hR : Nat.card R = n) (hc : ringChar R = n) :
    ∃ f : ZMod n ≃+* R, ∀ k : ℤ, f (k : ZMod n) = (k : R) := by
  have : CharP R n := by rw [← hc]; exact ringChar.charP R
  let f : ZMod n →+* R := ZMod.castHom dvd_rfl R
  have hf : ∀ k : ℤ, f (k : ZMod n) = (k : R) := fun k => map_intCast f k
  have inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨l, rfl⟩ := ZMod.intCast_surjective y
    rw [hf, hf, ← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff R n] at hxy
    rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (ZMod n) n]
    exact hxy
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨k, -, rfl⟩ := (multiples_all hR hc).2 x
    exact ⟨(k : ZMod n), map_natCast f k⟩
  exact ⟨RingEquiv.ofBijective f ⟨inj, surj⟩, hf⟩

end Squarefree

/-- `ring.cancel.squarefree.proof`. If no square of a prime divides `n ≥ 1`, then every ring with `n`
elements is isomorphic to `ℤ/n` by `[k] ↦ k 1`, and in particular it is commutative. The numbers `10`
and `30` satisfy the condition. -/
theorem squarefree :
    (∀ n : ℕ, 1 ≤ n → (∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ n) →
      ∀ (R : Type u) [Ring R], Nat.card R = n →
        (∃ f : ZMod n ≃+* R, ∀ k : ℤ, f (k : ZMod n) = (k : R)) ∧ ∀ x y : R, x * y = y * x) ∧
    (∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ 10) ∧ ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ 30 := by
  refine ⟨fun n hn hsq R _ hR => ?_, ?_, ?_⟩
  · have : Finite R := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨f, hf⟩ := residue_iso hR (char_eq hR hsq)
    refine ⟨⟨f, hf⟩, fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    rw [← map_mul, mul_comm, map_mul]
  · intro q hq h
    have h2 := hq.two_le
    have : q ≤ 3 := by have := Nat.le_of_dvd (by norm_num) h; nlinarith
    interval_cases q <;> omega
  · intro q hq h
    have h2 := hq.two_le
    have : q ≤ 5 := by have := Nat.le_of_dvd (by norm_num) h; nlinarith
    interval_cases q <;> omega

/-! ### Two rings with the same addition -/

/-- The matrix with rows `(x, y)` and `(0, x)`. -/
def mat (x y : ZMod 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![x, y; 0, x]

theorem mat_add (x y x' y' : ZMod 2) : mat x y + mat x' y' = mat (x + x') (y + y') := by
  simp [mat]

theorem mat_neg (x y : ZMod 2) : -mat x y = mat (-x) (-y) := by
  simp [mat]

theorem mat_mul (x y x' y' : ZMod 2) :
    mat x y * mat x' y' = mat (x * x') (x * y' + y * x') := by
  simp [mat]

theorem mat_zero : mat 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mat_one : mat 1 0 = 1 := by
  simp [mat, Matrix.one_fin_two]

theorem mat_inj {x y x' y' : ZMod 2} (h : mat x y = mat x' y') : x = x' ∧ y = y' :=
  ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1⟩

/-- The ring `S` of the four matrices with rows `(x, y)` and `(0, x)` over `ℤ/2`. -/
def S : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M | ∃ x y, M = mat x y}
  one_mem' := ⟨1, 0, mat_one.symm⟩
  zero_mem' := ⟨0, 0, mat_zero.symm⟩
  add_mem' := by rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩; exact ⟨_, _, mat_add x y x' y'⟩
  neg_mem' := by rintro _ ⟨x, y, rfl⟩; exact ⟨_, _, mat_neg x y⟩
  mul_mem' := by rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩; exact ⟨_, _, mat_mul x y x' y'⟩

/-- The element of `S` with the entries `x` and `y`. -/
def elt (x y : ZMod 2) : S := ⟨mat x y, x, y, rfl⟩

/-- The map from pairs of bits to `S` is an isomorphism of the additive groups. -/
noncomputable def addIso : (ZMod 2 × ZMod 2) ≃+ S :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun v : ZMod 2 × ZMod 2 => elt v.1 v.2)
      (fun v w => Subtype.ext (mat_add v.1 v.2 w.1 w.2).symm))
    ⟨fun v w h => by
      obtain ⟨h1, h2⟩ := mat_inj (congrArg Subtype.val h)
      exact Prod.ext h1 h2,
    by rintro ⟨_, x, y, rfl⟩; exact ⟨(x, y), rfl⟩⟩

/-- `ring.cancel.false-addition-decides.witness`. The rings `ℤ/2 × ℤ/2` and `S` have isomorphic
additive groups, by `(x, y) ↦ mat x y`. In the first `r² = r` always; in the second `mat 0 1` is not
zero and has the square zero. So the rings are not isomorphic, and the claim is false. -/
theorem false_addition_decides :
    (∃ f : (ZMod 2 × ZMod 2) ≃+ S,
      ∀ x y, ((f (x, y) : S) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![x, y; 0, x]) ∧
    (∀ r : ZMod 2 × ZMod 2, r ^ 2 = r) ∧ (elt 0 1 ≠ 0 ∧ elt 0 1 ^ 2 = 0) ∧
    ¬ Nonempty ((ZMod 2 × ZMod 2) ≃+* S) ∧
    ¬ ∀ (A B : Type) [Ring A] [Ring B], Nonempty (A ≃+ B) → Nonempty (A ≃+* B) := by
  have idem : ∀ r : ZMod 2 × ZMod 2, r ^ 2 = r := by decide
  have hne : elt 0 1 ≠ 0 := by
    intro h
    have h' : mat 0 1 = mat 0 0 := (congrArg Subtype.val h).trans mat_zero.symm
    exact one_ne_zero (mat_inj h').2
  have hsq : elt 0 1 ^ 2 = 0 := by
    apply Subtype.ext
    show mat 0 1 ^ 2 = 0
    rw [pow_two, mat_mul, ← mat_zero]
    simp
  have niso : ¬ Nonempty ((ZMod 2 × ZMod 2) ≃+* S) := by
    rintro ⟨f⟩
    obtain ⟨r, hr⟩ := f.surjective (elt 0 1)
    apply hne
    rw [← hr, ← idem r, map_pow, hr, hsq]
  exact ⟨⟨addIso, fun x y => rfl⟩, idem, ⟨hne, hsq⟩, niso, fun h => niso (h _ _ ⟨addIso⟩)⟩

end Arche.Lessons.Next.N1Cancel.Addition
