import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.dual.transpose.all-lamps-on`, stated in the problem
"Which patterns can be reached?".

The lamps in the ring are the remainders `ZMod n`, and the neighbours of `j` are `j - 1` and
`j + 1`. The field with two elements is `ZMod 2`.
-/

open Matrix

/-- `A x = b` has a solution exactly when `y b = 0` for every row `y` with `y A = 0`. -/
theorem solvable_iff {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y : m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dotProduct_mulVec, hy, zero_dotProduct]
  · intro h
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (LinearMap.range A.mulVecLin) b).1 fun φ hφ => ?_
    obtain ⟨y, rfl⟩ := (dotProductEquiv K m).surjective φ
    refine h y (dotProduct_eq_zero_iff.1 fun x => ?_)
    rw [← dotProduct_mulVec]
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨x, rfl⟩

/-- The matrix of the ring: the button `j` switches the lamps `j - 1`, `j` and `j + 1`. -/
def ring (n : ℕ) : Matrix (ZMod n) (ZMod n) (ZMod 2) :=
  fun i j => if i = j ∨ i = j - 1 ∨ i = j + 1 then 1 else 0

/-- For `n ≥ 3` the lamps `i - 1`, `i`, `i + 1` are different, so `A x` has at `i` the sum of the
three entries of `x`. -/
theorem ring_mulVec {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : ZMod n → ZMod 2) (i : ZMod n) :
    (ring n *ᵥ x) i = x (i - 1) + x i + x (i + 1) := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 n).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos this
    omega
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega
  have key : ∀ j, ring n i j * x j = (if j = i - 1 then x j else 0) + (if j = i then x j else 0)
      + (if j = i + 1 then x j else 0) := by
    intro j
    unfold ring
    by_cases ha : j = i - 1
    · subst ha
      have e1 : i - 1 ≠ i := fun h => h1 (by linear_combination -h)
      have e2 : i - 1 ≠ i + 1 := fun h => h2 (by linear_combination -h)
      simp [e1, e2]
    · by_cases hb : j = i
      · subst hb
        have e1 : j ≠ j - 1 := fun h => h1 (by linear_combination h)
        simp [h1, e1]
      · by_cases hc : j = i + 1
        · subst hc
          have e1 : i + 1 ≠ i - 1 := fun h => h2 (by linear_combination h)
          simp [h1, e1]
        · have : ¬(i = j ∨ i = j - 1 ∨ i = j + 1) := by
            rintro (h | h | h)
            · exact hb h.symm
            · exact hc (by linear_combination -h)
            · exact ha (by linear_combination -h)
          simp [this, ha, hb, hc]
  simp only [mulVec, dotProduct, key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The matrix of the ring is symmetric, so `y A = 0` and `A y = 0` say the same. -/
theorem vecMul_ring {n : ℕ} [NeZero n] (y : ZMod n → ZMod 2) : y ᵥ* ring n = ring n *ᵥ y := by
  have h : (ring n)ᵀ = ring n := by
    ext i j
    simp only [transpose_apply, ring]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    all_goals
      rintro (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (by linear_combination -h))
      · exact Or.inr (Or.inl (by linear_combination -h))
  rw [← mulVec_transpose, h]

/-- The condition `y A = 0` says that two neighbouring entries decide the next one. -/
theorem kernel_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (y : ZMod n → ZMod 2) :
    y ᵥ* ring n = 0 ↔ ∀ j, y (j - 1) + y j + y (j + 1) = 0 := by
  rw [vecMul_ring, funext_iff]
  exact forall_congr' fun j => by rw [ring_mulVec hn, Pi.zero_apply]

/-- If 3 does not divide `n`, only `y = 0` satisfies `y A = 0`. -/
theorem kernel_trivial {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) (y : ZMod n → ZMod 2)
    (hy : y ᵥ* ring n = 0) : y = 0 := by
  rw [kernel_iff hn] at hy
  have hp : ∀ j, y (j + 3) = y j := by
    intro j
    have e1 := hy (j + 1)
    have e2 := hy (j + 2)
    rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring] at e1
    rw [show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 3 by ring] at e2
    linear_combination e2 - e1
  have hpk : ∀ (k : ℕ) (j : ZMod n), y (j + k * 3) = y j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j
      rw [show j + ((k + 1 : ℕ) : ZMod n) * 3 = (j + k * 3) + 3 by push_cast; ring, hp, ih]
  have hc : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hinv : ((3 : ZMod n)⁻¹) * 3 = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 hc
    rw [mul_comm]
    exact_mod_cast this
  have h1 : ∀ j, y (j + 1) = y j := by
    intro j
    have := hpk (3 : ZMod n)⁻¹.val j
    rwa [ZMod.natCast_zmod_val, hinv] at this
  funext j
  have e := hy j
  have e' := h1 (j - 1)
  rw [sub_add_cancel] at e'
  rw [h1 j, ← e'] at e
  have : ∀ z : ZMod 2, z + z + z = 0 → z = 0 := by decide
  rw [Pi.zero_apply]
  exact this _ e

/-- If 3 divides `n`, there are exactly four lists `y` with `y A = 0`: the first two entries can be
chosen, and they decide the list. -/
theorem kernel_card {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    Nat.card {y : ZMod n → ZMod 2 // y ᵥ* ring n = 0} = 4 := by
  let f : {y : ZMod n → ZMod 2 // y ᵥ* ring n = 0} → ZMod 2 × ZMod 2 :=
    fun y => (y.1 0, y.1 1)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨y, hy⟩ ⟨z, hz⟩ h
      rw [kernel_iff hn] at hy hz
      simp only [f, Prod.mk.injEq] at h
      have key : ∀ k : ℕ, y (k : ZMod n) = z k ∧ y ((k : ZMod n) + 1) = z (k + 1) := by
        intro k
        induction k with
        | zero => simpa using h
        | succ k ih =>
          refine ⟨by push_cast; exact ih.2, ?_⟩
          have e1 := hy (k + 1)
          have e2 := hz (k + 1)
          rw [add_sub_cancel_right] at e1 e2
          push_cast
          linear_combination e1 - e2 - ih.1 - ih.2
      refine Subtype.ext (funext fun j => ?_)
      have := (key j.val).1
      rwa [ZMod.natCast_zmod_val] at this
    · rintro ⟨a, b⟩
      let g : ZMod 3 → ZMod 2 := fun t => if t = 0 then a else if t = 1 then b else a + b
      have hg : ∀ t, g (t - 1) + g t + g (t + 1) = 0 := by
        have : ∀ (a b : ZMod 2) (t : ZMod 3),
            (if t - 1 = 0 then a else if t - 1 = 1 then b else a + b)
            + (if t = 0 then a else if t = 1 then b else a + b)
            + (if t + 1 = 0 then a else if t + 1 = 1 then b else a + b) = 0 := by decide
        exact this a b
      refine ⟨⟨fun j => g (ZMod.castHom h3 (ZMod 3) j), (kernel_iff hn _).2 fun j => ?_⟩, ?_⟩
      · rw [map_sub, map_add, map_one]
        exact hg _
      · have h10 : (1 : ZMod 3) ≠ 0 := by decide
        simp only [f, g, map_zero, map_one, ite_true, ite_eq_right h10]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  rfl

/-- If 3 divides `n`, exactly `2 ^ (n - 2)` patterns can be reached. -/
theorem range_card {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    Nat.card {b : ZMod n → ZMod 2 // ∃ x, ring n *ᵥ x = b} = 2 ^ (n - 2) := by
  have h := AddSubgroup.card_ker_mul_card_range (ring n).mulVecLin.toAddMonoidHom
  have hk : Nat.card (ring n).mulVecLin.toAddMonoidHom.ker = 4 := by
    rw [← kernel_card hn h3]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    rw [vecMul_ring]
    exact Iff.rfl
  have hr : Nat.card (ring n).mulVecLin.toAddMonoidHom.range
      = Nat.card {b : ZMod n → ZMod 2 // ∃ x, ring n *ᵥ x = b} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun b => Iff.rfl)
  have ht : Nat.card (ZMod n → ZMod 2) = 2 ^ n := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_zmod]
  rw [hk, hr, ht] at h
  have hp : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  omega

/-- The claim `m6`. -/
theorem certificate (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    -- the button `j` switches its lamp and the two neighbours: `A x` has the sum of three entries
    (∀ (x : ZMod n → ZMod 2) i, (ring n *ᵥ x) i = x (i - 1) + x i + x (i + 1)) ∧
    -- which patterns can be reached
    (∀ b : ZMod n → ZMod 2,
      (∃ x, ring n *ᵥ x = b) ↔ ∀ y : ZMod n → ZMod 2, y ᵥ* ring n = 0 → ∑ i, y i * b i = 0) ∧
    -- 3 does not divide `n`
    (¬ 3 ∣ n → (∀ y : ZMod n → ZMod 2, y ᵥ* ring n = 0 ↔ y = 0) ∧
      ∀ b : ZMod n → ZMod 2, ∃ x, ring n *ᵥ x = b) ∧
    -- 3 divides `n`
    (3 ∣ n → Nat.card {y : ZMod n → ZMod 2 // y ᵥ* ring n = 0} = 4 ∧
      Nat.card {b : ZMod n → ZMod 2 // ∃ x, ring n *ᵥ x = b} = 2 ^ (n - 2)) := by
  refine ⟨ring_mulVec hn, solvable_iff _, fun h3 => ⟨fun y => ⟨kernel_trivial hn h3 y, ?_⟩,
    fun b => (solvable_iff _ b).2 fun y hy => ?_⟩, fun h3 => ⟨kernel_card hn h3, range_card hn h3⟩⟩
  · rintro rfl
    exact zero_vecMul _
  · rw [kernel_trivial hn h3 y hy, zero_dotProduct]

end Arche.Developments.AllLampsOn.Claim6
