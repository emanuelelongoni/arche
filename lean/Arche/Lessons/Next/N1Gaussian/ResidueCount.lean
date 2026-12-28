import Arche.Lessons.Next.N1Gaussian.Shared
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The ring `R/(z)` has `N(z)` elements

The ring `R = ℤ[θ]` with `θ² = tθ - k`, `t² < 4k`, is the ring `R t k` of `Shared.lean`.
-/

namespace Arche.Lessons.Next.N1Gaussian.ResidueCount

open QuadraticAlgebra Shared

variable {t k : ℤ}

/-- The multiples of `z`, as a group under addition. -/
abbrev multiples (z : R t k) : AddSubgroup (R t k) := (Ideal.span {z}).toAddSubgroup

theorem mem_multiples {z w : R t k} : w ∈ multiples z ↔ z ∣ w := Ideal.mem_span_singleton

/-- The number `c(z)` of the classes modulo `z` (with `0` for infinitely many). -/
noncomputable def c (z : R t k) : ℕ := (multiples z).index

/-- `c(z)` is the number of elements of the ring `R/(z)`. -/
theorem c_eq_card (z : R t k) : c z = Nat.card (R t k ⧸ Ideal.span {z}) := rfl

/-- The coordinates modulo `n`. -/
def coords (n : ℕ) : R t k →+ ZMod n × ZMod n where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' z w := by simp

/-- Step 1. The multiples of `n` are the numbers `nx + nyθ`, so `c(n) = n²`. -/
theorem c_natCast (n : ℕ) : c (n : R t k) = n ^ 2 := by
  have h1 : multiples (n : R t k) = (coords n).ker := by
    ext z
    rw [mem_multiples, ← Int.cast_natCast, int_dvd_iff, AddMonoidHom.mem_ker]
    simp [coords, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : Function.Surjective (coords (t := t) (k := k) n) := by
    rintro ⟨u, v⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective v
    exact ⟨⟨x, y⟩, rfl⟩
  rw [c, h1, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 h2, AddSubgroup.card_top,
    Nat.card_prod, Nat.card_zmod, sq]

/-- Step 1. The ideal `(z)` contains `z z̄ = N(z)`, so `c(z)` is finite for `z ≠ 0`. -/
theorem c_ne_zero (h : t ^ 2 < 4 * k) {z : R t k} (hz : z ≠ 0) : c z ≠ 0 := by
  have h1 : multiples (((norm z).toNat : ℕ) : R t k) ≤ multiples z := by
    intro w hw
    rw [mem_multiples] at hw ⊢
    refine dvd_trans ⟨star z, ?_⟩ hw
    rw [mul_conj, ← Int.cast_natCast, Int.toNat_of_nonneg (norm_nonneg h z)]
  have h2 : c z ∣ c (((norm z).toNat : ℕ) : R t k) := AddSubgroup.index_dvd_of_le h1
  rw [c_natCast] at h2
  have h3 := norm_pos h hz
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero 2 (by omega)) h2

/-- Step 2. `c(zv) = c(z) c(v)` for `v ≠ 0`. -/
theorem c_mul (h : t ^ 2 < 4 * k) (z : R t k) {v : R t k} (hv : v ≠ 0) :
    c (z * v) = c z * c v := by
  have := isDomain h
  -- `(zv) ⊆ (v) ⊆ R`: each class modulo `v` splits into as many classes as `(v)` does
  have h1 : multiples (z * v) ≤ multiples v := fun w hw =>
    mem_multiples.2 ((Dvd.intro_left z rfl).trans (mem_multiples.1 hw))
  -- multiplication by `v` maps `R` onto `(v)` and `(z)` onto `(zv)`
  let f : R t k →+ R t k := AddMonoidHom.mulRight v
  have hf : Function.Injective f := mul_left_injective₀ hv
  have h2 : (⊤ : AddSubgroup (R t k)).map f = multiples v := by
    ext w
    rw [mem_multiples, AddSubgroup.mem_map]
    constructor
    · rintro ⟨q, -, rfl⟩
      exact Dvd.intro_left q rfl
    · rintro ⟨q, rfl⟩
      exact ⟨q, trivial, mul_comm q v⟩
  have h3 : (multiples z).map f = multiples (z * v) := by
    ext w
    rw [mem_multiples, AddSubgroup.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mul_dvd_mul_right (mem_multiples.1 hq) v
    · rintro ⟨q, rfl⟩
      exact ⟨z * q, mem_multiples.2 (Dvd.intro q rfl), by simp [f]; ring⟩
  -- so `(v)` splits into `c(z)` classes modulo `zv`
  have h4 : (multiples (z * v)).relIndex (multiples v) = c z := by
    rw [← h2, ← h3, AddSubgroup.relIndex_map_map_of_injective _ _ hf,
      AddSubgroup.relIndex_top_right, c]
  rw [← h4]
  exact (AddSubgroup.relIndex_mul_index h1).symm

/-- Step 3. `c(z̄) = c(z)`, by conjugation. -/
theorem c_star (z : R t k) : c (star z) = c z := by
  let e : R t k ≃+ R t k := (starAlgEquiv (R := ℤ) (a := -k) (b := t)).toAddEquiv
  have h1 : (multiples z).map (e : R t k →+ R t k) = multiples (star z) := by
    ext w
    rw [mem_multiples, AddSubgroup.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨u, rfl⟩ := mem_multiples.1 hq
      exact ⟨star u, by change star (z * u) = _; rw [star_mul, mul_comm]⟩
    · rintro ⟨q, rfl⟩
      refine ⟨z * star q, mem_multiples.2 (Dvd.intro _ rfl), ?_⟩
      change star (z * star q) = _
      rw [star_mul, star_star, mul_comm]
  rw [c, ← h1, AddSubgroup.index_map_equiv, c]

/-- Step 4. `c(z)² = c(z) c(z̄) = c(z z̄) = N(z)²`. -/
theorem c_eq_norm (h : t ^ 2 < 4 * k) {z : R t k} (hz : z ≠ 0) : (c z : ℤ) = norm z := by
  have hz' : star z ≠ 0 := fun h0 => hz (by rw [← star_star z, h0, star_zero])
  have hN : (((norm z).toNat : ℕ) : ℤ) = norm z := Int.toNat_of_nonneg (norm_nonneg h z)
  have h1 : c z ^ 2 = (norm z).toNat ^ 2 := by
    calc c z ^ 2 = c z * c (star z) := by rw [c_star, sq]
      _ = c (z * star z) := (c_mul h z hz').symm
      _ = c (((norm z).toNat : ℕ) : R t k) := by rw [mul_conj, ← Int.cast_natCast, hN]
      _ = _ := c_natCast _
  rw [← hN, (Nat.pow_left_injective two_ne_zero h1 : c z = _)]

/-- `ring.quadratic.residue-count.proof`. Let `t² < 4k` and let `θ` be a complex root of
`X² - tX + k`. For every `z ≠ 0` in `R = ℤ[θ]` the ring `R/(z)` is finite and has exactly
`N(z) = |z|²` elements. -/
theorem residue_count (h : t ^ 2 < 4 * k) {θ : ℂ} (hθ : θ ^ 2 - t * θ + k = 0)
    (z : R t k) (hz : z ≠ 0) :
    Finite (R t k ⧸ Ideal.span {z}) ∧
      (Nat.card (R t k ⧸ Ideal.span {z}) : ℤ) = norm z ∧
      (Nat.card (R t k ⧸ Ideal.span {z}) : ℝ) = ‖emb hθ z‖ ^ 2 := by
  have h1 : (Nat.card (R t k ⧸ Ideal.span {z}) : ℤ) = norm z := by
    rw [← c_eq_card]; exact c_eq_norm h hz
  refine ⟨Nat.finite_of_card_ne_zero (by rw [← c_eq_card]; exact c_ne_zero h hz), h1, ?_⟩
  rw [norm_emb h hθ, ← h1, Int.cast_natCast]

/-- The examples of `ring.quadratic.residue-count`: `5` classes of Gaussian integers modulo
`2 + i`, and `25` modulo `5` as well as modulo `3 + 4i = (2 + i)²`. -/
theorem examples :
    Nat.card (Gauss ⧸ Ideal.span {(⟨2, 1⟩ : Gauss)}) = 5 ∧
    Nat.card (Gauss ⧸ Ideal.span {(5 : Gauss)}) = 25 ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨3, 4⟩ : Gauss)}) = 25 ∧
    (⟨3, 4⟩ : Gauss) = ⟨2, 1⟩ ^ 2 := by
  have key : ∀ (x y : ℤ) (n : ℕ), x ^ 2 + y ^ 2 = n → n ≠ 0 →
      Nat.card (Gauss ⧸ Ideal.span {(⟨x, y⟩ : Gauss)}) = n := by
    intro x y n hn h0
    have hz : (⟨x, y⟩ : Gauss) ≠ 0 := by
      intro hz
      have := gauss_norm x y
      rw [hz, QuadraticAlgebra.norm_zero, hn] at this
      exact h0 (by exact_mod_cast this.symm)
    have := (residue_count gauss_disc i_root _ hz).2.1
    rw [gauss_norm, hn] at this
    exact_mod_cast this
  exact ⟨key 2 1 5 (by norm_num) (by norm_num), key 5 0 25 (by norm_num) (by norm_num),
    key 3 4 25 (by norm_num) (by norm_num), by rw [sq]; ext <;> simp⟩

end Arche.Lessons.Next.N1Gaussian.ResidueCount
